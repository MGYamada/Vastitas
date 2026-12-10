#!/usr/bin/env python3
"""The verdict rule of the declared v0.1.0 performance budgets (#753).

`config/performance-budgets.toml` declares the budgets. A bulk workload compares
alternating LLVM and C samples: it passes on a host when the bootstrap interval
of the median LLVM/C time ratio lies at or below the ratio budget, fails when
the interval lies above it, and is otherwise inconclusive. A sample may repeat
one pass of the workload over all of its inputs. A workload whose median C pass
is under the bulk minimum is a tiny call: it is recorded and never accepted. An absolute workload compares phase times with seconds in the same
way. A row passes only when every declared host passes. This module judges
records; it measures nothing.
"""
import math
import random
import statistics
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BUDGETS = ROOT / "config" / "performance-budgets.toml"
ROWS = ("functions", "category", "scalar-indexed", "tensor", "numerical", "resources", "edition-verification")
PHASES = ("check", "fast", "official")
HOSTS = ["linux-x86_64", "macos-arm64"]
ABSOLUTE_SECONDS = 120
VERDICTS = ("pass", "inconclusive", "fail", "recorded")


class BudgetError(ValueError):
    """The budget table or a record does not follow the declared schema."""


def positive(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value) and value > 0


def load(path=BUDGETS):
    return validate(tomllib.loads(Path(path).read_text()))


def validate(budgets):
    keys = {"schema", "release", "hosts", "interval", "bootstrap", "seed", "minimum_pairs", "bulk", "tiny", "row"}
    if not isinstance(budgets, dict) or set(budgets) != keys or budgets["schema"] != 1 or budgets["release"] != "0.1.0":
        raise BudgetError("unsupported budget table")
    if budgets["hosts"] != HOSTS:
        raise BudgetError("the table names both CI hosts, Linux x86-64 and macOS arm64")
    if budgets["interval"] != 0.95 or budgets["bootstrap"] != 5000 or type(budgets["seed"]) is not int:
        raise BudgetError("the interval is a seeded 95% bootstrap of 5000 resamples")
    if type(budgets["minimum_pairs"]) is not int or budgets["minimum_pairs"] < 12:
        raise BudgetError("a workload needs at least 12 alternating pairs")
    bulk = budgets["bulk"]
    if (set(bulk) != {"ratio", "minimum_pass_seconds"} or not positive(bulk["ratio"])
            or bulk["ratio"] > 1.10 or bulk["minimum_pass_seconds"] != 0.001):
        raise BudgetError("the bulk budget is a median ratio of at most 1.10 for passes of at least 1 ms")
    if budgets["tiny"] != {"accepted": False, "issue": 875}:
        raise BudgetError("tiny calls are recorded, not accepted, until #875 sets their budget")
    rows = budgets["row"]
    if not isinstance(rows, dict) or tuple(rows) != ROWS:
        raise BudgetError("the table declares every performance row of the release in order")
    for name, row in rows.items():
        if row == {"budget": "bulk"}:
            continue
        if (row.get("budget") != "absolute" or set(row) != {"budget", "seconds"} or not isinstance(row["seconds"], dict)
                or tuple(row["seconds"]) != PHASES
                or not all(positive(v) and v <= ABSOLUTE_SECONDS for v in row["seconds"].values())):
            raise BudgetError(f"{name}: a row has the bulk budget or at most {ABSOLUTE_SECONDS} seconds"
                              " for each of check, fast and official")
    if rows["edition-verification"].get("budget") != "absolute" or any(
            rows[name] != {"budget": "bulk"} for name in ROWS if name != "edition-verification"):
        raise BudgetError("only edition verification has absolute budgets")
    return budgets


def median_interval(values, budgets):
    """The median and its seeded bootstrap interval."""
    rng = random.Random(budgets["seed"])
    count = budgets["bootstrap"]
    resampled = sorted(statistics.median(rng.choices(values, k=len(values))) for _ in range(count))
    tail = round(count * (1 - budgets["interval"]) / 2)
    return statistics.median(values), [resampled[tail - 1], resampled[count - tail - 1]]


def judge(interval, budget):
    low, high = interval
    if high <= budget:
        return "pass"
    if low > budget:
        return "fail"
    return "inconclusive"


def bulk_verdict(pairs, budgets, passes=1):
    """Judge alternating (llvm_seconds, c_seconds) samples of one workload on one host.

    Each sample times `passes` passes of the workload over all of its inputs."""
    if (not isinstance(pairs, list) or len(pairs) < budgets["minimum_pairs"]
            or not all(isinstance(p, (list, tuple)) and len(p) == 2 and all(positive(t) for t in p) for p in pairs)):
        raise BudgetError("a bulk workload needs its alternating pairs of positive times")
    if type(passes) is not int or passes < 1:
        raise BudgetError("a sample repeats a positive whole number of passes")
    ratio, interval = median_interval([llvm / c for llvm, c in pairs], budgets)
    c_median = statistics.median(c for _, c in pairs)
    tiny = c_median / passes < budgets["bulk"]["minimum_pass_seconds"]
    return {"median_ratio": ratio, "interval": interval, "c_median_seconds": c_median,
            "c_median_pass_seconds": c_median / passes,
            "budget": budgets["bulk"]["ratio"],
            "verdict": "recorded" if tiny else judge(interval, budgets["bulk"]["ratio"])}


def absolute_verdict(samples, budgets, row="edition-verification"):
    """Judge repeated phase times of one public build on one host."""
    seconds = budgets["row"][row]["seconds"]
    if not isinstance(samples, dict) or tuple(samples) != PHASES:
        raise BudgetError("an absolute workload times check, fast and official")
    result = {}
    for phase, times in samples.items():
        if not isinstance(times, list) or len(times) < 5 or not all(positive(t) for t in times):
            raise BudgetError(f"{phase}: an absolute workload needs at least five positive times")
        median, interval = median_interval(times, budgets)
        result[phase] = {"median_seconds": median, "interval": interval, "budget": seconds[phase],
                         "verdict": judge(interval, seconds[phase])}
    return result


def row_verdict(verdicts, budgets):
    """Combine the verdicts of one row's workloads on every declared host.

    A recorded tiny call neither passes nor blocks a row. A host without an
    accepted workload leaves the row unmeasured."""
    hosts = budgets["hosts"]
    if (not isinstance(verdicts, dict) or not set(verdicts) <= set(hosts)
            or not all(isinstance(v, list) and all(x in VERDICTS for x in v) for v in verdicts.values())):
        raise BudgetError("verdicts are known values from declared hosts")
    accepted = {host: [v for v in verdicts.get(host, []) if v != "recorded"] for host in hosts}
    if not all(accepted.values()):
        return "unmeasured"
    flat = [v for host in hosts for v in accepted[host]]
    if "fail" in flat:
        return "fail"
    if all(v == "pass" for v in flat):
        return "pass"
    return "inconclusive"
