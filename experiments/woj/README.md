# Measuring Vastitas on the 100 WOJ problems

The user confirmed this method and its thresholds on 24 December 2026. No harness
exists, and no Vastitas solution has been measured.

## Goal

By v0.3.0, one Vastitas program solves each of the problems 001 to 100 of the
[Wisdom Online Judge](https://github.com/MGYamada/WOJ) (WOJ). The programs are
short, and they run about as fast as the C and C++ reference solutions.

| Question | Measure | Threshold |
| --- | --- | --- |
| Is it correct? | Answers on every test case | All cases of all 100 problems |
| Is it short? | Tokens relative to the C++ reference | Geometric mean at most 0.60, and no problem above 1.00 |
| Is it fast? | Slowdown relative to the faster of the C and C++ references | Geometric mean at most 1.10, and no problem above 1.50 |

**The same source file must pass all three.** A record names the file by its
SHA-256, so a short program and a separate fast program do not count.

## Solutions

- A solution is ordinary `.vast` source. It reads standard input and writes
  standard output, like the references.
- It may use the standard library of the measured compiler. It may not use
  foreign code or a library function that solves a WOJ problem as a whole.
- It uses the same algorithm as the references. If a better algorithm is found,
  the references change too, and all of them are measured again.
- Every measurement names one WOJ commit, which fixes the statements, the
  references and the inputs.

## Length

The unit is the **token**, as the lexer of each language splits the source.

- Comments, spaces, line breaks and indentation are free. A name, a number or a
  string is one token, whatever its length. Short names therefore gain nothing.
- Everything else in the solution counts, including imports, input parsing, type
  annotations and termination proofs. The standard library does not count.
- The Vastitas compiler's own lexer counts `.vast` files, and the raw lexer of
  the pinned Clang counts C++.

The result is deterministic, so every pull request can check it.

## Speed

Each time is the wall time of one whole process, from its start to its exit. It
includes reading the input, as on a judge.

- **Input.** Each problem has one speed input: the valid input on which the
  faster reference takes longest, up to 1 second.
- **Builds.** The pinned Clang builds both references with `-O3`, without
  fast-math or options for one CPU model. Vastitas uses its public `build`.
- **Rounds.** Each round runs the Vastitas program once, the C++ reference once
  and the C reference twice, and the next round reverses the order. A
  measurement has 12 to 60 rounds after a warm-up. It stops early once its
  verdict is clear.
- **Reference time.** R is the lower of the median times of C and C++.
- **Slowdown.** For a Vastitas time T, the slowdown is
  `1 + (T - R) / max(R, 10 ms)`. From 10 ms up, this is the ratio T / R. Below
  10 ms, starting the process dominates the ratio, so 1 ms of extra time counts
  as 10%.
- **Verdict.** The upper end of the 95% bootstrap interval must meet the
  threshold. An interval that crosses it is inconclusive, which is not a pass.
- **Control.** The two runs of C must agree within 5% by the same formula.
  Otherwise the host is too noisy, and the measurement does not count.
- **Hosts.** Both CI hosts, Linux x86-64 and macOS arm64, must pass. Timing runs
  on request and before a release, not on every pull request.

The references use 64-bit integers where the constraints allow it. Vastitas is
compared with them as they are, also when its program uses unbounded `Int`. The
comparison with unbounded integers in C, which
[the loops of v0.1.5](../compiler_validation/performance/README.md#loops-of-v015)
use, does not replace this one.

Each record also keeps the compile time and the peak memory of every program.
They have no threshold.

## Problems 051 to 100

These problems reward better candidates, so a time limit would mix the quality
of the search with the speed of the language. Their references therefore do
**fixed work**: a fixed algorithm, seed and number of steps, with no clock. The
Vastitas program must print the same bytes as the references. Length and speed
are then measured as for 001 to 050.

## Scoreboard

Each release from v0.2.0 on publishes these numbers, for each host where they
differ:

- the problems solved correctly, out of 100;
- the problems at most as long as C++, and the geometric mean of the length;
- the problems with a slowdown of at most 1.10, and the geometric mean and the
  worst case of the slowdown.

Both means cover only the solved problems, so the number solved always stands
next to them. The goal needs all 100.

## Why these thresholds

A trial on 24 December 2026 measured the uncommitted references of 001 to 010
on an Apple M5, with Clang 23.1.7 at `-O3`. It took 40 rounds while other work
ran on the machine. It is exploratory and not a record.

| Language | Tokens relative to C++, geometric mean of 10 problems |
| --- | --- |
| Python | 0.45 |
| Julia | 0.61 |
| C | 0.88 |
| C++ | 1.00 |

A mean of 0.60 thus asks for programs about as short as Julia. Python's 0.45 is
a later aim.

| Program | Mean slowdown against the faster reference | Worst problem |
| --- | --- | --- |
| C | 1.07 | 1.73 (009) |
| C++ | 1.06 | 1.25 (010) |

C and C++ differ this much from each other with the same algorithm and the same
compiler. A limit of 1.10 for every problem would reject both of them. The
chosen limits ask Vastitas to stay about as close to the faster reference as C
and C++ do.

The 10% budget of v0.1.0 in `config/performance-budgets.toml` stays as it is.
The limits here apply only to the WOJ programs.

The largest inputs of these ten problems keep the C reference busy for only 2 to
30 ms, including about 2 to 3 ms to start a process. That is why the slowdown
has a floor of 10 ms.

## What is missing

- **WOJ:** references and large inputs for 011 to 100. Those of 001 to 010 are
  being written.
- **Vastitas:** the runtime language of v0.3.0, including machine integers and
  containers, and a way to read standard input
  ([#1219](https://github.com/MGYamada/Vastitas/issues/1219)).
- **Here:** the harness, the token counter and the budget file.
