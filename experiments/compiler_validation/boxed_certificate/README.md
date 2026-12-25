# Live boxed-program certificates

The driver checks a closed proof about one public pure program with static calls and forward control flow, or about one library. The proof subject contains the complete protocol-10 input and function revision, target header, typed instruction graph, mathematical integer result and all emitted LLVM bytes. One invocation of `check --llvm-proof-input` returns the full function revision and LLVM report from the same emission. An independent execution of the Lean emitter recovers the graph and revision from the original request. The driver compares the complete revision and LLVM text before constructing the proof. [Capture](../../../lean/VastitasOracle/Capture.lean)

Each certificate also checks the protocol-10 declaration decoder on its own wire.
Each package carries an equation between its encoded fields and bodies and the
decoded package. One worker per package states it with `kernel_decode%`
([KernelDecode](../../../lean/VastitasOracle/KernelDecode.lean)): the
interpreter proposes the decoded package, and the kernel checks the equation
by evaluating `Wire.package` on the original rows once. The export therefore
holds the value and the equation, not a rewriting proof. For a function with
observations, the decoder checks the annotations and the pure body it returns
in wire order. The inputs suite uses eight helpers followed by an entry with
two observations. Lean checks both labels and statement positions in the
returned package and rejects a malformed final label.
For inputs with more than three packages, each package worker checks the owner's
source and every dependency target against the reserved prefix. A package
label such as `dep@0.1.0/Vastitas.toml` contains no `:`, so `cbv` decides
each check (#1046). The worker combines the target proofs in wire order.
Two further workers assemble the identity checks and resolve operator names on
the same program. They share a header with the physical file texts removed. Lean checks equality of the public decoder's header fields, including
every package and method body, against the complete request. A separate proof checks
the physical file layout. The resulting candidate still needs the source checks in
`Wire.exactSources` for the public program decoder to return it.
[Candidate theorem](../../../lean/VastitasOracle/CertificatePackages.lean)

With `--require-source-program`, the proof also establishes that
`ResourceSource.Wire.program` accepts the captured wire. Both verifiers check
this assertion and the execution-to-LLVM assertion in the same export.
This qualification covers a flat entry and its ordered `--lib` files when
every physical text is free of `resource` and `indexed`, including in comments. Lean checks the
public decoder's manifest and exact-source tests on the recovered program.
Source type checking, authority and lowering still use the public emitter's
separate publication witness. [Public decoder proof](../../../lean/VastitasOracle/CertificatePublicSource.lean)

The public `check --mode` driver ([verification driver](../../../cli/Verification.lean))
generates the same modules and elaborates up to four consecutive modules in
one Lean process. The batch module is named after its last module, and each
module keeps its own section in it. `verify.py --modules-per-worker 4`
reproduces those batches, and the regression compares the driver's receipt
with a reference run that uses them. Lean's private helper names include the
module name, so batching changes the certificate bytes but not the theorem.
By default the reference elaborates each module in its own worker.

[Capture](../../../lean/VastitasOracle/Capture.lean) also traces the package
manifests, and the scan segments of each other source text with a scan
trigger, for the source proof. Both the driver and the reference trace up to
1,024 of these inputs of up to 1 MiB in all in the capture process, and
further inputs in processes with the same limits. A larger input is traced
alone. The commands name the inputs relative to the proof directory, so
their length stays bounded. A trace does not depend on its process, so the
certificate is the same.

File-backed packages and their local dependencies use the same source proof
with `--manifest-path` and `--require-source-program`. A source file without
a scan trigger passes the text check, and the kernel scans every other source
file, as described below. A manifest may contain a scan trigger. Lean establishes
that the decoded program names that physical file as a package manifest.
A balanced lookup table proposes one row per package path. The proof checks
the proposal against every physical file, then uses the public file index to
select each package's own manifest. The module of each manifest names its
physical file by the record that the file index appends. The checkers then
compare that record with the indexed row, not two file arrays of different
lengths.
For requests with more than three packages, the physical header proof also
replays the public manifest-owner reader on one package row at a time.
The root row checks each root module span against the physical entry. Lean
proves that folding these results in wire order gives the same manifest set
or error as reading the whole header. With at most three packages, the proof
that the scan leaves no manifest missing evaluates the manifest set with every
definition unfolded. Package labels such as `app@0.1.0/Vastitas.toml` and
`dep@0.1.0/Vastitas.toml` have one length, so the set compares their bytes
(#1046).
The native TOML reader proposes UTF-8 byte positions and field values.
Lean checks every transition, the resulting document, and the name, version
and edition read by the public wire decoder. A transition can change tables
along one dotted or inline key. The trace proposes those insertions in order
and retains the byte spans of dependency aliases, paths and geometry fields.
Each proof module covers up to eight transitions. Later transitions refer
to the earlier tables and field values.
Manifests of up to 128 characters use the checked character list directly.
From 129 through 1,024 characters the reader reuses the physical string's
balanced tree of short literals. Larger manifests use leaves of up to 128
characters. Lean checks each leaf's UTF-8 width and uses the widths of left
subtrees to locate the leaf for a byte offset. The index theorem covers
every offset, including positions inside a multibyte character.
A manifest cursor scans a matching range across adjacent pieces and extracts
characters from the pieces that overlap a quoted value or key. Each piece can
carry a checked alphabet of at most 32 characters. When every character in
that alphabet matches the reader's predicate, the cursor consumes the matching
suffix of the piece in one step. Lean checks that every character of the
piece belongs to the proposed alphabet. Other pieces use their child spans.
A manifest comment can contain either scan trigger.
[Manifest cursor proof](../../../lean/VastitasOracle/ManifestCursor.lean)

The package control uses a 2,259-byte manifest with a UTF-8 BOM, CRLF line
endings, multibyte comments and inline package fields. Its entry imports a sibling module. Official and Fast
checked one export with 14,344 declarations, result 42 and all 2,382 LLVM
bytes. Changing only the manifest comment kept the LLVM bytes and invalidated
the saved export. A scan trigger in the sibling source moves that file to a
kernel scan. Lean also rejected a proposed cursor transition that skipped a
comment without advancing the byte position.

A two-package control calls a leaf through the dependency declared in the
root manifest. The leaf manifest includes both scanner keywords in a comment.
Official and Fast replayed the same 109,955,621-byte certificate with 13,599
declarations, result 42 and all 1,127 LLVM bytes. Lean rejected a proof that
used the other package's manifest and a cursor proposal that dropped a
dependency. Editing only the leaf manifest comment preserved the LLVM bytes
and invalidated the saved certificate.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --package-depths 2 --require-source-program
```

The width test calls one leaf and declares the remaining direct dependencies
without using them. It compares the whole LLVM module with the one-dependency
case. The root manifest uses dotted keys, inline tables and a quoted table
header. The certificate includes canonical package paths, so its size
depends on the location of the test directory.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --package-widths 8 32
```

At width 8, Official and Fast verified the same 114,046,521-byte export for
18 physical files on macOS arm64. It contained 14,918 declarations, result
42 and all 1,127 LLVM bytes. Official replay took 31.6 seconds at 360 MiB
peak RSS. Fast replay took 91.7 seconds at 9,947 MiB peak RSS. The default
worker timeout was 120 seconds.

At width 32, the public decoder proof covered 33 packages and 66 physical
files on macOS arm64. The 969-character root manifest crossed 100 cursor
transitions. All source proof modules elaborated under the 1,536 MiB Lean
limit. The result was 42 and all 1,127 LLVM bytes matched the reference.
Lean rejected both substituting a different package's manifest and dropping
a dependency during cursor replay at this width. The sealed export
contained 17,614 declarations and occupied 124,582,470
bytes. Neither external checker completed replay within the 120-second
budget. Official reached 396 MiB peak RSS and nanoda reached 7,923 MiB
when the workers timed out. A diagnostic replay of the same export with
a 300-second limit completed in 195.9 seconds in the Official kernel.
Fast still exceeded a separate 360-second limit at 10.0 GiB peak RSS.

With a 77-byte root manifest and a repeated UTF-8 comment in the entry,
both verifiers checked the same export at 4 KiB, 1 MiB and 16 MiB of entry
source. The declaration counts were 14,079, 14,571 and 14,823. At 16 MiB the
export occupied 126,089,558 bytes and covered all 2,382 LLVM bytes. On macOS
arm64, Official replay took 15.1 seconds at 611 MiB peak RSS. Fast replay
took 19.0 seconds at 3,829 MiB peak RSS. The private directories occupied
539,625,063 and 413,526,712 bytes at seal time. One additional source byte
failed before publication. These sizes measure the entry file.

To measure the manifest itself, the following command keeps the entry fixed
and puts a repeated UTF-8 comment before the package fields. Both verifiers
check the public decoder, the result 42 and all 2,382 LLVM bytes.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --manifest-bytes 4096 1048576 16777216
```

The following measurements used macOS arm64, a 120-second timeout per worker
and a 1,536 MiB Lean allocator limit. The replay columns report the peak
resident memory of each external checker.

| Manifest bytes | Declarations | Export bytes | Replay seconds, Official / Fast | Replay peak RSS in MiB, Official / Fast |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 14,342 | 127,002,016 | 12.6 / 13.6 | 566 / 3,565 |
| 1,048,576 | 14,988 | 127,350,466 | 13.3 / 14.4 | 567 / 3,445 |
| 16,777,216 | 15,307 | 127,522,315 | 13.5 / 14.6 | 567 / 3,417 |

At 16 MiB the private directories occupied 451,916,504 and 324,385,396 bytes
at seal time. One additional manifest byte produced `E_LIMIT` with empty
standard output for both proof input and LLVM preview. Manifests with
high-entropy text at the limit remain open.

The source proof checks the literals in each text chunk and the eight
characters on each side of an append. This covers occurrences of either word
that cross a boundary within one file. Each ordered file row must supply a
proof for its own text. Repeated files with equal contents can reuse the
same proof. Long inputs reuse equal chunks and checked joins.
For `n` characters above the inline threshold the generator visits at most
`2 * ceil(n / 128) - 1` nodes, and emits at most 128 nodes per Lean module.
The opt-in regression rejects a stage-only certificate for the same program
and checks words split between two chunks. It also checks a library change
that preserves the emitted LLVM bytes. A flat conditional returns
`2^128 + 43` and binds all 2,118 LLVM bytes in the same source proof.

On macOS arm64, the four-function entry produced the same 1,830 LLVM bytes
at each of these UTF-8 sizes. Its comment repeats a multibyte pattern.
Both verifiers used the same export. Replay times exclude certificate
generation. Each worker had a 120-second timeout and Lean used a 1,536 MiB
allocator limit.

| Entry bytes | Declarations | Certificate bytes | Replay seconds, Official / Fast | Replay peak RSS in MiB, Official / Fast |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 12,798 | 101,784,607 | 8.5 / 5.1 | 490 / 591 |
| 65,536 | 13,044 | 101,909,531 | 9.1 / 5.4 | 490 / 590 |
| 1,048,576 | 13,287 | 102,036,199 | 11.0 / 8.8 | 492 / 592 |
| 16,777,216 | 13,539 | 102,168,248 | 14.2 / 10.7 | 494 / 590 |

The aggregate-size regression checked four UTF-8 files at 4 KiB, 1 MiB
and 64 MiB. At 64 MiB both kernels checked the same 102,789,858-byte
export, 13,788 declarations and 1,830 LLVM bytes. Official replay took
19.8 seconds at 490 MiB peak RSS. Fast replay took 11.1 seconds at 588 MiB.
One more byte failed before publication. Changing only a library comment
invalidated an earlier export with the same LLVM bytes.

A second run used the four-function entry, empty libraries and the target
`aarch64-apple-darwin` with data layout `e-m:o-i64:64-n32:64-S128`.
At 2,048 files both verifiers checked 23,006 declarations. At the 8,192-file
limit they checked the same 137,994,293-byte export, 53,822 declarations
and all 1,677 LLVM bytes. Official replay took 58.3 seconds at 501 MiB peak
RSS. Fast replay took 49.8 seconds at 417 MiB. At seal time the private
directories occupied 404,711,483 and 266,706,819 bytes, respectively.
One extra empty library triggered `E_LIMIT` before the compiler published proof input.

At 16 MiB the sealed run occupied 482,948,223 private bytes in Official and
380,769,604 in Fast. The loader rejected one additional byte with empty stdout.
Replacing the repeated comment with seeded hexadecimal text (seed 282)
gave 12,849 declarations at 4 KiB and 15,729 at 64 KiB. At 64 KiB both
verifiers checked a 107,296,343-byte export and the same 1,830 LLVM bytes.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --source-program-bytes 4096 65536 1048576 16777216
python3 experiments/compiler_validation/boxed_certificate/regression.py --require-source-program --file-counts 2 16 128 129
python3 experiments/compiler_validation/boxed_certificate/regression.py --require-source-program --aggregate-bytes 4096 1048576 67108864 --timeout 360
python3 experiments/compiler_validation/boxed_certificate/regression.py --require-source-program --package-entry-bytes 4096 1048576 16777216 --timeout 300
```

For a conditional, the certificate checks the typed graph, the chosen edge, the full
integer at the join and the complete printed module. Its subject imports the printer,
execution model and physical input decoder. The publication theorem also connects
the subject to the public emitter, Core and both MidIR phases. For a retained
dispatch callee, the family selects the method recorded for its key, and both
phases carry its specialization to the same printed function slot. The assembly suite
checks the selected comparison and rejects its saved certificate after removing the
contribution. [Certificate subject](../../../lean/VastitasOracle/FlowCertificate/Subject.lean) · [Publication theorem](../../../lean/VastitasOracle/FlowCertificate.lean)

For a control-flow graph, the certificate compares the printed lines and the
types of consecutive functions in chunks of at most 16 KiB of LLVM text. The
finite tables of the module have chunks of the same size. Each function is
checked against the signatures of all functions, which stand in a module of
their own. Lemmas of [FlowLines](../../../lean/VastitasOracle/FlowLines.lean)
join the chunks. A separate Lean worker proves the evaluated integer: Lean's
kernel decides the equality of the computed and expected integers.
Each verifier includes all these proofs and their dependencies in the regenerated
declaration prefix. The assembly log
reports elapsed seconds and peak resident memory for each worker.

Every program with an ordinary `main` has the same certificate, whatever values
it computes. Its subject holds the complete LLVM module and its bytes. The
modules `LLVMTables` and `LLVMLines` let the kernel check groups of finite
tables and functions and print their lines, `Authority` joins the groups, and
`FlowEvaluation` runs the entry to the integer result. The publication theorem
relates that integer to the original Core and both MidIR phases. The kernel
decodes the declarations of one module, such as a finite table, from at most
393,216 bytes of Lean text, and a longer one is rejected before any proof
([#1050](https://github.com/MGYamada/Vastitas/issues/1050)).
[Certificate subject](../../../lean/VastitasOracle/FlowCertificate/Subject.lean) · [Publication theorem](../../../lean/VastitasOracle/FlowCertificate.lean)

A storage program, one that allocates, borrows and fills storage and calls
numerical and tensor operations on it, also has a certificate of its own. Its
subject holds the checked graph of storage calls, branches and jumps that the
module makes. One module states the steps. Each further module has the kernel
print the lines of consecutive steps, of at most `STORAGE_CHUNK_BYTES` of
LLVM text, and compare them with the module. A helper module checks the
graph. The publication theorem relates the steps to the checked physical
schedule and the integer to the original Core. A storage module of more than
`STORAGE_MODULE_BYTES` (10,240) bytes is rejected before any proof
([#1071](https://github.com/MGYamada/Vastitas/issues/1071)).
`regression.py --suite storage` proves the payloads example in both modes and
has the kernel reject a changed byte of a step, a changed integer result and
a backward jump whose printed lines match the changed bytes.
[Certificate subject](../../../lean/VastitasOracle/StorageCertificate/Subject.lean) · [Publication theorem](../../../lean/VastitasOracle/StorageCertificate.lean)

On macOS arm64, the uncalled-operator package replayed 11,680 declarations and
all 1,829 LLVM bytes with a 1,536 MiB Lean allocator limit and a 120-second
per-worker timeout. The verifier processes used 415 MiB peak RSS for Official
and 849 MiB for Fast. With the same budgets, the ordered-calls program and a
dependency containing the metric-frame or indexed-record declarations each
returned 23 and reproduced all 2,311 corpus bytes in both modes.
For the latter two cases the exports contained 11,778 and 11,774 declarations,
respectively. These counts were measured before splitting long declaration lists into rows.
With the 16 indexed records split across two workers, the Official dependency
decoding peak fell from 1,578 to 1,085 MiB RSS. Fast preparation peaked at
1,075 MiB for the same dependency. Both modes checked the same 11,901-declaration
export. Corrupting only the last record also fails its row proof.

The declaration decoder alone was replayed on public requests with 8, 32 and
128 uncalled integer helpers plus an entry function at the same allocator
limit. To vary the number of indexed declarations through both external
checkers and the complete bytes, run the marker qualification. Package
assembly, namespace resolution and external kernel replay have separate costs.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --declaration-counts 8 32
```

From the repository root, build the matching frontend, checker and oracle, then run the qualification.

```sh
lake -d lean-kernel build vastitas-kernel
lake -d lean build VastitasOracle
cargo build --locked --bin vastitas
python3 experiments/compiler_validation/boxed_certificate/regression.py
```

To check another source, give the driver its path and the exact target arguments. Flat inputs accept repeated `--lib` arguments in load order. Packages use `--manifest-path Vastitas.toml`. The JSON report identifies the verifier, physical input count, target, ABI, integer result, complete byte length, revision digest and measured worker phases.

```sh
python3 experiments/compiler_validation/boxed_certificate/verify.py \
  --source llvm/fixtures/BoxedProgram.vast --mode fast \
  --target-triple x86_64-unknown-linux-gnu \
  --data-layout e-m:e-i64:64-n8:16:32:64-S128 \
  --save-candidate /tmp/boxed-program.ndjson
```

Using the same inputs, replace `--save-candidate` with `--candidate` to check an existing export in either mode. Both verifiers regenerate the statement and declaration prefix from the current input and check the exact standard axioms and transitive references. A supplied proof may use any supported proof term in this environment. The verifier reads the input once and passes a private snapshot to its worker.

The [authority revision fixture](../../../llvm/fixtures/authority-revision/Vastitas.toml)
grants a child module permission to extend the integer identity family. Use
`--manifest-path llvm/fixtures/authority-revision/Vastitas.toml` in place of
`--source` and add `--require-source-program`. Generate the export with
`--mode official --save-candidate`, then replay it with
`--mode fast --candidate` and the same inputs.

On macOS arm64, both modes checked one 109,411,479-byte export containing
13,771 declarations. Its certificate covers the two physical files, the
result 42 and all 1,069 LLVM bytes. Replay of the complete export took 11.90 s
and 437,272,576 bytes of peak RSS in Lean 4.35.0 and 16.87 s and 3,791,060,992
bytes in nanoda 0.4.19. The target was `arm64-apple-darwin27.2.0` with layout
`e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32`.
The native regression uses the same fixture and checks delegation changes
against the saved function revision.

A full-check experiment for this fixture proved the result of the public
LLVM checker in both preview and executable mode. The proof includes
acceptance of the original wire request, the selected Core and MidIR results
of 42, and the reparse of all 1,069 LLVM bytes. Local proof modules for this
experiment produced a sealed 364,702,174-byte export with 37,047 declarations.
Official Lean replayed it in 231.8 seconds at 1,315 MiB peak RSS. Nanoda
replayed the same export in 210.5 seconds at 7,453 MiB peak RSS. Both replay
workers had the same 360-second wall-time limit.

To seal an export of `E` bytes, the driver compares the entire supplied prefix
with its private authority file in 1 MiB chunks. It appends the remaining proof to
the private file, then publishes a second name for that inode. This pass takes
linear time in `E` and a constant number of chunk buffers. During sealing, private
export data occupies at most `E` bytes for a supplied candidate and `2E` for one
generated in the same invocation. These bounds cover export contents during this
pass. The Lean modules, logs and filesystem metadata have separate costs.

The driver and regression suite pass a 1,536 MiB memory limit to Lean during capture and elaboration.
Use `--memory MiB` to select another budget. A failed elaboration stops that case.
The CI runners use 6,144 MiB for the full suites. Each measured phase reports its peak RSS separately,
including the external checkers, whose memory use is outside Lean's allocator limit.

The file-count qualification varies the number of physical inputs to the same
four-function program. Each mode starts from the public compiler, reads the
source files, and compares all 1,830 LLVM bytes with the retained module. Fast
replays the complete export produced by Official. Each Lean worker elaborates
up to 128 file transitions. Its theorem composes the batch with any remaining
rows in order. The wire and scan share the captured JSON rows. The expected
files come from disk. Each flat library with a UTF-8 path uses the shared
three-field decoder theorem and supplies its own path, offset and size checks.
Identical contents share a proof of UTF-8 length.

The following physical-layout measurements predate the declaration decoder replay.
This macOS arm64 run used the same 1,536 MiB Lean allocator limit and 360-second
per-worker timeout for all three sizes, including the decoder's 8,192-file limit.
Each pair of measurements gives Official first and Fast second. Wall time
includes frontend checking, proof preparation and export auditing. The replay
column measures only leanchecker or nanoda. Peak RSS is the largest measured
child process. Private file bytes count unique regular files immediately after
sealing, including the generated proof when present. The runner removes each
case before starting the next size.

| Files | Certificate bytes | Wall time (s) | Replay (s) | Largest worker RSS (MiB) | Private files at seal (MiB) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 129 | 41,887,934 | 20.2 / 14.6 | 5.1 / 3.3 | 1,451 / 1,443 | 83.2 / 43.2 |
| 2,048 | 49,870,657 | 79.0 / 68.0 | 18.7 / 11.0 | 1,457 / 1,457 | 121.2 / 73.6 |
| 8,192 | 76,296,351 | 274.8 / 244.1 | 65.1 / 40.1 | 1,507 / 1,511 | 244.6 / 171.8 |

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --file-counts 129 2048 8192 --timeout 360
```

The byte-size qualification holds the program and file count fixed. It adds a flat
library with a multibyte UTF-8 comment and a seeded sequence of hexadecimal digits.
Libraries longer than 1,024 Unicode scalars use leaves of up to 128 scalars.
Lean checks that each literal spells its list of characters and proves its byte
length from their UTF-8 widths. A balanced tree adds the checked lengths. A
worker emits up to 128 tree nodes per module. Equal leaves and equal
pairs share definitions. Constructing the tree takes a linear number of leaf
and join visits. These measurements cover two physical files on macOS arm64
with a 120-second timeout per worker and a 1,536 MiB Lean allocator budget.

| Library bytes | Exported declarations | Wall time (s), Official / Fast | Replay (s), Official / Fast | Largest worker RSS (MiB), Official / Fast |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 6,132 | 16.3 / 12.9 | 4.1 / 2.7 | 1,438 / 1,430 |
| 16,384 | 6,324 | 21.1 / 21.9 | 4.4 / 3.0 | 1,447 / 1,443 |
| 65,536 | 7,092 | 38.0 / 32.8 | 5.8 / 3.8 | 1,448 / 1,444 |
| 262,144 | 10,164 | 107.1 / 101.4 | 11.1 / 8.2 | 1,470 / 1,467 |
| 1,048,576 | 22,453 | 370.1 / 354.4 | 30.3 / 18.5 | 1,536 / 1,538 |

Both modes check the same export and all 1,830 retained LLVM bytes at each size.
At 1 MiB the two verifiers checked the same 88,296,881-byte export.
The single-entry and four-file sweeps below exercise the file and aggregate limits with repeated text.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --library-bytes 4096 16384 65536 262144 1048576
```

For a single flat input, the physical layout theorem checks the two root-source
fields, the protected package identity, the filename, its path bytes and the
entry's checked UTF-8 byte length. Appending a 64 KiB repeated comment to the
four-function entry previously exceeded the conversion recursion limit. On
macOS arm64 both workers checked the resulting single-file revision, all 6,066
declarations and the same 1,830 LLVM bytes. Official took 14.9 seconds end to
end with a 3.9-second replay. Fast took 10.6 seconds with a 2.5-second replay.
The boxed suite also changes the final chunk of a single-function entry and
checks that the earlier certificate fails for the revised source.

For a flat entry followed by libraries, the proof checks the canonical root
fields, file count and first table row against the same protected filename
and entry text. A 64 KiB comment in the entry of a two-file compilation
previously exhausted the conversion recursion budget in two places. The
header and first-row theorems reuse the entry's checked extent. Both modes
check all 1,830 LLVM bytes. The inputs suite changes the first wire path and
the last physical library path across two proof batches. Lean rejects each.
A joint run at the 8,192-file limit appends a comment containing 4,096 copies
of `0123456789abcdef` to the four-function entry. The 120-second per-worker
timeout and 1,536 MiB Lean allocator budget apply to both modes. Official and
Fast accept the same 76,730,387-byte export with 38,990 declarations and the
retained 1,830 LLVM bytes. End-to-end times are 276.4 and 248.2 seconds.
The external checkers take 65.1 and 39.3 seconds. Peak child RSS is 1,514
and 1,512 MiB respectively.

With observation-bearing functions checked in batches as well, Official rebuilt
the certificate for 8,192 physical inputs in 313.6 seconds. An isolated Fast
run then rebuilt the statement and checked the same 120,072,982-byte export in
270.4 seconds. Nanoda checked all 43,110 declarations in 39.1 seconds at
390 MiB peak RSS. The largest child used 1,588 MiB in Official and 1,353 MiB
in Fast. Both runs used a 360-second limit per worker and a 1,536 MiB Lean
allocator limit. All 1,830 LLVM bytes matched the retained boxed module.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --file-counts 8192 --with-entry-comment
```

The single-entry byte sweep uses a repeated multibyte pattern and keeps the
four compiled functions fixed. A 15 MiB file produces a compact tree because
equal chunks share definitions. The two modes checked the same 6,334
declarations and all 1,830 LLVM bytes in 33.6 and 29.2 seconds. Peak worker RSS
was 1,446 and 1,443 MiB. The checker work for this pattern depends on the
number of distinct chunks as well as the total source size.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --entry-bytes 1048576 4194304 15728640 16777216
```

The packaged entry sweep uses the selected integer comparison in an edition 2026
manifest and a repeated UTF-8 comment in its root module. The header uses the
proved byte length to check every root module span. The file row checks the
same length, entry offset, path, accumulated bytes and manifest ownership.
The inputs regression moves the root module end one byte past the physical
entry and requires Lean to reject the span. Both modes returned 42 and checked
all 2,382 corpus bytes at each size on macOS arm64 under the same 120-second
worker timeout and 1,536 MiB Lean allocator limit.

| Entry bytes | Declarations | Wall time (s), Official / Fast | Replay (s), Official / Fast | Largest worker RSS (MiB), Official / Fast |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 6,204 | 20.0 / 15.0 | 4.7 / 2.8 | 1,364 / 1,364 |
| 65,536 | 6,287 | 19.0 / 15.4 | 4.4 / 2.8 | 1,372 / 1,360 |
| 1,048,576 | 6,368 | 20.8 / 17.1 | 4.4 / 2.7 | 1,368 / 1,368 |
| 15,728,640 | 6,450 | 42.6 / 40.6 | 4.4 / 2.8 | 1,373 / 1,365 |
| 16,777,216 | 6,540 | 29.7 / 26.4 | 4.3 / 2.8 | 1,369 / 1,369 |

The 15 MiB entry yielded a 39,488,821-byte proof export. Private files at
sealing occupied 215,206,428 bytes for Official and 175,710,536 for Fast.
Repeated chunks share proof terms. The four-file sweep below keeps the flat
function graph fixed while increasing aggregate source size.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --package-entry-bytes 4096 65536 1048576 15728640 16777216
```

At exactly 16 MiB the flat entry yielded 6,338 declarations and all 1,830
corpus bytes in both modes. Official took 37.2 s and Fast took 32.0 s. The
16 MiB packaged entry measurement includes the non-entry file proof for its
manifest. Both modes checked the same 40,362,182-byte export. The public
proof input includes the original wire once, alongside the remaining revision
fields from the same artifact. A change to a revision field fails independent
capture. The standalone receipt retains its 16 MiB transport limit. The loader
rejects an entry one byte over its file limit. [CLI reference](../../../docs/guide/cli.md)

Four flat files with different prefixes and repeated UTF-8 comments exercise
the aggregate limit. At 64 MiB, each file is exactly 16 MiB. Both modes
checked the same 41,952,372-byte export, all 6,455 declarations and every
byte of the 1,830-byte boxed module on macOS arm64. Official took 47.5 s and
Fast took 44.2 s. The largest worker reached 1,631 and 1,632 MiB RSS
respectively under the 1,536 MiB Lean allocation limit. At sealing the
private files occupied 454,532,566 and 412,571,548 bytes. The physical
source reader compares the original file contents in slices of at most
64 KiB of UTF-8. An additional one-byte file exceeds the aggregate limit.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --aggregate-bytes 65536 16777216 67108864
```

The distinct-comment sweep fills the files with seeded Base64 text. On macOS
arm64 the original character-list witnesses passed at 65,536 source bytes.
Both modes checked one 108,784,087-byte export with 15,829 declarations and
all 1,830 LLVM bytes. Official replay took 72.5 seconds and Fast replay took
35.3 seconds. The largest measured worker reached 1,554.3 MiB RSS. The
64 MiB aggregate limit for distinct text remains open.

With separate packed character witnesses, Lean checks that every unpacked chunk
spells its corresponding string literal. For each size, Official and Fast
replay the same export, preserve the integer result and compare all 1,830
LLVM bytes with the retained module. Both runs use a 360-second per-worker
timeout and a 1,536 MiB Lean allocator limit.

| Source bytes | Export bytes | Declarations | Replay (s), Official / Fast | Largest worker RSS (MiB), Official / Fast | Private bytes at sealing, Official / Fast |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 65,536 | 105,039,006 | 15,835 | 62.4 / 44.2 | 1,546.0 / 1,534.0 | 239,156,296 / 134,106,919 |
| 262,144 | 113,508,388 | 25,051 | 172.5 / 95.7 | 1,557.5 / 1,553.4 | 281,395,841 / 167,877,082 |

At 256 KiB the source-text proof batches took 418.1 seconds in Official
and 313.5 seconds in Fast. The byte-extent batches took 250.0 and 153.2
seconds respectively. These are sums of worker wall times. The table
reports disk usage at sealing and peak RSS of individual workers.

An experimental 1 MiB run used 512-character leaves to generate one
116,189,251-byte export with 25,051 declarations. Each external checker
reached the 360-second replay limit on that same sealed export. The largest
paired success for distinct text remains 256 KiB.

The verifier shares the packed literal spelling proof between the physical
byte extent and the public source scan. Each checked append proves both the
combined byte extent and absence of scanner triggers across the join. A Lean
regression rejects a trigger split across two otherwise clear chunks. With
8,192 distinct source bytes, both kernels accept the same 102,505,474-byte
export with 13,029 declarations and the same 1,830 LLVM bytes. Official replay
takes 12.0 seconds and nanoda takes 7.5 seconds on macOS arm64.

A source text that contains a scan trigger cannot use the checked joins. The
kernel instead runs the exact-declaration scan of a request without exact
declarations or realizations on the text. Each text has its own `Scan` module.
The scan reads the text through a slot tree reader. A slot numeral holds 21 bits for each byte
position: one plus the code point of the character that starts there, and 0
inside a character. Each leaf literal of the text's binding spells its own
character list, and the spellings join along the binding's tree, so no
declaration spells the whole text at once. The slot tree follows the same
tree. Each of its leaves covers at most 128 characters and holds the slots of
its characters from byte 0, so one `decide +kernel` checks its numeral and
byte extent alone, and equal subtrees share that check. A node records the
byte extent of its left subtree. `treeReader_eq` proves that the reader is the
public reader of the text. Its peeks read through chunks of at most 1,024
bytes. Each subtree of at most that size is read through its numeral, which
the kernel assembles with big-number shifts from the checked leaves the first
time a peek needs it, so no declaration writes that numeral out. A larger
subtree is read through its halves. A peek compares its position with the
splits above its chunk, then takes one shift and one remainder of the chunk's
numeral, whatever the size of the text. When peeks read the numeral of the
whole tree, each shift copied a number as large as the text, and nanoda
replayed a 32 KiB scan in 68 seconds against 9 seconds at 8 KiB. Lean rejects a leaf numeral or extent that
does not encode its characters and a node whose split is not its left extent.
The statement of each scan holds for any path at the text's offset, so the
row proof only checks that the physical text equals the binding and never
looks a row up by its index.

The kernel checks the scan in segments
([#1038](https://github.com/MGYamada/Vastitas/issues/1038)). The kernel's scan
is a step function over an explicit state: cursor, scope, module path and
request. No step reads the external modules found so far, so the step
returns the one it declares, if any, and the scan collects them outside the
state. The request of this scan has no edit declarations, exact headers or
realizations, so no step changes it (`ScanSegments.scanStep_quiet`). The
capture runs the same scan and ends a segment before the first step that
would end more than 1,024 bytes past its start, so a longer segment is a
single step. Its trace records the steps of each segment and the
state after it without the request. For each segment, one `decide +kernel`
evaluates `reaches`, which runs that many steps from the previous boundary
and compares the state it reaches with the next boundary. The last segment
evaluates `finishes`, which requires the scan to end without an error.
`Ends.step` chains the segments from the last one, and `segmentedCanSkip`
proves the text's `CanSkip` when the steps of all segments are at most the
fuel of the public scan. The trace only proposes states: Lean rejects a
forged boundary, an extra step, a skipped boundary and an early end. The
kernel holds the states of one segment at a time, so the memory of a scan no
longer grows with its text. The work of a segment grows with its bytes and
with the module path at its start, which the kernel compares at the boundary,
so the verifier requires at most 8,192 bytes of both together. A step reads
one token with the comments and whitespace before it, and a string or a
`resource` function is one step. A step cannot be split, so 8,192 bytes of
consecutive comment lines, or a longer string or `resource` function, fail
before any proof module is checked. The texts of a program
with a trigger share a budget of 24,576 bytes, checked before any proof.

The previous reader looked characters up through the certified pieces of a
manifest, about 3 milliseconds for each peek. Its scan of a 1,105-byte
standard library module took 2.4 seconds in Lean's kernel, and the slot
reader's takes 0.3 seconds. Each scan below is measured on macOS arm64 as one
module elaborated alone, then exported and replayed. The export of a scan also
holds the closure of the scanner, the reader and `segmentedCanSkip`. Replaying
that closure alone takes about 3 seconds and 0.2 GiB in nanoda and 4 seconds
and 0.14 GiB in `leanchecker`. The costliest measured text repeats a
one-letter word on each line. At 8, 16, 24 and 32 KiB its segments elaborate
in 7.6, 14.6, 22.0 and 28.1 seconds with at most 1.20 GiB of peak RSS. They
replay in 9.0, 17.9, 21.4 and 28.0 seconds in nanoda and in 11.8, 17.7, 25.7
and 34.5 seconds in `leanchecker`. The peak RSS of `leanchecker` stays at
0.40 GiB, but that of nanoda grows with the scanned bytes: 1.45, 2.94, 4.05
and 4.56 GiB. One-line functions, and functions in modules nested eight deep
with 40-byte names, cost a little less. Comment lines and multibyte
characters cost a third or less. Comment steps of almost 8 KiB each, the
longest segments, elaborate with 1.48 GiB.

The replay of a program checks its whole export in one worker, within 120
seconds and 6 GiB. The standard library package below replays in 18.6 seconds
in nanoda and 28.7 seconds in `leanchecker`, including about 11 KiB of
scanned text, and the macOS runner of CI has replayed it 2.4 to 2.9 times
slower. From these figures, 24 KiB of the costliest text in all would replay
there in about 85 seconds in nanoda and 100 seconds in `leanchecker`, and
32 KiB would exceed 120 seconds. So the texts of a program with a trigger,
its dependencies' included, share a budget of 24,576 bytes. Through the
public CLI, a flat 24 KiB text of comment lines with a function in each KiB
proves in 46.0 seconds in Fast, of which nanoda takes 9.5 seconds and
1.58 GiB, and in 49.8 seconds in Official, of which `leanchecker` takes 13.3
seconds. `scanned_texts_prove_in_segments_up_to_the_scan_budget` proves such
texts of 6, 12 and 24 KiB in both modes. Dense code meets
other bounds first: the proof of operator names for 8 KiB of it needs
5.3 GiB with or without a trigger
([#1061](https://github.com/MGYamada/Vastitas/issues/1061)). Texts up to the
16 MiB file limit need a cheaper scan in the kernel and in nanoda
([#1062](https://github.com/MGYamada/Vastitas/issues/1062)).

A package that depends on the standard library and returns 0 reads 23
physical files: six manifests, its entry and 16 standard library modules.
Ten of those modules contain a trigger, the largest 2,136 bytes, and the
kernel scans each of them in segments. The public `check --mode=fast` of a
debug build sealed a certificate of 17,247 exported declarations in 106
seconds, of which nanoda took 18.6 seconds and 1.65 GiB of peak RSS.
`check --mode=official` sealed the same certificate in 115 seconds, of which
`leanchecker` took 28.7 seconds and 1.33 GiB. When the entry also holds a
trigger and comment lines that fill the scan budget, the certificate has
17,900 declarations: nanoda takes 20.7 seconds and 1.68 GiB, and
`leanchecker` 32.4 seconds and 1.33 GiB. Three changes of
[#1039](https://github.com/MGYamada/Vastitas/issues/1039) brought the replays
near these times. While each
manifest module indexed the file array of its own row, nanoda compared that
array with the full one for every manifest and took 88.5 seconds and 8.1 GiB.
While `cbv` proved each row's and package's decoder equation, the export took
489 MB, nanoda 43.5 seconds and `leanchecker` 74.4 seconds. While the scans
read the certified pieces, they took about 15 seconds of each replay, nanoda
35.5 seconds and `leanchecker` 44.6 seconds. Evaluating the six packages'
decoders now takes about 5 seconds of each replay. The compiler proof jobs of
CI prove this package in both modes through
`std_dependent_packages_scan_texts_with_triggers_in_the_kernel`. In its first
run, nanoda took 46.4 seconds on the Linux runner and 56.4 seconds on the
macOS runner, and `leanchecker` took 67.8 and 87.0 seconds. The slowest
elaboration worker took 15.8 and 25.5 seconds. Every worker stayed under the
120-second limit, and none exceeded 2.5 GiB of peak RSS. In that run the
physical inputs were named by their absolute paths, so the export's size
depended on where the package lay: it had 16,770 declarations on Linux and
16,912 on macOS. They are now named by package labels, so the export no
longer depends on the directory
([#1046](https://github.com/MGYamada/Vastitas/issues/1046)).

With the same 65,536 source bytes and worker limits as the earlier run, both
verifiers accept the 104,500,885-byte shared export with 14,821 declarations.
They compare the same 1,830 LLVM bytes and full integer result. The sum of
source-text and byte-extent elaboration times falls from 232.9 to 75.9 seconds
for Official and from 182.9 to 107.1 seconds for Fast. Official replay takes
34.5 seconds and nanoda takes 44.3 seconds in this run.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --require-source-program --distinct-aggregate-comments --aggregate-bytes 65536 262144 --timeout 360
```

Official passes that snapshot to Lean 4.35.0’s `leanchecker --from-export`. It starts from an empty kernel environment and checks the reconstructed quotient primitives. Fast passes the same export to nanoda 0.4.19 and requires its exact declaration count. The qualification depends on the frontend, execution of the public Lean checker, the exporter and construction of the concrete subject from their outputs.

The four functions in `boxed-program.ll` return −226854911280625642308916404954512140972 before the host projects this integer to status 84. Both workers accepted the same 5,840-declaration export for all 1,830 bytes. The regression also accepts an alternative proof of the same proposition and rejects a foreign theorem, an ill-typed proof, a one-byte change to an add operand, a substituted source text and a changed package version. [Retained LLVM module](../../../llvm/src/boxed-program.ll)

The single-function program computes the integer quotient of 3²⁵⁶ by 7. Its intermediate squares exceed the constant folder’s work budget, so the compiled entry contains eight calls to the multiplication shim. Both workers check the same certificate for the full 403-bit result and all 1,977 bytes. [Vastitas source](../../../llvm/fixtures/SingletonPower.vast) · [LLVM module](../../../llvm/src/singleton-power.ll)

For each compilation the driver reopens the physical files, compares their bytes with the captured input and recomputes their offsets. The proof identifies this ordered snapshot with the layout decoded from the wire. For packages the driver follows the TOML dependencies from the root manifest and checks the package names, versions, editions and root source paths. Lean replays each module declaration at its source tokens. From these declarations the driver looks up both supported file names for each external module and checks the spelling of each path component. It checks every file occurrence in depth-first declaration order, including two names that resolve to the same file. Directory lookup and symlink resolution depend on the host filesystem. [Physical input decoder](../../../lean-kernel/VastitasKernel/PhysicalSources.lean) · [Checked module spans](../../../lean-kernel/VastitasKernel/FiniteSourceFiles.lean)

For each edition 2026 manifest the driver reconstructs the ordered dependencies from
the preserved TOML text and resolves their paths on disk. It visits packages in
dependency order and records each shared package once. Flat compilations use the
reserved flat owner. The per-input Lean proof checks this graph and the wire's
compatibility flag against the same header and package decoders as the public compiler.
Given a publication, both the straight-line and control-flow theorems identify
these owners with those in its checked program. [Package graph proof](../../../lean/VastitasOracle/CertificatePackages.lean)

The inputs suite calls the same integer helper through a flat library and through an external module in a dependency. The flat case places the edited helper in file 129, immediately after the first proof batch. The package has five physical inputs. Editing a comment in its dependency manifest changes the function revision and preserves all 1,127 LLVM bytes. The suite checks both verifier modes and rejects the earlier proof after that edit.

A dependency's manifest and external module each contain a separate repeated
UTF-8 comment. The file-row theorem checks the path, offset and manifest-set
transition using the protocol decoder. It uses the proved byte length of the
actual text to restore the row and enforce both size limits. The inputs suite
swaps the two same-length file contents independently and checks that Lean
rejects each substitution. The size sweep compares every LLVM byte with a
public compilation of the same package before either file is padded. Adding one
byte to either dependency file at 16 MiB produces `E_LIMIT` and no proof input.

On macOS arm64 both verifiers checked all 1,127 LLVM bytes and the same export
at each size. The worker timeout was 120 seconds and the Lean allocator limit
was 1,536 MiB. The measured RSS includes memory outside the Lean allocator.
When this table was measured the export recorded absolute manifest paths, so its byte
size varied across workspaces. Package labels now keep it the same in every directory
([#1046](https://github.com/MGYamada/Vastitas/issues/1046)).

| Bytes per dependency file | Declarations | Export bytes | Wall seconds (Official / Fast) | Largest worker RSS, MiB (Official / Fast) |
| ---: | ---: | ---: | ---: | ---: |
| 65,536 | 6,185 | 39,402,103 | 19.9 / 15.3 | 1,440 / 1,436 |
| 1,048,576 | 6,267 | 39,438,561 | 20.8 / 16.3 | 1,444 / 1,440 |
| 16,777,216 | 6,364 | 39,489,681 | 32.8 / 29.0 | 1,554 / 1,555 |

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --dependency-file-bytes 65536 1048576 16777216
```

The package entry passes the boxed 21 directly to `@vq_f0`, then calls
`@vastitas_release_v1` on that argument. The helper passes it twice to the
integer addition shim and returns 42. Lean 4.35.0's `emitFullApp` looks up
a static callee, loads its arguments from their slots, builds the call and
stores its result. This comparison uses the pinned emitter source.
[Pinned emitFullApp](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Compiler/IR/EmitLLVM.lean#L755-L774)

The boxed publication theorem places each resolved implementation, classification and indexed family
in Core and in both MidIR environments for the same revision and complete bytes.
The Lean certificate generator shares repeated source text and paths as closed string definitions.
It constructs long strings by appending short literals. The physical layout equality still covers every UTF-8 byte.
In a local macOS arm64 replay of the four-file indexed-record package, this changed certificate
elaboration from 37.77 to 19.30 seconds. Lean 4.35.0 and nanoda both verified the same
2,311 LLVM bytes under the 120-second per-worker limit.

The input suite compiles the ordered calls against three separate dependency fixtures.
Each compilation reads four physical files. Official and Fast replay the same certificate
for that compilation. The first fixture changes an implementation marker, a classification
domain, the slots of a family constraint, a package index and a descriptor primitive.
The second changes a Gram entry, the subject of metric evidence and a moving frame with
its inverse. The third changes a scale magnitude, the order of a basis and an algebraically
equal manifold witness. Each of the eleven edits preserves the 2,311 LLVM bytes and result
23 and invalidates the certificate from before the edit. [Ordered calls](../../../llvm/fixtures/OrderedCalls.vast) · [Retained LLVM](../../../llvm/src/ordered-calls.ll)

The assembly suite replays the same certificate in both modes for a three-package program. Six physical files fix the owner of the family, the contribution selected by the borrow block, and the protected `Int + Int` operation. The 2,051 certified LLVM bytes contain the selected method and all four specializations of its unselected sibling. [Assembled program](../../../llvm/fixtures/borrowed-operator/main.vast) · [Checked LLVM](../../../llvm/src/borrowed-operator.ll)

The physical layout proof checks each file at its incoming byte offset and tracks
the remaining manifest names before composing the rows. On the same macOS arm64
host, nanoda replay of the six-file program took 9.5 seconds and 3,499 MiB peak
RSS before this change. With literal LLVM lines and shared file prefixes it took
3.1 seconds and 479 MiB. Both verifiers replayed 5,889 declarations for the
current certificate and obtained 42 and the same 2,051 LLVM bytes. The assembly
regression checks a 1,536 MiB RSS budget for this nanoda worker.

For `F` file rows and `P` packages, the generator emits one step proof per row and one
header proof. The layout checker uses a balanced manifest set with logarithmic lookup in
`P`. Each comparison checks the UTF-8 length first, then inspects at most the full label
on a tie. The measurements at the file-count limit use short flat libraries.
The source-byte limit and large manifest graphs have separate costs.

The following dependency-depth measurements use the stage certificate. The sweep
calls a helper in a shared leaf package. The root
loads that leaf directly and also reaches it through a chain of manifests.
Each package contributes its manifest and one source file. On macOS arm64,
Official and Fast replayed the same certificate at 2, 8, 32 and 64 packages. Each
run returned 42 and matched all 1,127 LLVM bytes of the two-package reference.
The worker timeout was 120 seconds and the Lean allocator limit was 1,536 MiB.

| Packages | Files | Declarations | Export bytes | Replay seconds, Official / Fast | Replay peak RSS in MiB, Official / Fast |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 10,292 | 82,678,338 | 20.9 / 12.5 | 326 / 642 |
| 8 | 16 | 11,315 | 90,020,303 | 13.7 / 7.7 | 353 / 960 |
| 32 | 64 | 12,343 | 92,544,869 | 34.0 / 19.1 | 365 / 1,313 |
| 64 | 128 | 13,701 | 95,876,485 | 89.3 / 53.1 | 434 / 1,488 |

Each forwarding package has one empty public root. Its proof reuses the
public module decoder equation and supplies the package's own module row,
source span, ID and ordered dependencies. Lean rejects the saved witness
when the span or dependency alias changes. A 65th package on the path to
the already loaded leaf produced `E_LIMIT` and no proof input.

The certificate assigns each UTF-8 path a base-256 integer. A leading one
preserves the byte length. Lean checks every assigned integer and proves the
encoding injective. It then tracks membership in the checker's manifest set
through each insertion and removal using a set of integers. This avoids
recomputing path comparisons when replaying the proof for each file. Shared
UTF-8 fragments carry their NUL checks, and appending a file carries its new
array size. The physical layout checks the path bytes, file contents and offsets.

```sh
python3 experiments/compiler_validation/boxed_certificate/regression.py --package-depths 2 8 32 64
```

The selected-projection fixture retains both pair field functions and both scalar methods.
The assembled contribution returns the second element, 19, while the default returns the first, 7.
Official and Fast verify the 1,968-byte selected module. Changing the assembly invalidates its certificate.
[Pair field selection](../../../llvm/fixtures/SelectedProjection.vast) · [Checked LLVM](../../../llvm/src/selected-projection.ll)

The assembly suite also selects a method that negates its boxed integer argument.
Its retained caller and the identity sibling agree on their signature and produce opposite
signs for 2¹²⁸ + 43. Switching the selected method invalidates the saved certificate.
[Unary method](../../../llvm/fixtures/AssembledNegation.vast) · [Checked LLVM](../../../llvm/src/assembled-negation.ll)

The pair fixture uses an edition 2026 manifest and one source file. Both certificate workers check the same five-function module. The unbounded integer calculated by the selected method's caller is 42. Its bytes retain the default method and the selected contribution. [Pair-valued assembly](../../../llvm/fixtures/BoxedPairs.vast) · [Checked LLVM](../../../llvm/src/boxed-pairs.ll)

The assembly suite also checks a `Nat → Int` method selected by `apply exact`.
The module contains the selected conversion, the entry, and its zero-returning
sibling. Both certificate workers check the full integer 2¹²⁸ + 43 and all
1,376 bytes. Binding the argument to a local before conversion preserves every
LLVM byte. Removing that local and replaying its certificate fails because the
function revision identifies the body that introduced the local. Native integer probes distinguish this result from 2¹²⁸ + 299,
which has the same exit status. [Conversion source](../../../llvm/fixtures/AssembledConversion.vast) · [LLVM module](../../../llvm/src/assembled-conversion.ll)

The same suite checks a second package that seals the family and returns 7 without calling it. Official and Fast verify the 1,756-byte module, including all five method specializations and the entry. [Uncalled operator package](../../../llvm/fixtures/uncalled-operator/main.vast) · [Checked LLVM](../../../llvm/src/uncalled-operator.ll)

The composition theorem takes the dependent publication witness from the public emitter and the checked stage certificate. It connects the returned Core, optimization and execution MidIR, complete LLVM module, parser and hosted status to the same integer. General per-build source admission proofs, additional LLVM profiles and native linking remain separate release obligations. [Composition theorem](../../../lean/VastitasOracle/FlowCertificate.lean) · [LLVM corpus](../../../llvm/docs/README.md)
