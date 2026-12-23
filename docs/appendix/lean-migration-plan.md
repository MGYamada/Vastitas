# Vastitas の Lean 移行計画（v0.1.1〜v0.1.9）

v0.1.1 から v0.1.9 までの9版で、Vastitas のコンパイラと自前の C ランタイムを Lean に移す。
**移行を終えた機能の旧実装は、その版で削除する。**
v0.1.9 では自前の手書き Rust をゼロにし、Rust の直接依存を `llvm-sys` だけにする。

v0.1.1 の Lake と LLVM 経路、v0.1.2 のホスト操作、v0.1.3 の単一ファイルと `--lib` の処理、v0.1.4 のパッケージの処理は、実装と検証を終えた。v0.1.5 では純粋関数のループを先に実装し、Fast と Official の検証処理を移した。v0.1.6 以降の状態は **Planned**。移行方針は確定している。版ごとの完了条件は各版で求める証拠を示す。
[従来のロードマップ](../guide/historical-roadmap.md#release-gates-and-performance)で
v0.4.0 に置いた [フロントエンドと CLI の Lean 化](https://github.com/MGYamada/Vastitas/issues/152)を前倒しする。
この期間は `llvm-sys` を維持する。

## 確定した方針

- **ビルドと配布。** v0.1.1 からリポジトリのルートで `lake build` を実行すると、対応する `vastitas` と `vastitas-kernel` が揃う。
  crates.io への公開は [v0.1.0](../guide/installation.md#install-the-release-crate) で終了し、公開済みの版は残す。
  macOS arm64 と Linux x86-64 向けにはビルド済みアーカイブも提供する。
- **入力形式ごとの切り替え。** 単一ファイルと `--lib` を先に移し、次に `--manifest-path` を移す。
  `check` と `build` は同じ解析経路を使う。移行後に Lean がエラーを返したら、その診断を利用者に返す。Rust での再試行は禁止する。
- **共有処理の削除。** 未移行の呼び出し元がある間だけ共通の Rust コードを残す。
  最後の呼び出し元を移す変更で、旧実装、切り替えフラグ、専用の型と依存を一緒に削除する。
  比較に必要な旧動作は Git 上の過去の版と固定した入出力から再現する。
- **full Lean の範囲。** CLI、ソース解析、検証の実行管理、コード生成、リンク制御、自前のランタイムを Lean で記述する。
  ビルド処理、テスト、実験用ツール、外部関数の接続部分にも手書き Rust を残さない。
  LLVM、Lean の標準ランタイム、OpenBLAS などの外部ライブラリは利用する。
- **ランタイムの実装。** 通常の Lean 関数と、Lean で定義した低水準命令からの LLVM IR 直接生成を併用する。
  例えば、確保済みの出力先へのコピーは、時間、追加の割り当て、要素ごとの参照カウント、コピー量を測って方式を選ぶ。
  性能比較用の独立した C 実装は製品にリンクしない。

## 9版の工程表

| 版 | 到達点 | その版で削除するもの |
| --- | --- | --- |
| v0.1.1 | Lake で CLI とカーネルを構築し、LLVM だけで実行ファイルを生成する | Rust の公開 CLI 入口と引数解析、Cargo 向け公開処理、生成 Lean ソースを C に変換する経路 |
| v0.1.2 | Lean が入出力を保護し、カーネルと監査を起動する | Rust の起動、照合、プロセス制御、監査の旧経路 |
| v0.1.3 | 単一ファイルと `--lib` を Lean で解析できる | この入力形式専用の解析、名前解決、要求生成 |
| v0.1.4 | パッケージを含む全入力を Lean で解析できる | Rust のパッケージ処理、共有パーサー、ソース IR |
| v0.1.5 | 純粋関数でループを使える。Lean が Fast と Official の証明と再検査を管理する | Rust の検証処理と証明用ワーカー管理 |
| v0.1.6 | LLVM ビルドを Lean が完結させる | 残る手書き Rust、移行用の接続、旧ビルドスクリプト |
| v0.1.7 | 任意精度整数、ペア、ストレージ、対角演算が Lean 実装で動く | 対応する C ランタイムと接続コード |
| v0.1.8 | 数値演算と GEMM も Lean 実装で動く | 残る自前の C ランタイム、数値演算用の旧接続 |
| v0.1.9 | 両 OS でクリーンビルド、配布、性能を確認できる | 旧経路を前提とした移行期間専用の検査設定 |

各版は前版の検査を引き継ぐ。v0.1.6 までに手書き Rust を、v0.1.8 までに製品の自前の C 実装を削除し、
v0.1.9 はそれらがなくても同じソースから配布物を再構築できることを確認する。

### v0.1.1　Lake と公開 CLI

**実装状況。** [導入と旧版からの更新](../guide/installation.md#upgrading-from-v010)と
[CLI の処理順](../internals/driver.md#the-command-line)を参照。
Lean が引数を解析し、移行期間中は C の接続部と Rust のホストを介して未移行の処理を起動する。
この接続は v0.1.6 までに削除する。両 OS の検査が揃うまでは完了としない。

**LLVM への切り替え。** v0.1.1 から `build` は LLVM 専用とする。`--llvm-preview` は互換用に受け付ける。
`check` は従来の言語検査を維持する。LLVM に変換できない正しい入力は `build` で
`E_UNSUPPORTED` として拒否し、既存の出力を保つ。カーネルの `emit` と、生成した Lean ソースを
一時 Lake プロジェクトでコンパイルする処理を削除する。証明用のモデルを実行経路に接続しない。

**未対応入力の移植。** 正確な整数演算を扱う LLVM 経路では、単一ファイルとパッケージの
`fn main` で `println!(式);` と `let x = show!(式);` を使える。前者は値を標準出力へ、
後者は式と値を標準エラーへ書く。出力を含む LLVM 全文と整数の結果を検証し、実際の書き込みは
実行テストで確認する。幾何演算など、LLVM に未対応の処理を含むプログラムには引き続き制限がある。

v0.1.2 では [例の一覧](https://github.com/MGYamada/Vastitas/blob/main/examples/corpus.toml) に LLVM 未対応の 34 件を記録した。
各例の終了値と標準出力・標準エラーは [v0.1.0](https://github.com/MGYamada/Vastitas/tree/87e34b62eb4ce5bd6a2a78c785e6b9b69eda899c) の同じ ID の例と当時のライブラリで測定した。
`package.safediv` が実行可能になり、未対応は幾何型を使う単一ファイル 4 件とパッケージ 29 件。
これらは `check` の成功と `build` の `E_UNSUPPORTED`、出力ファイルが作られないことを検査する。
v0.1.3 では単一ファイルの関数、v0.1.4 ではパッケージを検査し、v0.1.5〜6 では証明とリンクへの対応を進める。
幾何型と原始演算の LLVM への変換は [#1018](https://github.com/MGYamada/Vastitas/issues/1018) で進める。
v0.1.4 の後に、引数と結果がすでに MidIR の型である原始演算の呼び出しに対応し、未対応の例は 33 件から 28 件に減った。
ストレージは v0.1.7、数値演算は v0.1.8 で検証する。各入力を移植した版で拒否テストを実行結果、
標準出力、標準エラーの比較に切り替え、改変した要求の拒否も確認する。v0.1.9 で残件を監査する。

**実装。** ソースビルドの入口を Lake に統一し、Lake が `cargo build --locked` で未移行の Rust をビルドする。
Lean が公開コマンド、オプションの組み合わせ、ヘルプ、版表示を扱い、未移行部分には解析済みの設定を渡す。
ファイル名を表す引数は、UTF-8 に変換できない場合も元のバイト列を保つ。
配布時はビルド済みのコマンドを直接起動する。旧版からの更新手順には実行ファイルの選択とカーネルの切り替えを含める。

**削除。** [Rust の入口とオプション解析][driver]、新規の crate 配布に固有の手順と CI を削除する。
ソース配布物を別ディレクトリに展開してビルドする検査に引き継ぎ、必要ファイルの欠落や環境設定ファイルの混入を検出する。

**完了条件。** 両 OS のクリーンな作業ツリーでビルドし、`--help`、`--version`、不正な引数、診断先、終了値を旧版と比較する。
両入力形式で `check`、`build`、生成物の実行を通す。最初の Rust テストを削除する前に、
[仕様検査][spec-check]が移行先の Lean テストと CI での実行を追跡できることを確認する。
両 OS で移行前のコンパイル時間、メモリ、作業ディスク、生成物の実行コストを記録し、以降の比較条件を固定する。

### v0.1.2　ホスト操作と独立カーネル

**実装状況。** [ドライバー](../internals/driver.md)の `cli/Files.lean` が入力の上限、同一ファイルの判定、
証明用ロックと出力の置換を扱う。`cli/Process.lean` がカーネル、監査とリンクの子プロセスを管理する。
`cli/Kernel.lean` が実行ファイルを選び、応答の版、識別情報と終了状態を照合する。
`cli/Audit.lean` は `audit-lean` の設定、配布物の識別と成功報告を検査する。

`cli/Generate.lean` は `cli/Host.lean` の公開宣言を読み、移行中の接続を生成する。
OS のファイル情報は開いた記述子から得る。検査済み LLVM は同じプロセスの `llvm-sys` アダプターに渡す。
`scripts/check_llvm_host.py` は公開コマンドで検査した LLVM とリンク時のファイルを比較し、生成物を実行する。
両 OS のソース配布検査と性能実験 4 本でこの検査を行う。

パッケージの解析と共通の入力表は v0.1.4、計測を伴う証明ワーカーの管理は v0.1.5、
JSON の読み取り、LLVM アダプターとリンクの組み立ては v0.1.6 まで Rust に残す。
OS 呼び出しと実行結果はネイティブテストの対象であり、Lean の数学的証明の対象外とする。

**実装。** 入力と出力が同一ファイルかどうかの検査、ファイル上限、ロック、一時領域、割り込み、子プロセスの終了処理、出力の原子的な置換を Lean に移す。
カーネルのビルド識別情報と応答を照合し、`audit-lean` は独立した診断として維持する。
後続の検証とリンクもこの入出力処理を使う。

**削除。** [ファイル保護][sources]、[子プロセス管理][process]、[監査コマンド][audit]の移行済み部分を削除する。
Rust に残るソース解析とビルド処理には必要な入力と操作だけを渡す。

**完了条件。** 空の `PATH` での通常の `check`、非 UTF-8 のパス、シンボリックリンク、ハードリンク、同時ビルド、中断を試す。
異なる版のカーネルと破損した応答を拒否し、失敗時には入力と既存の出力を保つ。
両 OS で、Lean の宣言から生成した接続を使って OS のファイル識別情報を取得し、`llvm-sys` 経由で小さな検査済みモジュールをオブジェクトに変換できるか確かめる。

### v0.1.3　単一ファイルと `--lib`

**実装状況。** [単一ファイルの解析](../internals/driver.md#parsing)と
[要求の生成](../internals/driver.md#writing-the-request)を Lean に移した。v0.1.4 以降の実装は `cli/Frontend.lean` と `cli/Frontend/` にある。
`check` と `build` は共通の入口を使う。ファイル名のバイト列と原文を渡し、位置付きの診断か、
独立したカーネルに送る要求を受け取る。

`lake build cli.Tests` でファイル境界、スコープ、位置と要求サイズの上限を検査する。
`tests/flat_frontend.rs` は [移行前の実装](https://github.com/MGYamada/Vastitas/tree/2371a5c2baae56fd467da80628d851cd2ba2c3de)
で採取した要求と関数リビジョンを `tests/fixtures/flat-v012/` に固定し、公開 CLI の出力と比較する。
独立したカーネルに要求を再投入し、ライブラリの原文、開始位置、式の改変を個別に検出することも確かめる。
ファイル数の上限である 8,192 個にまたがる呼び出しと、最後のファイルでのエラー位置も確認する。
2 万関数の 4 種類のグラフでは、単体で生成した要求と公開 CLI の要求を 16 KiB ずつ比較してから、カーネルで検査する。
`python3 scripts/check_conformance_corpus.py --run` は単一ファイルと `--lib` の 55 例について、
27 例の実行結果と両出力、4 例の幾何型のビルド拒否、24 例の入力エラーを照合する。
構文解析の忠実性は回帰テストの対象であり、証明の対象外とする。

**実装。** 例えば `vastitas check main.vast --lib lib.vast` では各ファイルを別々に解析し、宣言をまとめて名前を解決する。
Lean が原文、ファイル順、位置情報を保持して一つの wire 10 要求を作る。Rust と Lean の間ではトークン列や構文木を往復させない。

**削除。** [単一ファイル用の解析][flat]、`flat_declarations`、`lower_flat`、`Resolver::module`、
[`flat_request`][flat-request] と専用の呼び出し元を削除する。
パッケージ入力も使う字句解析、関数、型、式の処理は、その入力に限って Rust に残す。

**完了条件。** 公開 CLI から要求を捕捉し、独立したカーネルに再投入する。
複数の `--lib`、ファイルをまたぐ参照、重複、再帰、位置付きの診断、関数リビジョンを比較する。
フロントエンド単体でも [9 万個の束縛][resolver-test] と [2 万関数の呼び出しグラフ][graph-test] の回帰を引き継ぐ。

### v0.1.4　マニフェストと全パッケージ

**実装状況。** `--manifest-path` の[読み込み](../internals/driver.md#loading-packages)、
[解析](../internals/driver.md#parsing)、[要求の生成](../internals/driver.md#writing-the-request)を `cli/Frontend/` に移し、
単一ファイルと共通の入力表、字句解析、構文解析を使う。Rust のソース解析、中間表現と `toml`、`semver` への依存は削除した。
Rust には、入力表からの診断位置の検索、JSON の読み取り、証明の構築とリンクが残る。

証明の直前には、同じ読み込みと解析をディスクからやり直し、カーネルに送った要求とのバイト単位の一致を求める。
依存先のすり替え、モジュールの追加、原文やマニフェストの変更を同じ一つの比較で検出する。

`tests/package_frontend.rs` は[移行前の実装](https://github.com/MGYamada/Vastitas/tree/38f89d9a)で採取した
3 パッケージの要求と関数リビジョン、および 497 個の小さなプログラムの結果を `tests/fixtures/packages-v013/` に固定する。
移行時には、テストが読み込んだ 2,668 個のパッケージと、乱数で生成したパッケージについて、
公開コマンドの要求と診断が旧版と一致することを確認した。
変異させたマニフェスト 15,000 件も旧版の `toml`、`semver` と比較した。

実装を 4 つの領域に分けたレビューで、診断の変化、入力の 2 乗の時間がかかる形、余分なメモリ使用が見つかり、修正した。
修正後に、乱数で作ったマニフェスト約 24,000 件とプログラム約 20,000 件をもう一度比較した。
`tests/package_scaling.rs` は、入力を増やしたときの時間を検査する。

旧版との違いは次のとおり。初めの項目だけが、受け入れるプログラムを変える。

- 桁数が数十万の小数でも、値を正しく読む。旧版は `1` に 70 万個の `0` と `e-700000` を続けた値を拒否した。
- 日時の値を、内部表現ではなく `datetime` と表示する。
- 浮動小数の値を、マニフェストの綴りのまま表示する。
- 表が必要な場所の配列は、項目の順に読まず、型の誤りとして拒否する。
- 文字列が必要な場所の表は、中の項目ではなく、表の全体を誤りの位置とする。
- 64 ビットの範囲を超える浮動小数は、構文の誤りではなく、値の型の誤りとして拒否する。
- 二重に定義した表の名前は、簡単な引用符で示す。
- 結合文字や未割り当ての文字は、`\u{301}` の形ではなく、そのまま表示する。制御文字の扱いは変わらない。
- NUL を含むパスの誤りは、OS のエラーとして表示する。
- 標準ライブラリの生成を案内する補足は、`root` の綴りが `target/package/` で始まるときだけ付ける。
- `match`、タプル、配列、`|`、`||`、`?` の誤りは、`E_PARSE` や `E_LEX` ではなく、単一ファイルと同じ `E_UNSUPPORTED` で説明する。
  `match` とタプルは、式の先頭を誤りの位置とする。

カーネルを除いた処理時間を macOS arm64 で旧版と 7 回ずつ交互に測った中央値は次のとおり。
Lean の解析は入力の量に比例し、単一ファイルの経路と同じ速さになる。

| 入力 | 旧版 | v0.1.4 |
| --- | --- | --- |
| `nature` ライブラリ | 16 ms、12 MiB | 18 ms、12 MiB |
| 2,000 モジュール、1 万関数 | 220 ms、99 MiB | 495 ms、72 MiB |
| 1 モジュール、2 万関数 | 205 ms、206 MiB | 748 ms、135 MiB |

単一ファイルでは、入力と出力が同じファイルかどうかを読み込みの直後に調べる。誤りが複数ある場合は、先に出る診断が変わりうる。
構文解析の忠実性と TOML の読み取りは回帰テストの対象であり、証明の対象外とする。

[例の一覧](https://github.com/MGYamada/Vastitas/blob/main/examples/corpus.toml)のうち LLVM 未対応の例は、この実装の時点で 33 件あり、引き続き `check` の成功と `build` の拒否を検査する。
幾何型と原始演算を LLVM へ変換する処理は [#1018](https://github.com/MGYamada/Vastitas/issues/1018) で扱い、この実装には含まない。

**実装。** マニフェストと依存関係を読み、`mod.vast` とディレクトリに沿って外部モジュールをたどる。
次に通常の宣言、`indexed`、`resource`、数値式を同じパッケージグラフに結び付ける。
定義 ID、編集権限、可視性、由来を保ち、[証明時のマニフェスト再照合と診断用の名前取得][manifest-check]も Lean へ移す。
全構文を処理できる時点で `--manifest-path` を切り替える。ファイルや宣言ごとに Rust と Lean のパーサーを行き来しない。

**削除。** [パッケージの読み込み][packages]、名前空間、権限、共有パーサー、Rust 側のソース IR 型、
プリミティブ表の Rust 出力を削除する。最後の利用箇所とともに TOML の Rust 依存を外す。
文法検査とプリミティブ表の検査が Lean の定義を参照するよう更新する。

**完了条件。** 依存の循環とすり替え、権限のない編集、未使用・非選択・適用範囲外の本体の誤りを拒否する。
関数値の対象、ディスパッチ、特殊化、基底の同一性を確認する。モジュールとマニフェストへの上書きを防ぐ。
両入力形式で、改変した要求と旧 wire 版の拒否を再検査する。

### v0.1.5　ループの先行導入と、Fast と Official の検証

**ループ。** 2026 年 12 月 23 日の決定により、v0.2.0 に予定していた純粋関数の `for`、`while`、`loop` を v0.1.5 に前倒しした
（[#411](https://github.com/MGYamada/Vastitas/issues/411)）。v0.1.6 から v0.1.9 の内容は変えない。
受理したループが終わることと Core での型の保存は Lean で証明した。
Core、MidIR、LLVM が任意の反復回数で一致することは実行テストで確かめ、証明は [#1199](https://github.com/MGYamada/Vastitas/issues/1199) で進める。
ループを含むプログラムを Fast と Official は `E_VERIFY` で拒否する。証明書への対応は [#1200](https://github.com/MGYamada/Vastitas/issues/1200) で進める。
規則は [文の章](../language/statements.md#loops-that-end)に示す。

**検証の実装状況。** 検証の全手順を `cli/Verification.lean` と `cli/Verification/` が行い、受領書を書く。
Rust の `src/verification/` は削除した。Rust に残るのは、カーネルの応答と要求を Lean に渡す 1 回の呼び出しだけである。
生成する証明モジュールは、記録した 23 件のプログラムで Python の参照実装とバイト単位で一致する。
ワーカーの終了、中断、時間超過、メモリ超過のどの場合も、同じプロセスグループに子プロセスを残さない。
モデルを取り出す `Capture.lean` は証明用ライブラリのモジュールにした。通常のビルドで型検査と公理の監査を受ける。
証明は、証明用ライブラリと同じチェックアウトのカーネルライブラリを読み込む。そのソースがコンパイラのカーネルと同じ版かを証明の前に確かめる。
そのため、配布したアーカイブでも `VASTITAS_ORACLE_ROOT` を設定すれば両モードを使える
（[#1179](https://github.com/MGYamada/Vastitas/issues/1179)）。
仕組みとテストは[ドライバーの章](../internals/driver.md#proof-workers-and-the-export-audit)に示す。

**実装。** 実ファイルと要求の対応、証明入力の構築、依存関係の検査、エクスポートの監査、再検査の実行管理を Lean へ移す。
Fast は `nanoda_bin`、Official は `leanchecker --from-export` を使う。
検証付きビルドでは同じ要求とターゲットを使い、証明対象とリンク対象の LLVM IR を照合する。

**削除。** [Rust の検証モジュール群][verification]と専用ワーカー、移行用のデータ変換を削除する。
v0.1.4 で移した入力再照合を利用し、ファイルの再確認は維持する。

**完了条件。** 同一入力を両モードで検査し、原文、依存関係、証明、関数リビジョン、LLVM IR の改変をそれぞれ拒否する。
中断、メモリ上限、時間超過で子プロセスが残らず、未検証の出力を設置しない。
ストリーム処理や分割実行の境界でも、最後の要素まで同じ検査を行う。

**ランタイム移行の事前検証。** この版までに、既存の領域へのコピーと行列積を両方式で試す。
OpenBLAS との呼び出し規約、作業領域の再利用、実行時間、割り当てを比較する。
LLVM を唯一の生成先とし、後続の版で採用する方式を処理ごとに記録する。

### v0.1.6　ビルドと LLVM 接続

**実装。** LLVM ターゲットの選択、検査済みバイト列の引き渡し、リンク、ビルド記録を Lean に移す。
v0.1.2 で試した方式で、`llvm-sys` の呼び出しに必要な引数・戻り値の変換だけをビルド時に生成する。
Rust に判断処理を持たせない。

**削除。** [LLVM アダプター][backend]、リンク制御、`build.rs`、古い Cargo パッケージ、残る移行用接続を削除する。
アダプターを直接取り込む[実験コード][experiment]と残る Rust テストも移す。
以降、コンパイラのビルドで Cargo を呼ぶのは 固定した `llvm-sys` とその依存の構築だけとする。

**完了条件。** 自前の手書き Rust が追跡ファイルと生成用テンプレートに残らず、直接依存が `llvm-sys` だけであることを CI で確認する。
固定した `llvm-sys` 231.0.1 と LLVM 23.1.4 で、最終ファイルの全バイトを再照合し、同じ不変バッファを同一プロセスの LLVM に渡す。
1 バイトの改変、異なるターゲットやデータ配置、リンク失敗で既存の出力を保つ。

### v0.1.7　整数、ペア、ストレージ、対角演算

**実装。** 任意精度の `Nat` と `Int`、`Pair`、値の保持と解放を Lean へ移す。
領域の確保と解放、ビュー、コピー、明示的なパッキング、対角演算をLLVM ビルドから使えるようにする。
直接生成するランタイムは別のオブジェクトにし、[検証済みプログラムの呼び出し規約][storage-abi]を保ってリンクする。
ビルド記録にはランタイムの実装とリンク入力の識別情報も含める。

**削除。** [整数とペアの C 実装][boxed]、[ストレージと対角演算の C 本体][native]、
[LLVM 向けストレージ接続][storage-link]を置き換えて削除する。
次版の数値処理が使う宣言は Lean の定義から生成する。旧ストレージ本体を数値処理専用に残さない。

**完了条件。** 64 ビットを超える整数、`Nat` の飽和減算、明示的な整数変換、ペアの所有権を確認する。
ストレージでは、領域の由来、バイト単位の初期化、重なり、再借用と返却順、分岐合流を検査する。
空ビュー、同一領域へのコピー、割り当て失敗、入れ子の例外を試し、解放漏れ、二重解放、暗黙のコピーを検出する。
未移行の GEMM でも同じ領域を利用できることを確かめる。

### v0.1.8　数値演算と OpenBLAS

**実装。** スカラー演算、GEMM、係数の読み出し、対角計量との組み合わせを Lean へ移す。
テンソル縮約では、v0.1.7 のパッキング処理を使い、軸順、転送量、作業領域の寿命を検査済みの計画と照合する。
逐次実行の LP64 OpenBLAS 0.3.34 を使い、ヘッダー、静的ライブラリ、実行時の構成を照合する。
検査済みの基底、双対、共役、計量、レイアウトと実際のメモリ範囲を、出力や作業領域への書き込み前に確認する。

**削除。** [数値ランタイム][numerical]と [LLVM 向け GEMM 接続][gemm-link]の手書き C、演算本体を含むヘッダーや
`.inc`、旧実装を組み込む Lake 設定を削除する。旧 C ファイルを直接コンパイルする検査を移行先に接続する。
通常の `check` や数値計算を使わないビルドには OpenBLAS を要求しない。

**完了条件。** 実数・複素数の単精度と倍精度で、転置と随伴、上書きと累積、ゼロ次元、重複領域、作業領域の再利用を試す。
不適合なライブラリや不正な配置を拒否したとき、出力と作業領域は不変とする。
[NativeFast の規則](../spec/compiler-ir.md#nativefast-preserves-calls-and-reports-unavailable-flags)を維持し、
公開 LLVM モジュールに浮動小数演算や `fast-math` を追加しない。下記の C 比較を両 OS で実施する。

### v0.1.9　独立した再構築と配布の確認

**実装。** 過去のビルドキャッシュを使わず、ソース配布物だけから CLI、カーネル、ランタイムを再構築する。
固定した LLVM SDK と `llvm-sys` 用のツールを使って構築し、配布物の実行時には Rust のビルド環境を要求しない。
両 OS の配布物に含めたツール、ライブラリ、ライセンスとダイジェストを記録する。

**削除。** 移行期間だけの比較設定、旧実行ファイルを探す CI 設定、廃止したビルド手順への参照を除く。
旧実装を呼び出せる分岐が見つかったら、その機能の移行を未完了として扱う。
差分比較から得た回帰例、依存関係の検査、独立した性能比較は残す。

**完了条件。** 次の項目をすべて確認し、版、ソースのリビジョン、CI 実行、配布物の識別情報と結果を対応付ける。

- [ ] 手書きの Rust と自前の C ランタイムがなく、生成された接続に手書きの処理を埋め込んでいない。
  Rust の直接依存は `llvm-sys` だけで、その推移的依存と固定版を記録している。
- [ ] アーカイブを空白を含む別のパスに移し、ネットワークと外部の Rust・Lean 環境なしで
  [配布物の検査][distribution]を通す。ホストの C ツールチェーンは利用できる。
- [ ] 両入力形式で `check`、`build`、生成物の実行を確認する。対応する入力で
  `--llvm-preview`、Fast、Official を検査し、非対応の組み合わせも診断する。`audit-lean` は Lean のエクスポートを使って別に試す。
- [ ] 両 OS で正当な入力、拒否例、改変 IR、上限、資源消費、性能を検査する。
  未測定、判定不能、予算超過の項目を明記し、該当する完了判定を保留する。

## 各版で旧経路を削除する手順

1. **比較対象を固定する。** 移行前の版で、入力、診断コードと位置、標準出力と標準エラー、終了値、wire 要求、
   検証済み LLVM IR、生成物の実行結果を保存する。テストごとに移行先と CI の実行箇所を記録する。
2. **公開コマンドで比較する。** 同じ入力を移行後の `vastitas` に渡す。
   有効な入力、拒否する入力、限界値、改変した要求を含める。差があれば原因を突き止め、回帰例を追加する。
   比較用に現行版の中で旧経路を選べる仕組みは設けない。
3. **同じ変更で旧経路を削除する。** 呼び出し元、テスト、コード生成、ビルド設定、依存、CI、仕様の根拠と文書を更新する。
   共有コードを残す場合は実際の呼び出し元と削除予定版を示す。テスト件数だけで移行完了と判定しない。
4. **削除後に再検査する。** クリーンビルドで比較を繰り返し、成功時にも失敗時にも旧実装が不要なことを確認する。
   回帰や予算超過があればその版で修正し、旧経路に切り戻す実行時フラグは追加しない。

## 検証の基準

### 正しさと証明の範囲

[wire 10](../protocol.md#requests-decoders-and-checkers) の独立した検査を維持する。
`vastitas-kernel` は `ResourceSource.Wire` を通して要求を検査し、版 2〜9 と改変 IR を拒否する。
生成には検査済みの IR だけを使う。カーネルはフロントエンド、証明専用の `lean/`、mathlib に依存させない。
オラクルもローカルのカーネルだけに依存し、任意の数値ランタイムを取り込まない。

各版で [検証手順](../development/validation.md)と[証明の境界](../verification.md)を照合する。
動作の実装は Implemented、回帰の通過は Tested、定理と仮定を監査した命題は Proved として個別に記録する。
Lean 化だけで構文解析の忠実性、ネイティブのメモリ操作、浮動小数演算や外部ライブラリの正しさを証明済みにしない。

| 変更箇所 | 維持する検査 |
| --- | --- |
| 公開 CLI・文法・仕様 | 文書と Python テスト、`check_book.py`、`check_spec.py`、`check_boundaries.py`、`check_midir_coverage.py`。Rust が残る間は対象の fmt、Clippy、全テストも実行する。 |
| カーネル・証明 | カーネルを先にビルドし、`check_kernel_regressions.sh`、`check_indexed_native.sh`、オラクルのビルドと公理監査を順に実行する。 |
| ストレージ | `check_storage_native.sh`、`check_resource_cleanup.py`、LLVM ビルドの公開例を実行する。 |
| 数値演算 | `check_gemm_native.py` と `check_gemm_checked.py` に同じ `--prefix` を渡す。Linux では対応する CPU 設定で `--valgrind` も使う。スカラー演算と内積の回帰を維持する。 |

### 規模と性能

入力規模を段階的に増やし、[入力と要求の上限](limits.md#inputs)の直前、上限、超過を固定予算で試す。
1 ファイル 16 MiB、入力合計 64 MiB、8,192 ファイル、4,096 モジュール、要求 1 GiB を個別に検査する。
ディスパッチキーと特殊化もそれぞれ 4,096 の境界を試す。
入力と出力のサイズに対する最悪時間、ピークメモリ、一時ディスクの上界を見積もり、実測値と証明済みの上界を区別する。

コンパイラの所要時間と生成プログラムの実行時間は別々に測る。
[Fast like C の比較条件](../storage-ownership.md#performance-evidence-and-acceptance)に従い、
同じアルゴリズム、配置、数値方針、バックエンド、スレッド数で独立した C 実装と交互に測る。
準備済みの処理と、確保・検査・パッキングを含む処理全体を分ける。
割り当て、コピー、パッキング、ピーク使用量、終了時の残存量を記録し、出力先と作業領域の再利用を確認する。

比較基準には [v0.1.0 の性能予算][budgets]を提案する。
C 側が 1 ms 以上の対象は、各 OS で 12 組以上の交互測定を行い、LLVM/C 時間比の中央値の 95% 信頼区間の上端が 1.10 以下なら合格とする。
境界をまたぐ結果は再測定し、1 ms 未満の対象は絶対予算が決まるまで記録にとどめる。
検証用の基準パッケージでは `check`、Fast、Official を各 120 秒の予算で評価する。
個々のワーカーの時間制限とは区別する。

## 実装時に確かめる点

移行範囲について未決事項はない。接続方式の実現性と性能は未検証のため、次の結果で実装方式を判断する。

- **v0.1.2 で接続方式を検証する。** 両 OS でパスのバイト列、割り込み時の後始末、同一プロセスでの LLVM 呼び出しを確認する。
  成立しなければ接続の生成方法を見直す。手書き Rust を例外として追加しない。
- **v0.1.5 でランタイムの方式を選ぶ。** 候補ごとにメモリ操作と呼び出し規約を検査する。
  意図しない確保やコピーが発生した処理は表現を見直し、v0.1.7 と v0.1.8 で本番経路を再測定する。

[driver]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/driver.rs#L220
[spec-check]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/scripts/check_spec.py#L385
[sources]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/sources.rs
[process]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/process.rs
[audit]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/internal_lean_audit.rs
[flat]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/frontend.rs#L823
[flat-request]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/packages.rs#L850
[resolver-test]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/tests/resolver_scaling.rs
[graph-test]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/tests/compiler.rs#L337
[manifest-check]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/verification/generate.rs#L1248
[packages]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/packages.rs#L717
[verification]: https://github.com/MGYamada/Vastitas/tree/cd1cde8ad45869a96327856a30079841f912b2f9/src/verification
[backend]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/src/driver/llvm_backend.rs
[experiment]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/experiments/compiler_validation/llvm/src/main.rs
[storage-abi]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/lean-kernel/VastitasKernel/LLVM/StorageModule.lean#L24
[boxed]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/llvm/runtime/exact.c
[native]: https://github.com/MGYamada/Vastitas/tree/cd1cde8ad45869a96327856a30079841f912b2f9/lean-kernel/native
[storage-link]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/llvm/runtime/storage.c
[numerical]: https://github.com/MGYamada/Vastitas/tree/cd1cde8ad45869a96327856a30079841f912b2f9/lean-kernel/numerical
[gemm-link]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/llvm/runtime/gemm.c
[distribution]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/scripts/check_native_distribution.py
[budgets]: https://github.com/MGYamada/Vastitas/blob/cd1cde8ad45869a96327856a30079841f912b2f9/config/performance-budgets.toml
