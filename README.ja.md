# weighing-matrix-196

**196次（$m=49$）の全197重みを決定し、180次（$m=45$）の新規19重みについても秤量行列を構成しました。** Lean 4.36.0 と Mathlib v4.36.0 で、以下の216件すべての存在を証明しています。一般次数の Geramita–Seberry 予想は未解決です。

| 次数 | 証明した重み | 証明書 | 自己相関の検査数 |
|---|---|---:|---:|
| 196 | 0 から 196 までの整数すべて | 197 | 9,653 |
| 180 | 91, 94, 98, 106, 107, 110, 113, 115, 121, 126, 130, 131, 137, 146, 149, 154, 157, 162, 170 | 19 | 855 |
| 合計 | | 216 | 10,508 |

## 証明の入口

[Definitions.lean](Weighing/Definitions.lean) に共通の定義を、[Challenge.lean](Challenge.lean) に比較用の3定理の型を収めました。[Solution.lean](Solution.lean) は Challenge に依存せず3定理を証明します。名前空間はすべて `WeighingMatrix` です。

| 定理 | 内容 |
|---|---|
| `weighing_matrix_196` | 任意の自然数 $k\le 196$ について $W(196,k)$ が存在 |
| `weighing_matrix_180` | 任意の $k\in\mathtt{weights180}$ について $W(180,k)$ が存在 |
| `solution` | `Target196 ∧ Target180` |
| `W196_000` から `W196_196`、および `W180_091` など | 各重みに対する個別の存在定理 |

比較元は [google-deepmind/formal-conjectures の固定ファイル](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WeighingMatrix.lean) です。コミットは `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`、ファイルの Git blob は `73e18cc3d68d8c0c92bc69c23cdc7f29ee0ca92e` です。上流の `IsWeighingMatrix` の定義をそのまま使い、整数行列の成分条件と $W W^{\mathsf T} = k I$ の両方を満たします。

上流の `weighing_matrix_conjecture` では $1\le m$ と $w\le 4m$ を仮定します。ここでは $m$ を 49 または 45 に固定しています。前者では $w\le196$、後者では指定リストへの所属が重みの条件です。上流の一般命題を仮定する箇所はありません。独立プロジェクトのため、同名の定義を含む上流ファイルとの同時インポートは避けてください。

## 構成と検算

1. [GS.lean](Weighing/GS.lean) の `goethalsSeidel` は任意の有限可換群を扱います。$F_f(x,z)=f(z-x)$ とし、$R$ を列番号の反転 $R(z)=-z$ とします。実装では `p` が $F_f$、`q` が $F_fR$、`r` が $F_f^{\mathsf T}R$ です。ブロック間の内積は、添字の全単射で交差項を相殺し、対角ブロックを自己相関和に帰着させます。行・列に同じ全単射を使って `Fin n` に移します。
2. [Pop.lean](Weighing/Pop.lean) の `pop_spec` は、6段階のマスク加算が下位64ビットの総和に等しいことを証明します。[Dot.lean](Weighing/Dot.lean) では正負2枚のビットマスクの差を復号値とし、4つの共通部分のビット数から符号付き内積を求めます。両方のビットが立った場合も差は0です。対象の $m$ ビットより上は切り落とします。
3. [Shift.lean](Weighing/Shift.lean) は、各座標の巡回移動を組み合わせた置換が任意の入力マスクに対して $x+t$ のビットを読むことを証明します。各文字列の左端をビット0とし、$\mathbb F_7^2$ では $7i+j$、$\mathbb F_3^2\times\mathbb Z/5\mathbb Z$ では $15i+5j+h$ を使います。加法群の各座標には剰余加算を持つ `Fin` を使います。
4. [Checker.lean](Weighing/Checker.lean) の `check_sound` は、全シフトでの検査から、4関数の自己相関和が零シフトで $k$、他で0になることを導きます。`of_checked` がこれを一般定理に渡します。証明書ごとの計算量は49または45シフト分です。具体的な行列積を展開しません。
5. [Order180.lean](Weighing/Order180.lean) と196次の8ファイルは、各行をリテラルのマスクとして持ち、各検査を `decide +kernel` で証明します。196次では8区間の連結が `List.range 197` と厳密に等しいことも Lean で検証します。

## 再現方法

Lean のツールチェーン管理には elan を使用できます。Python は3.10以降の標準ライブラリだけを使います。展開したプロジェクトのルートで実行します。

```sh
sha256sum --check SHA256SUMS
lake exe cache get
lake --wfail build
python3 scripts/audit.py
lake comparator
```

メモリ使用量を抑えたい場合は、実行前に `export LEAN_NUM_THREADS=2` を設定できます。ビルド対象は `Solution` とその全依存モジュールです。Lean の証明は同梱済みで、ビルドに Python は不要です。

- [weighing_cert.txt](weighing_cert.txt) は添付の216行をバイト単位で保存したものです。元のファイル名のハイフンを、指定されたアンダースコアに変更しました。
- `python3 scripts/certificates.py` は、直積群の座標を列挙して整数の自己相関を独立に再計算し、Lean の9ファイルを再生成した場合とバイト単位で比較します。`--write` を付けると該当ソースを再生成します。
- [scripts/audit.py](scripts/audit.py) は、証明書、上流定義のハッシュ、禁止語、バージョン、ビルド診断、両結論の型、241宣言の `#print axioms`、Challenge を含む全17モジュールの `leanchecker` を検査します。1件でも異常があれば失敗します。各モジュールの公開・サーバー・非公開オブジェクトの存在も確認します。
- [audit_log.txt](audit_log.txt) は初回ビルド後に実行した全監査の記録です。[clean_build_log.txt](clean_build_log.txt) には、空のビルド先で再実行したビルドと公理監査を別途記録しました。2回のビルドで生成した全48点のオブジェクトはバイト単位で一致しています。各モジュールを個別に、そのインポート直後の環境に対して再検証しています。依存パッケージの全宣言を一から再検証するモードは使用していません。
- [source_check.txt](source_check.txt) はローカル依存ソースと固定リビジョンの公開アーカイブの照合記録です。検証環境では Lake のローカルパッケージ指定で照合済みの依存先と既存の Mathlib キャッシュを利用しました。ZIP にはローカルパスやビルド成果物を含めず、通常の Git 依存を固定したマニフェストを同梱しています。
- [.github/workflows/ci.yml](.github/workflows/ci.yml) は追跡ファイルへの秘密情報・一時ファイルの混入検査、[SHA256SUMS](SHA256SUMS) の照合、上記監査を行い、標準 Linux サンドボックスで [comparator.json](comparator.json) の3定理を比較します。比較には Bubblewrap（`bwrap`）が必要です。

公理監査で許容する依存は `propext`、`Classical.choice`、`Quot.sound` のみです。主定理と216件の個別定理はこの3つに依存し、追加公理はありません。補題にはその一部だけに依存するものがあります。

検査が誤った入力を棄却することも確認しました。作業用コピーで $W(180,91)$ と $W(196,0)$ のそれぞれについて、最初の正マスクの最下位ビットだけを反転すると、いずれも Lean の検査が失敗しました。同梱の証明書は元データと一致します。

## 「新規」の比較基準

Michaël Perreault, [All Weighing Matrices of Order at Most 160 via Cyclotomic-Coset Pair Matching, Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/)（[公開データとコード](https://github.com/mik-tf/weighing-matrices-160)、[DOI](https://doi.org/10.5281/zenodo.25106032)）を比較基準にしています。同表のルールと公開記録を照合すると、196次では未解決欄の17重みすべてを、180次では同欄の76重みのうち指定の19重みを今回の証明書がカバーします。180次の残り57件は、この表と本証明書を比較した際の差分です。

この比較は公開表に対する進展を示します。全世界での発見の先後や、最新文献における未解決件数は判定していません。Lean で証明した存在命題は、公開表やその既知結果に依存しません。

## ライセンス

[Apache License 2.0](LICENSE)。上流の定義の著作権表示と変更箇所は [Definitions.lean](Weighing/Definitions.lean) に記載しています。証明書は依頼時に提供されたデータです。Lean 実装・検証コードの作成には AI を使用しました。
