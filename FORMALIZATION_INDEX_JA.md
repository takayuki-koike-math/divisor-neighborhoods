# 因子の近傍と上田理論の Lean 形式化

Takayuki Koike and Masakazu Takakura, *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*, preprint.

このリポジトリは上記論文の Lean 4 による補助資料です。数学的な主張と証明は論文を参照してください。

[English](README.md) · [節ごとの証明案内](Bridges/README.md) · [検査手順](README.md#reproducing-the-checks)

## 原稿の定理と Lean の対応

以下はこのブランチの内容です。Lean の定理名には共通の名前空間 `DivisorNeighborhoods` を補ってください。

### 定理1.1　局所擬凸な近傍と交点数

[定理1.1 の証明](Bridges/TraceGTProofV7.lean) は、原稿の幾何学的仮定から $q_\omega(D)\leq 0$ と等号成立条件を示します。等号の場合には、平坦計量に関する標準切断の対数のカレント等式と、滑らかな Levi 平坦境界をもつ近傍基も得ます。

- [次数の同定](Bridges/TraceDegreeIdentificationV7.lean) と [計量独立性](Bridges/TraceDegreeAmbientV7.lean) により、序論の定義と式 (2.9) がつながります。[曲面の場合](Bridges/TraceGTSurfaceV7.lean) は整数の自己交点数についても結論を得ます。
- [式 (2.8)](Bridges/README.md#integration-over-singular-components-in-28) では ANNS III.2.99 の直接版 Poincaré–Lelong 公式を使い、特異点解消を仮定せずに特異な既約成分を扱います。
- [補題2.3 の境界正則性](Bridges/README.md#boundary-regularity-in-lemma-23) は、原稿で引用した Gilbarg–Trudinger 8.13 のうち、この証明で必要な場合を示しています。

### 定理1.2　クラス $(\gamma)$ の例

[`Gamma.theorem_1_2_with_tube`](Bridges/Normalized/SuspensionTube.lean) は、与えられた懸垂の族について、各曲面上で滑らかな管状座標を構成します。[補題3.1 の証明](Bridges/Normalized/README.md) には、ANNS の正規化されたポテンシャルから論文の局所表示を得る計算と、懸垂上で上田型の二つの定義を同定する議論も含まれます。

定理1.2 の証明には、位相的な貼り合わせ、パラメータについて一様な管状近傍の族、指定したループのホロノミー、1の冪根での有限型判定とポテンシャル、線形化できないことの判定、曲線上で関数値が有限であることが入力として残ります。

保留中の [PR #27](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/27) から [#31](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/31) までを重ねた [存在定理](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/140051db70332b90cdef101ce01ac6f9d575a23f/Bridges/Normalized/CycleExample.lean) は、一つの曲面と楕円曲線に対して三項を同時に示します。法束の次数ゼロは整数係数の第一 Chern 類の消滅で表します。(3) では片方のホロノミーが自明な懸垂で、原点に集積する周期軌道をもつパラメータを選びます。小池・小川の定理1.5 の一般形の証明はこの結論に必要ありません。

### 定理1.3 (1) と系4.3　延長の障害と Levi 平坦なレベル集合

原稿どおりユニタリ平坦延長と初期生成切断を固定する場合、[定理1.3 (1)](Bridges/ProofV7Statement.lean) と [系4.3](Bridges/OpenCriterion.lean) に追加の入力はありません。定理では有限の次数で延長が不可能になることを示します。系では、同じ比較層と生成切断について無限型と仮定し、台の近くでの階数評価と十分高い正則レベルの Levi 平坦性を示します。

台上の平坦構造だけから出発する [構成](Bridges/FlatExtensionV7.lean) では、近傍から台への連続レトラクションを与えます。[PR #23](https://github.com/takayuki-koike-math/divisor-neighborhoods/pull/23) では ANNS II.3.117 に基づき、コンパクト性から直接延長を構成します。レトラクションの存在自体を証明する必要はなくなります。

### 定理1.3 (2)　上田型と増大度の下限

[最終定理](Bridges/FiniteGrowth.lean) では、滑らかな被約曲線について、上田型が許される増大指数の下限に一致することを示します。曲線上の制限束にユニタリ平坦構造を与えた形、延長と生成切断を固定した形、法束から出発する形があります。

[横断方程式の比較](Bridges/FiniteOrder.lean) と [逆向きの比較](Bridges/FiniteCurve.lean) により、論文で使う上田型と ANNS の有限型の次数が一致します。正の有限型 $\ell$ の場合に必要な次の二つは、ANNS V.4.6 から導きます。

1. [存在](Bridges/FiniteUpper.lean)　各 $a>\ell$ に対して、曲線全体の穴あき近傍で滑らかかつ強多重劣調和で、局所的に $|w|^{-a}$ と同程度に増大する関数が存在します。
2. [定数性](Bridges/FiniteLower.lean)　$0<c<\ell$ で $o(|w|^{-c})$ の滑らかな多重劣調和関数について、上田の定数性定理を適用します。候補の増大指数 $b<\ell$ に対して $b<c<\ell$ を選ぶと、曲線に沿った発散に矛盾します。

無限型の場合は定理1.3 (1) を使い、下限を取る集合が空であることを示します。

## 検査結果の読み方

[基本部分](CORE.md) は mathlib のみで検査できます。上記の多様体上の定理には [外部ライブラリを含む検査手順](Bridges/README.md#reproduce-the-optional-build) を使います。[ANNS v0.72.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.72.0) に同梱された上田理論と Oka のライブラリを使います。[補題3.1 の検査](Bridges/Normalized/Audit.lean) も同じ手順で実行できます。PR #23 の平坦延長と #31 の存在定理は検査対象外です。

[多様体上の検査ファイル](Bridges/Audit.lean) で、`#check` は定理の型を、`#print axioms` は証明が依存する公理を表示します。引数として置いた仮定は定理の型に現れます。原稿と Lean の定式化が一致するかどうかは数学的な確認を要します。
