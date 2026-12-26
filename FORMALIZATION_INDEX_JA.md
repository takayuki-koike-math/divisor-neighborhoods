# Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory

このリポジトリは、Takayuki Koike と Masakazu Takakura のプレプリント *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*（[arXiv:2612.26812](https://arxiv.org/abs/2612.26812)）の Lean 4 による補足資料です。数学的な主張と証明については、まず論文をご参照ください。

Lean による形式化は、論文の主要な証明方針に沿っています。小池は ChatGPT および Codex と、論文の証明の進め方や、そこで使う既知の結果について議論しました。OpenAI Codex が完成した原稿と小池の指示に基づいて Lean コードを生成し、ChatGPT が解説資料の作成を補助しました。

この補足資料を作成した時点で、小池はまだ Lean のコードを自力で読むことができませんでした。そのため、Lean で定式化された命題とその証明の確認にあたっては、ChatGPT と Codex による検査結果の報告に依拠しました。

## 論文の定理と Lean の対応

**定理1.1** では、連結な $n$ 次元 Kähler 多様体 $(X,\omega)$（$n\geq 2$）上の零でない有効因子 $D$ を考え、その被約台 $Y$ はコンパクトかつ連結とします。$Y$ を含む相対コンパクトな局所擬凸領域 $\Omega$ が $X\setminus\overline{\Omega}\neq\emptyset$ を満たすとき、$q_\omega(D)\leq 0$ です。等号成立は $[D]|_\Omega$ がユニタリ平坦であることと同値です。この場合、$Y$ は滑らかな Levi 平坦境界をもつ近傍基をもちます。

定理1.1〜1.3 と系4.3 の Lean での定式化では、論文にある幾何学的なデータを与えます。**証明に使う既知の定理を、追加の仮定として与える必要はありません。** 例えば、定理1.1 の証明では補題2.3 に必要な境界正則性を示し、定理1.3 (2) の証明では ANNS で形式化された上田の増大度定理を使います。

[全6補題](#補題) · [節ごとの証明と仮定](Bridges/README.md) · [検査結果の読み方](#検査結果の読み方) · [検査手順](README.md#reproducing-the-checks) · [English](README.md)

| 論文 | 結論・構成 | Lean の宣言 |
| --- | --- | --- |
| 定理1.1 | $q_\omega(D)$ の非正性、等号成立とユニタリ平坦性の同値、Levi 平坦な境界をもつ近傍基。 | [`DegreeAndNeighborhoods`](Bridges/TraceGTProofV7.lean#L34) · [証明](Bridges/TraceGTProofV7.lean#L106) |
| 定理1.2 | 法束の次数が零で、クラス $(\gamma)$ に属する楕円曲線を構成し、強擬凹な近傍の存在と (3) の有界性を同じ曲線で示す。 | [`theorem_1_2_anns`](Bridges/Normalized/Theorem12.lean#L28) |
| 定理1.3 (1) | 増大度と Levi 階数の仮定の下で、初期生成切断の延長がある有限の次数で不可能になる。 | [`theorem_1_3_1_of_compact`](Bridges/Compact/FlatCompact.lean#L74) |
| 定理1.3 (2) | 複素曲面上の滑らかな被約曲線の上田型は、許される増大指数の下限に等しい。 | [`theorem_1_3_2`](Bridges/FiniteGrowth.lean#L105) |
| 系4.3 | 無限型の場合、増大条件を満たす関数の Levi 階数は台の近くで高々 1 であり、十分大きな正則値のレベル集合はコンパクトかつ Levi 平坦となる。 | [`corollary_4_3_of_compact`](Bridges/Compact/FlatCompact.lean#L101) |

**定理1.2 (3) の証明について**　論文では小池・小川の定理1.5 を引用します。[Lean での存在証明](Bridges/Normalized/README.md#all-three-assertions-of-theorem-12)では、Baire の定理を使う段階で、論文と同じ開稠密集合の共通部分から小周期をもつパラメータを選び、その例について直接有界性を示します。Pérez-Marco の結果を仮定する[別の証明](Bridges/Normalized/KOExample.lean)も収録しています。

## 補題

| 論文 | 結論・構成 | Lean の宣言 |
| --- | --- | --- |
| 補題2.1 | Dirichlet 問題の弱解の存在と一意性、および右辺が滑らかな場合の内部正則性。 | [`lemma_2_1_of_kahler_form`](Bridges/TraceDirichletLemmaV7.lean#L35) |
| 補題2.2 | $dd^cf$ の二乗可積分性と $\int_\Omega (dd^cf)^2\wedge B_\omega\geq 0$。 | [`lemma_2_2_of_kahler_form`](Bridges/Dirichlet/Lemmas.lean#L101) |
| 補題2.3 | $\Omega\cap V$ 上の重み付き $L^2$ 評価と誤差項を含む積分不等式。 | [`lemma_2_3_of_kahler_form`](Bridges/Dirichlet/Lemmas.lean#L42) |
| 補題3.1 | 各 $G_j$ は単位円の開稠密部分集合であり、1 の冪根をすべて含む。 | [`lemma_3_1_and_density`](Bridges/Normalized/GammaExample.lean#L27) |
| 補題4.1 | 無限型の仮定から、整数 $\mu\geq 1$ ごとに式 (4.5) の評価を満たす滑らかな Hermitian 計量を構成する。 | [`lemma_4_1_ANNS`](Bridges/LectureMass.lean#L71) · [計量の構成](Bridges/OpenCriterion.lean#L53) |
| 補題4.2 | $\mu>b+1$ での計量の評価から $\int_{U\setminus Y}(dd^c u)^2\wedge\omega^{n-2}=0$ を得る。 | [`lemma_4_2`](Bridges/Lemma42.lean#L78) |

## 証明の構成と論文からの帰結

### 定理1.1　局所擬凸な近傍と交点数

[定理1.1 の証明](Bridges/TraceGTProofV7.lean) は、論文の幾何学的仮定から $q_\omega(D)\leq 0$ と等号成立条件を示します。等号の場合には、平坦計量 $h$ に関するカレント等式 $dd^c\log\lVert s_D\rVert_h^2=T_D$ と、滑らかな Levi 平坦境界をもつ近傍基も得ます。

- [次数の同定](Bridges/TraceDegreeIdentificationV7.lean) と [計量独立性](Bridges/TraceDegreeAmbientV7.lean) により、序論の定義と式 (2.9) がつながります。[曲面の場合](Bridges/TraceGTSurfaceV7.lean) は整数の自己交点数についても結論を得ます。
- [式 (2.8)](Bridges/README.md#integration-over-singular-components-in-28) では ANNS III.2.99 の直接版 Poincaré–Lelong 公式を使い、特異点解消を仮定せずに特異な既約成分を扱います。
- [補題2.3 と補題2.2](Bridges/Dirichlet/Lemmas.lean) は、$f\in W^{1,2}_0(\Omega,\mathbb R)\cap C^\infty(\Omega,\mathbb R)$ と $\Delta_\omega f\in L^2$ から直接使えます。補題2.3 は $V$ 上の任意の非負の滑らかなコンパクト台関数を受け取り、$\Omega\cap V$ 上で重み付き $L^2$ 評価と誤差項を含む不等式を示します。補題2.2 は分割の和で誤差項を消し、$\Omega$ 上で $dd^cf\in L^2$ と $\int_\Omega (dd^cf)^2\wedge B_\omega\geq0$ を示します。[結論の定義](Bridges/Dirichlet/Results.lean) と [検査](Bridges/Dirichlet/Audit.lean) も参照できます。
- [補題2.3 の境界正則性](Bridges/README.md#boundary-regularity-in-lemma-23) は、論文で引用した Gilbarg–Trudinger 8.13 のうち、この証明で必要な場合を示しています。
- [定理1.1 直後の帰結](Bridges/AfterTheorem11.lean) には、特異コホモロジーでの実第一 Chern 類の消滅から $q_\omega(D)=0$ を導く証明、台上でユニタリ平坦な場合の帰結、Kähler 曲面で法束が位相的に自明な滑らかなコンパクト曲線についてのクラス $(\beta)$ の判定があります。

### 定理1.2　クラス $(\gamma)$ の例

[定理1.2 の存在証明](Bridges/Normalized/Theorem12.lean) は、連結な非コンパクト複素曲面と滑らかな楕円曲線の一組を構成し、三項を同時に証明します。[補題3.1 と例の構成](Bridges/Normalized/README.md) では、懸垂の族を貼り合わせ、単位円上で一様な管状近傍を取り、ANNS IV.7 と V.4.6 を使います。

1. [法束の次数](Bridges/Normalized/NormalDegree.lean) では、選んだ楕円曲線上で横断座標変換の微分を遷移関数として正則直線束を貼り、ANNS の次数が零であることを示します。[クラスの比較](Bridges/Normalized/GammaClass.lean) では、無限型であり、局所定義関数を局所定数のユニタリ遷移で貼れる近傍が存在しないことと、ANNS のクラス $(\gamma)$ の定義が同値であることを示します。
2. 曲線の任意の開近傍の中に、曲線を含む相対コンパクト領域を取ります。その境界は滑らかで連結であり、全点で強擬凹です。
3. 曲線 $C$ の任意の開近傍 $V$ 上の連続関数 $\Phi:V\to(-\infty,+\infty]$ が $V\setminus C$ で多重劣調和なら、曲線全体を含むある近傍で $\Phi$ は上に有界です。

[定理1.2 直後の近傍に関する二つの帰結](Bridges/Normalized/AfterTheorem12.lean) も同じ曲線について示します。§3 末尾のとおり、楕円曲線の局所座標 $a$ と横方向の二乗半径 $\rho$ から $i\partial\bar\partial(|a|^2+\rho)$ を作り、曲線の Kähler 近傍 $W$ を得ます。$W$ の中で曲線を含み、$W$ での閉包がコンパクトな開集合が局所擬凸なら、定理1.1 によって平坦な近傍が得られ、クラス $(\gamma)$ に矛盾します。開集合が連結でない場合は曲線を含む連結成分に適用します。

[定理1.2 (3) からの帰結](Bridges/Normalized/NoDivergentPSH.lean) として、同じ曲線 $C$ の任意の開近傍 $V$ について、$C$ に沿って $+\infty$ に発散する連続多重劣調和関数 $\Phi:V\setminus C\to\mathbb R$ が存在しないことを示します。原稿どおり、発散は $C$ に近づく任意の列について課します。$C$ 上で値を $+\infty$ とする延長は順序位相に関して連続となり、(3) の上界に矛盾します。したがって (2) の強擬凹な境界は、この発散条件を満たす連続多重劣調和関数のレベル集合にはなりません。

### 定理1.3 (1) と系4.3　延長の障害と Levi 平坦なレベル集合

定理1.1 と同じく、零でない有効因子 $D$ の被約台 $Y$ はコンパクトかつ連結とします。さらに、$Y$ が Kähler 近傍をもち、$[D]|_Y$ がユニタリ平坦であると仮定します。論文どおりユニタリ平坦延長と初期生成切断を固定する場合、[定理1.3 (1)](Bridges/ProofV7Statement.lean) と [系4.3](Bridges/OpenCriterion.lean) に追加の入力はありません。定理では、台に沿って $+\infty$ に発散する滑らかな多重劣調和関数 $\Phi$ が、ある $b>0$ について $\Phi=O(r_D^{-b})$ を満たし、Levi 階数が 2 以上のとき、ある正の次数で生成切断の延長が不可能になることを示します。系では同じ比較層と生成切断について無限型と仮定し、発散と増大度の条件の下で、台の近くでの Levi 階数 $\leq 1$ と、十分大きいすべての正則値に対応するレベル集合のコンパクト性と Levi 平坦性を示します。

[コンパクトな台からの構成](Bridges/Compact/FlatCompact.lean) では、近傍レトラクションを仮定せず、ANNS IV.6.4–5 の `ComparisonLine.closed_extension` を用います。近傍上の平坦束の局所枠を $Y$ に引き戻し、比較層に使う遷移係数との一致を被約な $Y$ 上の切断として示します。さらに ANNS III.2.130 により、制限したユニタリ平坦構造の類が最初に指定した類に一致します。制限同型から得た生成切断 $\tau_0$ を使い、`theorem_1_3_1_of_compact` と `corollary_4_3_of_compact` を導きます。

### 定理1.3 (2)　上田型と増大指数の下限

[最終定理](Bridges/FiniteGrowth.lean) では、滑らかな被約曲線について、上田型が許される増大指数の下限に一致することを示します。曲線上の制限束にユニタリ平坦構造を与えた形、延長と生成切断を固定した形、法束から出発する形があります。

[横断方程式の比較](Bridges/FiniteOrder.lean) と [逆向きの比較](Bridges/FiniteCurve.lean) により、論文で使う上田型と ANNS の有限型の次数が一致します。正の有限型 $\ell$ の場合に必要な次の二つは、ANNS V.4.6 から導きます。

1. [存在](Bridges/FiniteUpper.lean)　各 $a>\ell$ に対して、曲線全体の穴あき近傍で滑らかかつ強多重劣調和で、局所的に $|w|^{-a}$ と同程度に増大する関数が存在します。
2. [定数性](Bridges/FiniteLower.lean)　$0<c<\ell$ で $o(|w|^{-c})$ の滑らかな多重劣調和関数について、上田の定数性定理を適用します。候補の増大指数 $b<\ell$ に対して $b<c<\ell$ を選ぶと、曲線に沿った発散に矛盾します。

無限型の場合は定理1.3 (1) を使い、下限を取る集合が空であることを示します。

## 検査結果の読み方

[基本部分](CORE.md) は mathlib のみで検査できます。多様体上の定理には [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.89.0)（[固定コミット 113fc6c](https://github.com/takayuki-koike-math/anns-lean/commit/113fc6c5c06e11cce6272a2432dfe3c3284423e9)）に同梱の上田理論と Oka のライブラリも使います。[準備スクリプト](Bridges/prepare.py) は ANNS の [7,928 モジュール](Bridges/README.md#reproduce-the-optional-build) を[照合表](Bridges/sources.json)と照らし合わせ、明示された import に循環や ANNS 側から論文側への依存がないことを確認します。

たとえば本論文の[定理1.3 (2)](Bridges/FiniteGrowth.lean#L91-L155) は ANNS V.4.6 を使います。ANNS の資料にある[増大指数の用例](https://github.com/takayuki-koike-math/anns-lean/blob/v0.89.0/docs/papers/divisor/FiniteGrowthExample.lean)は、この定理1.3 (2) を適用するコードです。ANNS 本体も本論文の証明も、この用例を読み込みません。

[定理1.2 の八つの検査ファイル](Bridges/Normalized/README.md#verification) は補題3.1 から三項の同時証明とその直後の帰結までを扱います。[平坦延長の検査](Bridges/Compact/Audit.lean) では延長の構成、局所枠の同定、定理1.3 (1) と系4.3 を確認できます。

ANNS v0.89.0 への移行時には、検証済みの依存先を使って論文の証明592モジュールを再コンパイルし、検査用ファイル12本を実行しました。公理検査2,474件はすべて Lean の標準3公理の範囲内で、公開宣言の型は移行前と一致しました。上記の増大指数の用例も論文側の検証後に別途コンパイルしました。

[検査手順](README.md#reproducing-the-checks)に従って多様体上の証明をビルドすると、[補題2.3 の検査ファイル](Bridges/Dirichlet/Audit.lean)にある次のコマンドで、定理の仮定と結論、証明が依存する公理を確認できます。

```lean
import Bridges.Dirichlet.Lemmas

open DivisorNeighborhoods.Trace

#check lemma_2_3_of_kahler_form
#print Tensor.LocalResult
#print axioms lemma_2_3_of_kahler_form
```

- `#check` は仮定と結論を含む定理の型を表示します。
- `#print Tensor.LocalResult` は補題2.3 の結論の定義を表示します。積分領域や誤差項の符号もここで確認できます。
- `#print axioms` は証明が依存する公理を表示します。このリポジトリの検査で想定する公理は `propext`、`Classical.choice`、`Quot.sound` の範囲です。

[多様体上の定理の検査](Bridges/Audit.lean)でも、定理の引数として与えた仮定は型に現れます。公理の一覧だけでは、その仮定が論文と一致するかどうかは分かりません。論文の主張と Lean の定式化との対応には、数学的な判断が必要です。

## 研究助成

論文では、小池に対する JSPS 科研費（JP23K03119）と高倉に対する JST SPRING（JPMJSP2156）の支援に謝意を表しています。

Lean による形式化については、さらに文部科学省の SPReAD（JPMXP1726263378）の支援に謝意を表します。[英語版の助成情報](README.md#funding)もご参照ください。

## ライセンス

このリポジトリ独自の Lean および Python のソースファイルには [Apache License 2.0](LICENSE) が適用されます。外部ライブラリには、それぞれのライセンスが適用されます。
