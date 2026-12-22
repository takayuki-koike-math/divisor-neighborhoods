# 因子の近傍と上田理論の Lean 形式化

Takayuki Koike and Masakazu Takakura, *Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*, [arXiv:2612.26812](https://arxiv.org/abs/2612.26812).

このリポジトリは上記論文の Lean 4 による補助資料です。数学的な主張と証明は論文を参照してください。

[English](README.md) · [節ごとの証明案内](Bridges/README.md) · [検査手順](README.md#reproducing-the-checks)

## 論文の定理と Lean の対応

定理1.1 と1.3 では、連結な $n$ 次元複素多様体 $X$（$n\geq 2$）上の零でない有効因子 $D$ を考え、被約台 $Y$ はコンパクトかつ連結とします。

### 定理1.1　局所擬凸な近傍と交点数

[定理1.1 の証明](Bridges/TraceGTProofV7.lean) は、論文の幾何学的仮定から $q_\omega(D)\leq 0$ と等号成立条件を示します。等号の場合には、平坦計量に関する標準切断の対数のカレント等式と、滑らかな Levi 平坦境界をもつ近傍基も得ます。

- [次数の同定](Bridges/TraceDegreeIdentificationV7.lean) と [計量独立性](Bridges/TraceDegreeAmbientV7.lean) により、序論の定義と式 (2.9) がつながります。[曲面の場合](Bridges/TraceGTSurfaceV7.lean) は整数の自己交点数についても結論を得ます。
- [式 (2.8)](Bridges/README.md#integration-over-singular-components-in-28) では ANNS III.2.99 の直接版 Poincaré–Lelong 公式を使い、特異点解消を仮定せずに特異な既約成分を扱います。
- [補題2.3 と補題2.2](Bridges/Dirichlet/Lemmas.lean) は、$f\in W^{1,2}_0(\Omega,\mathbb R)\cap C^\infty(\Omega,\mathbb R)$ と $\Delta_\omega f\in L^2$ から直接使えます。補題2.3 は $V$ 上の任意の非負の滑らかなコンパクト台関数を受け取り、$\Omega\cap V$ 上で重み付き $L^2$ 評価と誤差項を含む不等式を示します。補題2.2 は分割の和で誤差項を消し、$\Omega$ 上で $dd^cf\in L^2$ と $\int_\Omega (dd^cf)^2\wedge B_\omega\geq0$ を示します。[結論の定義](Bridges/Dirichlet/Results.lean) と [検査](Bridges/Dirichlet/Audit.lean) も参照できます。
- [補題2.3 の境界正則性](Bridges/README.md#boundary-regularity-in-lemma-23) は、論文で引用した Gilbarg–Trudinger 8.13 のうち、この証明で必要な場合を示しています。
- [定理1.1 直後の帰結](Bridges/AfterTheorem11.lean) には、特異コホモロジーでの実第一 Chern 類の消滅から $q_\omega(D)=0$ を導く証明、台上でユニタリ平坦な場合の帰結、Kähler 曲面で法束が位相的に自明な滑らかなコンパクト曲線についてのクラス $(\beta)$ の判定があります。

### 定理1.2　クラス $(\gamma)$ の例

[定理1.2 の存在証明](Bridges/Normalized/Theorem12.lean) は、連結な非コンパクト複素曲面と滑らかな楕円曲線の一組を構成し、三項を同時に証明します。[補題3.1 と例の構成](Bridges/Normalized/README.md) では、懸垂の族を貼り合わせ、単位円上で一様な管状近傍を取り、ANNS IV.7 と V.4.6 を使います。

1. [法束の次数](Bridges/Normalized/NormalDegree.lean) では、選んだ楕円曲線上で横断座標変換の微分を遷移関数として正則直線束を貼り、ANNS の次数が零であることを示します。[クラスの比較](Bridges/Normalized/GammaClass.lean) では、無限型であり、局所定義関数を局所定数のユニタリ遷移で貼れる近傍が存在しないことと、ANNS のクラス $(\gamma)$ の定義が同値であることを示します。
2. 曲線の任意の開近傍の中に、曲線を含む相対コンパクト領域を取ります。その境界は滑らかで連結であり、全点で強擬凹です。
3. 曲線上では $+\infty$ を許す連続関数が曲線の外で多重劣調和なら、曲線全体を含むある近傍で一様な実数上界を得ます。論文で小池・小川の定理1.5 を引用する箇所では、Baire の定理を適用する際に、論文と同じ開稠密集合の共通部分から[小周期をもつパラメータを選んで直接証明](Bridges/Normalized/README.md#all-three-assertions-of-theorem-12)します。Pérez-Marco の結果を仮定する[別の証明](Bridges/Normalized/KOExample.lean)も収録しています。

[定理1.2 直後の近傍に関する二つの帰結](Bridges/Normalized/AfterTheorem12.lean) も同じ曲線について示します。§3 末尾のとおり、楕円曲線の局所座標 $a$ と横方向の二乗半径 $\rho$ から $i\partial\bar\partial(|a|^2+\rho)$ を作り、曲線の Kähler 近傍 $W$ を得ます。$W$ の中で曲線を含み、$W$ での閉包がコンパクトな開集合が局所擬凸なら、定理1.1 によって平坦な近傍が得られ、クラス $(\gamma)$ に矛盾します。開集合が連結でない場合は曲線を含む連結成分に適用します。

[定理1.2 (3) からの帰結](Bridges/Normalized/NoDivergentPSH.lean) として、同じ曲線 $C$ の任意の開近傍 $V$ について、$C$ に沿って $+\infty$ に発散する連続多重劣調和関数 $\Phi:V\setminus C\to\mathbb R$ が存在しないことを示します。原稿どおり、発散は $C$ に近づく任意の列について課します。$C$ 上で値を $+\infty$ とする延長は順序位相に関して連続となり、(3) の上界に矛盾します。したがって (2) の強擬凹な境界は、この発散条件を満たす連続多重劣調和関数のレベル集合にはなりません。

### 定理1.3 (1) と系4.3　延長の障害と Levi 平坦なレベル集合

$Y$ は Kähler 近傍をもち、$[D]|_Y$ はユニタリ平坦とします。論文どおりユニタリ平坦延長と初期生成切断を固定する場合、[定理1.3 (1)](Bridges/ProofV7Statement.lean) と [系4.3](Bridges/OpenCriterion.lean) に追加の入力はありません。定理では、台に沿って発散する滑らかな多重劣調和関数が増大度の上界と Levi 階数 $\geq 2$ を満たすとき、ある正の次数で生成切断の延長が不可能になることを示します。系では同じ比較層と生成切断について無限型と仮定し、発散と増大度の条件の下で、台の近くでの Levi 階数 $\leq 1$ と、十分大きいすべての正則値に対応するレベル集合のコンパクト性と Levi 平坦性を示します。

[コンパクトな台からの構成](Bridges/Compact/FlatCompact.lean) では、近傍レトラクションを仮定せず、ANNS IV.6.4–5 の `ComparisonLine.closed_extension` を用います。近傍上の平坦束の局所枠を $Y$ に引き戻し、比較層に使う遷移係数との一致を被約な $Y$ 上の切断として示します。さらに ANNS III.2.130 により、制限したユニタリ平坦構造の類が最初に指定した類に一致します。制限同型から得た生成切断 $\tau_0$ を使い、`theorem_1_3_1_of_compact` と `corollary_4_3_of_compact` を導きます。

### 定理1.3 (2)　上田型と増大度の下限

[最終定理](Bridges/FiniteGrowth.lean) では、滑らかな被約曲線について、上田型が許される増大指数の下限に一致することを示します。曲線上の制限束にユニタリ平坦構造を与えた形、延長と生成切断を固定した形、法束から出発する形があります。

[横断方程式の比較](Bridges/FiniteOrder.lean) と [逆向きの比較](Bridges/FiniteCurve.lean) により、論文で使う上田型と ANNS の有限型の次数が一致します。正の有限型 $\ell$ の場合に必要な次の二つは、ANNS V.4.6 から導きます。

1. [存在](Bridges/FiniteUpper.lean)　各 $a>\ell$ に対して、曲線全体の穴あき近傍で滑らかかつ強多重劣調和で、局所的に $|w|^{-a}$ と同程度に増大する関数が存在します。
2. [定数性](Bridges/FiniteLower.lean)　$0<c<\ell$ で $o(|w|^{-c})$ の滑らかな多重劣調和関数について、上田の定数性定理を適用します。候補の増大指数 $b<\ell$ に対して $b<c<\ell$ を選ぶと、曲線に沿った発散に矛盾します。

無限型の場合は定理1.3 (1) を使い、下限を取る集合が空であることを示します。

## 検査結果の読み方

[基本部分](CORE.md) は mathlib のみで検査できます。多様体上の定理は [ANNS v0.75.0](https://github.com/takayuki-koike-math/anns-lean/tree/v0.75.0) に同梱の上田理論と Oka のライブラリを含めて[検査します](Bridges/README.md#reproduce-the-optional-build)。[定理1.2 の八つの検査ファイル](Bridges/Normalized/README.md#verification) は補題3.1 から三項の同時証明とその直後の帰結までを扱います。[平坦延長の検査](Bridges/Compact/Audit.lean) では延長の構成、局所枠の同定、定理1.3 (1) と系4.3 を確認できます。

[多様体上の検査ファイル](Bridges/Audit.lean) で、`#check` は定理の型を、`#print axioms` は証明が依存する公理を表示します。引数として置いた仮定は定理の型に現れます。論文と Lean の定式化が一致するかどうかは数学的な確認を要します。
