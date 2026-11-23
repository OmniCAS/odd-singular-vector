## 内容

**Example 10**（LLW 2019）. \(\mathfrak g=\mathfrak{osp}(6|2)\)，\(\rho=(-2\mid2,1,0)\)，\(\beta=\delta_1+\epsilon_1\)，\(\lambda=(a\mid b_1,b_2,b_3)\) 满足 \(a=b_1+4\)，即 \((\lambda+\rho,\beta)=0\)。论文写出一个 15 项的元素 \(S_{-\beta}\)，每一项是若干负根向量 \(e_\alpha\) 的乘积乘一个 \(b\) 的多项式，例如领头项 \(e_{\epsilon_3-\epsilon_2}e_{-\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}^2e_{\epsilon_1-\delta}\)（系数 1）与末项

\[
(b_1-b_2+1)(b_1+b_2+3)(b_1-b_3+2)(b_1+b_3+2)\,e_{-\epsilon_1-\delta},
\]

并说直接计算表明 \(S_{-\beta}v_\lambda^+\) 是唯一的奇异向量（相差标量）。

## 核对的结果

- 第 3 项印成 \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_2}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\)，它的权是 \(-\delta-\epsilon_2\)，不是 \(-\beta\)；应为 \(e_{-\epsilon_3-\epsilon_2}e_{\epsilon_3-\epsilon_1}e_{\epsilon_2-\epsilon_1}e_{\epsilon_1-\delta}\)。
- 第 6 项印成 \(e_{-\epsilon_3-\epsilon_1}e_{-\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\)，它的权是 \(-\delta-\epsilon_1-2\epsilon_3\)；应为 \(e_{-\epsilon_3-\epsilon_1}e_{\epsilon_3-\epsilon_1}e_{\epsilon_1-\delta}\)。
- 改正后：权空间是 15 维的，这 15 个单项式线性无关，15 个系数与解方程得到的逐个相等，元素是奇异向量；超平面上奇异向量恰好一维（[计算](#/computations?at=example-10)，[勘误 9](#/errata)）。
- SageMath 的重算用另一套实现、直接按 §2.4 的矩阵构造根向量，结论相同，并且穷举“只改一个因子”的改法，得到上面的改法是唯一的（[实验](#/exp/example-10)，算出来的）。用 Lean 生成元写出的 15 项见[案例](#/case/osp6-2-d1pe1)。

## 直观理解

\(\delta+\epsilon\) 型的根不在 \(\mathfrak{gl}\) 型的 Levi 子代数里，按 PBW 单项式写，公式 (7) 那种链的结构没有了：有的系数不再是一次因子之积，例如第 5 项的系数 \(-\big[(b_1-b_2)(b_1+b_2+3)+(b_2-b_3+2)(b_2+b_3+2)\big]\) 是不可约的二次式。论文说公式“不容易推广”到这种根，原因就在这里。论文之外的 [[chain-formula]] 换了写法：链从 \(\bar\epsilon_1\) 出发往前走，经过 \(\epsilon\) 那一块的两半（\(\bar\epsilon_k\) 与 \(\epsilon_k\)）；链上的根向量之积不是 PBW 单项式，在这种写法下系数又都是一次式之积。

## 在论文中的作用

支持 Conjecture 8 的例子，也是论文里唯一的 \(\delta+\epsilon\) 型例子。改正两个印错的单项式之后，Example 10 本身也已在 Lean 里证明并认证：这个向量的权是 \(\lambda-\beta\)、处处不为零，在超平面上被 \(\mathfrak n^+\) 零化并张成奇异向量（`example_10_primitive` {{lean:example_10_primitive}}、`example_10_unique` {{lean:example_10_unique}}，[形式化条目](#/lean/item/ex-10)）。这一类根的一维性 `conjecture_8_plus` {{lean:conjecture_8_plus}} 已证并经 comparator 认证，\(\mathfrak{osp}(6|2)\) 的 \(\delta_1+\epsilon_1\) 在其中，所以论文“唯一”的那句话对超平面上的每个权成立；这个奇异向量也有显式公式：[[chain-formula]] 把它写成对 \(2^5\) 个子集的和，Lean 证明并认证了它在超平面上恰在 \(l_1=b_1+2=0\) 处为零，其余地方张成奇异向量，在 \(l_1=0\) 上它沿 \(\beta\) 的导数给出奇异向量；Lean 还证明了链和向量对每个 \(\lambda\) 都等于改正后的 Example 10 向量的 \(-2(b_1+2)\) 倍（`example_10_chain` {{lean:example_10_chain}}）：链和按 32 个子集展开、化成 15 个 PBW 正规字，两边逐字相等，所以论文印出的 15 个系数（改正两个单项式后）也在 Lean 里得到了证明。[[osp-elimination]] 把它推广到更多的代数，并对超平面上的每个权得到唯一性；SageMath 实验推到 50 个代数、401 个情形，并且对每个权给出完整的结论（[实验](#/exp/conjecture-8)；都是算出来的）。末项 \(f_\beta\) 的系数是一次因子之积，[猜测 C1](#/exp/fbeta-coefficient) 把它推广成一般的乘积公式；后来链和公式给出了它的纸面推导，没有写成 Lean（[[chain-formula]]）。

## 出处

- LLW 2019 Example 10。
