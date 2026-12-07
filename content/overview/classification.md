这一章把前面各章的结论按李超代数的分类收拢起来，也是本项目的最终结论：哪些型、哪些 Borel 已经有结果，结果核验到什么程度，能写成什么定理，剩下的写成什么猜想。分类与 Borel 子代数见[第 1 章](#/book/lie-superalgebras)（[[superalgebra-classification]]、[[borel-subalgebras]]）。

## 问题

设 \(\mathfrak g\) 是 basic 李超代数（A 型取 \(\mathfrak{gl}(m|n)\)），取定 Borel 子代数 \(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\)，\(\beta\) 是奇正根，\(\lambda\) 是权。记

\[
V_\beta(\lambda)=\{v\in M(\lambda)_{\lambda-\beta}:\ \mathfrak n^+v=0\},
\]

它的非零元就是 \(M(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量。同态 \(M(\lambda-\beta)\to M(\lambda)\) 由最高权向量的像决定，而这个像可以是 \(V_\beta(\lambda)\) 的任意元素，所以 \(\dim V_\beta(\lambda)=\dim\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))\)。预期的答案是一个二分：

\[
\dim V_\beta(\lambda)=\begin{cases}1, & 2(\lambda+\rho,\beta)=(\beta,\beta),\\ 0, & \text{否则}.\end{cases}
\]

\(\beta\) 迷向时条件就是 \((\lambda+\rho,\beta)=0\)，超平面上的那一半就是 LLW 的 [[conjecture-8]]。超平面之外的那一半是经典的：若 \(V_\beta(\lambda)\ne0\)，二次 Casimir 元在 \(M(\lambda)\) 上与在权 \(\lambda-\beta\) 的奇异向量上的标量相同，即 \((\lambda+\rho,\lambda+\rho)=(\lambda-\beta+\rho,\lambda-\beta+\rho)\)，这正是 \(2(\lambda+\rho,\beta)=(\beta,\beta)\)。这个论证对每个 basic 型、每个 Borel 都成立（\(\rho\) 取那个 Borel 的）。

## 定理

**定理.** 设 \((\mathfrak g,\mathfrak b)\) 是下列之一：

1. \(\mathfrak{gl}(m|n)\)，\(m,n\ge1\)（包括 \(\mathfrak{gl}(n|n)\)），标准 Borel，以及另一个只有一个奇单根的 Borel（\(\delta\)、\(\epsilon\) 两块对调）；
2. \(\mathfrak{osp}(M|2n)\)，\(M\ge1\)，“\(\delta\) 在前”的 Borel（\(M\) 为奇数或 \(M\ge4\) 时就是标准 Borel；\(M=2\) 时它有两个奇单根）；
3. \(\mathfrak{osp}(2m|2n)\)，\(m\ge1\)，“\(\epsilon\) 在前”的 Borel（\(m=1\) 时就是 \(C(n+1)\) 的标准 Borel）；
4. \(D(2,1;\alpha)\)（\(\alpha\ne0,-1\)）的三个只有一个奇单根的 Borel（标准的一个，与把 \(\epsilon_1,\epsilon_2,\epsilon_3\) 轮换得到的两个），\(G(3)\) 的标准 Borel，\(F(4)\) 的标准 Borel (i) 与第二个只有一个奇单根的 Borel (ii)。

则对 \(\mathfrak g\) 的每个奇正根 \(\beta\)（迷向与否）和每个权 \(\lambda\)，上面的二分成立；并且在超平面上，\(V_\beta(\lambda)\) 由一个显式写出的向量张成。

除第 2 条里 \(\mathfrak{osp}(2|2n)\) 的“\(\delta\) 在前”外，这些 Borel 都恰有一个奇单根 \(\alpha_*\)，按 \(\alpha_*\) 的系数分次，深度不超过 2：\(\mathfrak g=\mathfrak g_{-2}\oplus\mathfrak g_{-1}\oplus\mathfrak g_0\oplus\mathfrak g_1\oplus\mathfrak g_2\)。反过来，只有一个奇单根的 Borel（\(\mathfrak{gl}\)、\(\mathfrak{osp}\) 按 \(\epsilon\delta\) 序列数，相差 \(\mathfrak g\) 的自同构的算同一个；例外型是枚举根系算出来的）是：A 型两个，B 型一个，C 型一个，D 型两个，\(D(2,1;\alpha)\) 三个，\(G(3)\) 一个，\(F(4)\) 三个。其中只有 \(F(4)\) 的第三个 (iii) 分次深度超过 2（是 4），不在定理里。

\(\mathfrak{osp}\) 与例外型的纸面证明走同一条路线：(1) 权 \(\lambda-\beta\) 的向量落在 \(U(\mathfrak n_0^-)\,\mathfrak g_{-1}v_\lambda\) 里；(2) Casimir 论证：其中被 \(\mathfrak n_0^+\) 零化的向量被 \(\mathfrak n^+\) 零化，当且仅当 \(\lambda\) 在超平面上；(3) 被 \(\mathfrak n_0^+\) 零化的这种向量对每个 \(\lambda\) 至多一维；(4) 它由 \(\mathfrak g_0\) 各单理想的移位 Casimir 元之积作用在 \(f_\beta v_\lambda\) 上给出，展开就是链和。Lean 的证明在若干步上不同。

各部分核验到的程度不同（状态的含义见下面“四种状态”一节）：

| 情形 | 超平面之外为零 | 超平面上恰好一维 | 显式的张成向量 |
| --- | --- | --- | --- |
| 1. \(\mathfrak{gl}(m|n)\)，标准 Borel | **认证** | **认证**（Theorem 1） | **认证**（公式 (7)） |
| 1. \(\mathfrak{gl}(m|n)\)，另一个只有一个奇单根的 Borel | **认证**（换奇偶的同构，归到上一行） | **认证** | **认证**（同一个公式，换奇偶） |
| 1. \(\mathfrak{sl}(m|n)\)，\(m\ne n\)，标准 Borel | **认证** | **认证** | **认证**（同一个公式 (7)） |
| 1. \(\mathfrak{sl}(m|n)\)，\(m\ne n\)，另一个 Borel | **认证** | **认证** | **认证**（同一个公式，换奇偶） |
| 2. \(\mathfrak{osp}(M|2n)\)，“\(\delta\) 在前” | **认证** | **认证** | **认证**（链和；\(l_t=0\) 上用导数，或除以 \(2l_t\)） |
| 3. \(\mathfrak{osp}(2m|2n)\)，“\(\epsilon\) 在前” | **认证** | **认证** | **认证**（链和，处处非零） |
| 4. \(D(2,1;\alpha)\)，标准 Borel | **认证** | **认证** | **认证**（\(\mathfrak{sl}(2)\) 的移位 Casimir 之积，处处非零） |
| 4. \(D(2,1;\alpha)\)，另两个只有一个奇单根的 Borel | **认证**，**计算** | **认证**，**计算** | **认证**，**计算**（\(\mathfrak{sl}(2)\) 的移位 Casimir 之积，处处非零） |
| 4. \(G(3)\) | **认证** | **认证** | **认证**，**计算**（\(G_2\) 的移位 Casimir 之积，处处非零） |
| 4. \(F(4)\)，标准 Borel (i) | **认证** | **认证** | **认证**，**计算**（\(\mathfrak{so}(7)\) 的移位 Casimir 之积；三个根上它等于一个线性型乘处处非零的 \(v(\lambda)\)，线性型为零处由 \(v(\lambda)\) 张成：**认证**；\(v(\lambda)\) 是沿 \(\beta\) 的导数的倍数：**纸面**，**计算**） |
| 4. \(F(4)\)，第二个只有一个奇单根的 Borel (ii) | **认证**，**计算** | **认证**，**计算** | **认证**，**计算**（移位 Casimir 之积，处处非零） |

“认证”的部分见[形式化](#/lean)的 \(\mathfrak{gl}\)、\(\mathfrak{osp}\) 与例外型各组条目；“纸面”的部分是 LeanProver 的证明稿，经另一个模型实例审稿，没有经过人审查。例外型的“计算”是 \(\lambda\) 取符号参数的精确计算，对每个 \(\lambda\) 成立：二分本身；有公式的地方，移位 Casimir 之积等于链和，并且是直接解出的奇异向量 \(v\) 的 \(c\) 倍，\(c\) 是非零常数，只有 \(F(4)\) 标准 Borel 的三个根上 \(c=K\,(\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)\)（\(\bar\beta\) 是 \(\beta\) 在 \(\mathfrak{so}(7)\) 的 Cartan 子代数上的限制），在 \(c=0\) 上沿 \(\beta\) 的导数张成。逐步的演算与 43 个根的全表见[公式演算](#/worked)。

**A 型的几种形式.** 第 1 条的第二个 Borel 由 \(\mathfrak{gl}(m|n)\cong\mathfrak{gl}(n|m)\)（把基向量的奇偶对换）变成 \(\mathfrak{gl}(n|m)\) 的标准 Borel，奇根、Verma 模、\(\rho\) 与超平面都对应过去；这个同构在 Lean 里写出来了（\(U(\mathfrak{gl}(m|n))\cong U(\mathfrak{gl}(n|m))\)，把这个 Borel 的 Verma 理想送到标准 Borel 的，把公式送到公式），所以第二个 Borel 的二分与公式都已认证（[登记表](#/lean/item/gl-second)）。\(\mathfrak{sl}(m|n)\)，\(m\ne n\)（即 \(A(m-1|n-1)\)）的结论由 \(\mathfrak{gl}(m|n)\) 照搬：\(\mathfrak{gl}(m|n)=\mathfrak{sl}(m|n)\oplus\mathbb CI\)，\(I\) 是中心；\(M_{\mathfrak{gl}}(\lambda)\) 限制到 \(\mathfrak{sl}(m|n)\) 就是 \(M_{\mathfrak{sl}}(\lambda|_{\mathfrak h_{\mathfrak{sl}}})\)；\(\mathfrak h=\mathfrak h_{\mathfrak{sl}}\oplus\mathbb CI\) 而每个根在 \(I\) 上为零，所以根格到 \(\mathfrak h_{\mathfrak{sl}}^*\) 的限制是单射，权空间、\(\mathfrak n^+\) 与超平面都不变。Lean 里认证的是：\(U(\mathfrak{gl}(m|n))\) 里由 \(\mathfrak{sl}(m|n)\) 生成的子代数（由 \(E_{i,j}\)，\(i\ne j\)，生成）就是 \(U(\mathfrak{sl}(m|n))\)（[登记表](#/lean/item/sl-env)）；对标准 Borel 与两块对调的 Borel，\(\mathfrak{gl}\) 的 Verma 模限制到它就是 \(\mathfrak{sl}\) 的 Verma 模，超平面上奇异向量一维、\(\mathrm{Hom}=\mathbb C\)，超平面之外为零（[标准 Borel](#/lean/item/sl)、[两块对调的 Borel](#/lean/item/sl-second)）。\(\mathfrak{sl}(m|n)\) 的其余 Borel 只有纸面上的同一个论证（用[下一章](#/borels)的定理）。\(\mathfrak{gl}(n|n)\) 在定理里（Theorem 1 与 Lean 的陈述对所有 \(m,n\) 成立）。\(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\)（即 \(A(n-1|n-1)\)）不在这条定理里：这时 \(I\in\mathfrak{sl}(n|n)\)，超迹泛函 \(\sum_s\delta_s-\sum_t\epsilon_t\) 在 \(\mathfrak h_{\mathfrak{sl}}\) 上为零，又是正根之和，于是 \(\mathfrak{gl}\) 的不同的权 \(\lambda-\beta\) 与 \(\lambda-\beta-k\big(\sum_s\delta_s-\sum_t\epsilon_t\big)\)（\(k\ge0\)）在 \(\mathfrak h_{\mathfrak{sl}}\) 上不能区分，\(\mathfrak{sl}\) 的权空间变大。按 \(\mathfrak{gl}(n|n)\) 的根格分次，二分仍然成立（纸面证明）；按权的陈述归到“\(k\ne0\) 时 \(V_{\beta+k\tau}(\lambda)=0\)”（\(\tau\) 是超迹泛函）：标准 Borel 下，例外只可能出现在三类显式的仿射子空间上（纸面证明），\(n=2,3,4\) 算过成立，\(n\ge5\) 没有解决；\(n=2\) 的另外四个 Borel 上按权的陈述不成立（平凡），见[下一章](#/borels)。

**推论.** 每个 basic 型（A 型以 \(\mathfrak{gl}(m|n)\) 的形式，\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）由它得到），在它的标准 Borel 下，对每个奇正根，二分成立，超平面上有显式的张成向量。\(\beta\) 迷向时超平面上的一半就是论文的 Conjecture 8；非迷向的奇根（\(B(m|n)\) 的 \(\delta_s\)，包括 \(\mathfrak{osp}(1|2n)\) 的全部奇根，与 \(G(3)\) 的 \(\delta\)）同样有这个二分。标准 Borel 下，二分的两半对每个 basic 型都已认证；显式的张成向量也都已认证，包括 \(F(4)\) 标准 Borel 三个根上、移位 Casimir 之积为零处用的 \(v(\lambda)\)；只有“\(v(\lambda)\) 是沿 \(\beta\) 的导数的倍数”这一句是纸面证明加计算。

这是因为每个 basic 型的标准 Borel 都在定理的情形里：A 型是情形 1，\(B\)、\(D\) 型是情形 2，\(C\) 型是情形 3，例外型是情形 4。

**所以：只有一个奇单根的 Borel，除 \(F(4)\) 的 (iii) 外全部有证明。** 其中二分与显式向量都已认证的是：\(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{sl}(m|n)\)（\(m\ne n\)）各自的两个 Borel、\(\mathfrak{osp}\) 的全部（另加有两个奇单根的 \(\mathfrak{osp}(2|2n)\) “\(\delta\) 在前”）、\(D(2,1;\alpha)\) 的三个、\(G(3)\) 的一个、\(F(4)\) 的 (i) 与 (ii)。有几个奇单根的 Borel 见[下一章](#/borels)：\(\mathfrak{gl}(m|n)\) 的每个 Borel 都有二分（纸面证明），而 \(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 上，二分不成立（对每个 \(\lambda\) 的答案已认证：\(\lambda=0\) 与 \(\lambda=\beta\) 处恰好二维）。

## 猜想，与现在的答案

**猜想.** 对每个 basic 李超代数 \(\mathfrak g\)（A 型取 \(\mathfrak{gl}(m|n)\)）、每个 Borel 子代数、每个奇正根 \(\beta\) 与每个权 \(\lambda\)，二分成立。

超平面之外的那一半对每个 Borel 都是经典的，所以猜想的内容是超平面上恰好一维。\(\beta\) 迷向时这就是 LLW 的 Conjecture 8（论文没有限定 Borel）；把非迷向的奇根（\(B(m|n)\) 的 \(\delta_s\)、\(G(3)\) 的 \(\delta\)）也放进来，是本站的推广。

**现在的答案**（详见[下一章](#/borels)）：

- \(\mathfrak{gl}(m|n)\) 与 \(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的**每个** Borel：二分成立，超平面上的奇异向量由一个对链求和的显式向量张成（纸面证明；标准的与两块对调的两个 Borel 已认证）。支撑是 A 型的根（在任何 basic 型里）同样成立（纸面证明）。
- 奇反射能传过去的地方：对每个 \(\lambda\)，奇异向量不为零当且仅当 \(\lambda\) 在超平面上；对一般的 \(\lambda\)，恰好一维（纸面证明）。这包括 \(\mathfrak{osp}\) 的每个 Borel 与每个奇正根。
- \(F(4)\) 的第三个 Borel：六个次数为 1 的根，二分成立（纸面证明）；两个次数为 3 的根，超平面上每一点恰好一维是算出来的。
- **不成立**：\(D(2,1;\alpha)\) 单根全是奇根的那个 Borel，\(\beta\) 取三个单根之和：超平面之外为零，超平面上 \(\lambda\ne0,\beta\) 时一维，\(\lambda=0\) 与 \(\lambda=\beta\) 时恰好二维（已认证）。至此 \(D(2,1;\alpha)\) 的四个 Borel、全部奇正根、全部权都有认证的答案。
- **不成立**：\(\mathfrak{osp}(2m|2n)\) 里字母以 \(\delta\,\epsilon\) 结尾的 Borel，\(\beta=\epsilon_i+\delta\)：在超平面里两个余维 2 的仿射子空间上至少二维（纸面证明；原因是两条互不相交的“支路”）。沿奇反射传过去，只有两个奇单根的 \(\mathfrak{osp}(6|2)\) 的一个 Borel 上的失败也有纸面证明。
- \(\mathfrak{osp}\) 到 \(\mathfrak{osp}(6|4)\) 的每个 Borel：583 对 (Borel, 根) 对每个 \(\lambda\) 都已判定，542 对成立，41 对不成立（算出来的）。\(G(3)\)、\(F(4)\) 的每个 Borel：\(G(3)\) 的 28 对里 1 对、\(F(4)\) 的 48 对里 6 对不成立，都在有多个奇单根的 Borel 上（算出来的）。
- \(\mathfrak{sl}(2|2)\)、\(\mathfrak{psl}(2|2)\) 既非标准也非反标准的四个 Borel：按权的陈述不成立（平凡：两个同权的根向量）。

所以上面的猜想照原样不成立。论文的 Conjecture 8 按任意 Borel 来读，它的结论在这些情形里不成立；对标准 Borel 与 \(\mathfrak{gl}(m|n)\) 的每个 Borel，它成立。

**剩下的问题**：

- 对 A 型之外、有几个奇单根的 Borel，描述超平面上 \(\dim V_\beta(\lambda)\ge2\) 的那些 \(\lambda\)。在算过的例子里，它们都是由各个 Borel 的“支路”向量张成的（下一章的猜想 Q′，只有计算）；哪些子空间出现、维数 3 与 5 的规律，没有解决。
- 支路向量的存在：\(\beta-\alpha\) 是偶根的倍数、或 \(\alpha\) 在 \(\beta\) 里系数为 2 的情形，失败只有计算。
- \(F(4)\) 第三个 Borel 的两个三次根、\(G(3)\) 与 \(F(4)\) 其余 Borel 的结论：只有计算，没有证明。
- \(\mathfrak{sl}(n|n)\)、\(\mathfrak{psl}(n|n)\) 按权的陈述：\(n\ge5\) 的标准 Borel，在三类例外集合上；\(n\ge3\) 的其他 Borel。
- 纸面证明经人审查；写成 Lean 的还缺：\(G(3)\)、\(F(4)\) 的移位 Casimir 之积展开成链和；\(F(4)\) 标准 Borel 三个根上“\(v(\lambda)\) 是导数的倍数”这一句；只有一个奇单根的 Borel 的清单本身；Kac 模一节；以及下一章的结果（\(\mathfrak{sl}(m|n)\) 的两个 Borel 与 \(D(2,1;\alpha)\) 那个 Borel 除外，它们已认证）。

这项工作于 2026-12-06 收束；2026-12-07 为当时列出的开放问题重开了一轮（结果在[下一章](#/borels)），之后再次收束，上面这些不再推进。

不在问题里的：strange 型与 Cartan 型（没有非退化的偶不变型，\(\rho\) 与超平面没有定义）。

## 四种状态

下面逐格的表里，每个格子由一个或几个标签组成，每个标签是四种状态之一，外加“文献已有”的标记：

{{classification:legend}}

四种状态分开写，不合并。一个格子里可以有几个标签，各管一部分：例如“纸面”的证明加“计算”的核对，或者例外型的“纸面”证明加上“文献已有”的标记。

## 逐格的现状

行按型分组，每一行是一个 Borel 与一类奇正根。三列分别问：在超平面上，奇异向量是否恰好一维；有没有显式公式；公式在哪里为零，为零处用什么代替。认证的标签链接到本书相应的一节，“◆ Lean”链接到形式化登记表的条目。超平面之外为零不单列：\(\mathfrak{gl}(m|n)\) 的两个 Borel、\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的两个 Borel、“\(\delta\) 在前”与“\(\epsilon\) 在前”的 \(\mathfrak{osp}\)、\(D(2,1;\alpha)\) 的三个 Borel、\(G(3)\) 的标准 Borel 与 \(F(4)\) 的 (i)、(ii) 已认证（登记表的 [\(\mathfrak{gl}(m|n)\) 超平面外](#/lean/item/thm-1-off)、[\(\mathfrak{gl}(m|n)\) 的第二个 Borel](#/lean/item/gl-second)、[\(\mathfrak{sl}(m|n)\)](#/lean/item/sl)、[\(\mathfrak{sl}(m|n)\) 的第二个 Borel](#/lean/item/sl-second)、[超平面之外没有奇异向量](#/lean/item/off-hyperplane)、[\(\epsilon\) 在前的 Borel](#/lean/item/eps-borel)、[\(D(2,1;\alpha)\)](#/lean/item/d21)、[\(D(2,1;\alpha)\) 的另两个 Borel](#/lean/item/d21-borel)、[\(G(3)\)](#/lean/item/g3)、[\(F(4)\)](#/lean/item/f4)与[\(F(4)\) (ii)](#/lean/item/f4-ii)十一条），其余是经典论证。

{{classification:status}}

## 怎么读这张表

- **认证的范围**：\(\mathfrak{gl}(m|n)\) 的标准 Borel，对所有 \(m,n\ge1\)（包括 \(\mathfrak{gl}(n|n)\)），二分的两半与公式 (7)；它的第二个 Borel（经 Lean 里写出的换奇偶同构，[登记表](#/lean/item/gl-second)）；\(\mathfrak{sl}(m|n)\)（\(m\ne n\)）的标准 Borel 与两块对调的 Borel（[登记表](#/lean/item/sl)、[登记表](#/lean/item/sl-second)），对象是 \(U(\mathfrak{gl}(m|n))\) 里由 \(\mathfrak{sl}(m|n)\) 生成的子代数，它就是 \(U(\mathfrak{sl}(m|n))\)（[登记表](#/lean/item/sl-env)）；\(\mathfrak{osp}\) 的“\(\delta\) 在前”的 Borel；\(\mathfrak{osp}(2m|2n)\) 的“\(\epsilon\) 在前”的 Borel（包括 \(C(n+1)\) 的标准 Borel）。\(\mathfrak{osp}\) 的 Lean 陈述对一般的 \(M\)、\(N\) 成立（\(\mathfrak{osp}(2M|2N)\) 与 \(\mathfrak{osp}(2M+1|2N)\)），不是小秩；它们与论文的对应依赖 [[osp]] 的可信定义（“\(\epsilon\) 在前”另有一组可信定义，见[登记表](#/lean/item/def-osp-eps)）。\(D(2,1;\alpha)\) 认证的是标准 Borel 与它的全部四个奇正根 \(\epsilon_1\pm\epsilon_2\pm\epsilon_3\)：Lean 陈述对每个 \(\alpha\) 成立，\(\alpha\ne0,-1\) 时代数就是 \(D(2,1;\alpha)\)，\(\alpha=0,-1\) 时代数不单，是附带情形；可信定义见[登记表](#/lean/item/def-d21)。\(G(3)\) 认证的是标准 Borel（单根 \(\delta+\epsilon_3,\ \epsilon_1,\ \epsilon_2-\epsilon_1\)）与全部七个奇正根 \(\delta+\mu\)（\(\mu\in\{0,\pm\epsilon_i\}\)），包括非迷向的 \(\delta\)：超平面上恰好一维、\(\mathrm{Hom}=\mathbb C\)，超平面之外为零；显式向量 \(\prod_\mu(\Omega-c(\lambda+\mu))f_\beta v_\lambda\)（\(\Omega\) 是 \(G_2\) 的 Casimir 元）也已认证：权是 \(\lambda-\beta\)，处处非零，超平面上张成（[登记表](#/lean/item/g3-formula)）；可信定义见[登记表](#/lean/item/def-g3)。\(F(4)\) 认证的是标准 Borel（单根 \(\tfrac12(\delta-\epsilon_1-\epsilon_2-\epsilon_3),\ \epsilon_1-\epsilon_2,\ \epsilon_2-\epsilon_3,\ \epsilon_3\)）与全部八个奇正根 \(\tfrac12(\delta\pm\epsilon_1\pm\epsilon_2\pm\epsilon_3)\)：超平面上恰好一维、\(\mathrm{Hom}=\mathbb C\)，超平面之外为零；显式向量（\(\Omega\) 是 \(\mathfrak{so}(7)\) 的 Casimir 元）也已认证：五个根上处处非零，另三个根上恰在 \((\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)=0\) 上为零，超平面上非零处张成（[登记表](#/lean/item/f4-formula)）；那三个根上 \(W=(\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)\cdot v(\lambda)\)，\(v(\lambda)\) 是处处非零的多项式族，在整个超平面上被 \(\mathfrak n^+\) 零化（[登记表](#/lean/item/f4-div)）；“\(v(\lambda)\) 是 \(W\) 沿 \(\beta\) 的导数的倍数”由此用莱布尼茨法则得到，没有单独写成 Lean；可信定义见[登记表](#/lean/item/def-f4)。\(D(2,1;\alpha)\) 另两个只有一个奇单根的 Borel 认证了同样的七条（权、超平面上被 \(\mathfrak n^+\) 零化、处处非零、张成、\(\mathrm{Hom}=\mathbb C\)、超平面之外为零与 \(\mathrm{Hom}=0\)），连同显式向量；Lean 里由置换三份 \(\mathfrak{sl}(2)\) 并缩放生成元的代数同构 \(U(D(2,1;\alpha))\cong U(D(2,1;\alpha'))\) 把它们换到标准 Borel（[登记表](#/lean/item/d21-borel)）。\(F(4)\) 的 (ii)（单根 \(\tfrac12(\epsilon_1-\epsilon_2-\epsilon_3-\delta),\ \delta,\ \epsilon_2-\epsilon_3,\ \epsilon_3\)，八个奇正根 \(\tfrac12(\epsilon_1\pm\epsilon_2\pm\epsilon_3\pm\delta)\)）认证的是二分：超平面上恰好一维、\(\mathrm{Hom}=\mathbb C\)，超平面之外为零（[登记表](#/lean/item/f4-ii)）；显式向量（\(\mathfrak{sl}(2)\) 与 \(\mathfrak{so}(5)\) 的移位 Casimir 之积）也已认证：权是 \(\lambda-\beta\)，处处非零，超平面上张成（[登记表](#/lean/item/f4ii-formula)）。二分不成立的例子也已认证：\(D(2,1;\alpha)\) 单根全是奇根的那个 Borel、\(\beta=\epsilon_1+\epsilon_2+\epsilon_3\)，\(\lambda=0\) 在超平面上，\(M(0)\) 里有两个线性无关的权为 \(-\beta\) 的奇异向量（[登记表](#/lean/item/d21-mixed)）；对每个 \(\lambda\) 的完整答案（超平面之外为零，超平面上 \(\lambda\ne0,\beta\) 时一维，\(\lambda=0\) 与 \(\lambda=\beta\) 时恰好二维，\(\mathrm{Hom}\) 同样）也已认证（[登记表](#/lean/item/d21-mixed-all)）。
- **纸面的范围**：[下一章](#/borels)的其余结果（\(\mathfrak{gl}(m|n)\)、\(\mathfrak{sl}(m|n)\) 其余的每个 Borel，支撑是 A 型的根，奇反射，\(F(4)\) 第三个 Borel 的六个根，\(\mathfrak{sl}(n|n)\) 按根格分次的陈述与例外权的三类集合，两条支路的机制与 \(\mathfrak{osp}(2m|2n)\) 的一族失败，Kac 模的维数命题）；\(F(4)\) 标准 Borel 三个根上“\(v(\lambda)\) 是导数的倍数”这一句；\(G(3)\)、\(F(4)\) 的移位 Casimir 之积展开成链和（Lean 认证的是乘积的形式）。
- **计算的规模**：例外型的精确计算，\(D(2,1;\alpha)\) 取 7 个 \(\alpha\) 值，共 53201 个 (根, 权)；\(G(3)\) 13170 个；\(F(4)\) 的标准 Borel 60271 个，另两个 Borel 各 2923 个；没有发现反例。有几个奇单根的 Borel（\(\lambda\) 取符号参数，在超平面上分层）：\(\mathfrak{osp}\) 583 对，\(G(3)\) 28 对，\(F(4)\) 48 对，\(D(2,1;\alpha)\) 取 9 个 \(\alpha\) 值，见[下一章](#/borels)与[计算核对](#/computations)。另有一套独立的程序（SageMath，\(\lambda\) 取符号参数）：七个情形（\(D(2,1;\alpha)\) 的三个 Borel，\(G(3)\)，\(F(4)\) 的三个 Borel）的全部 43 个奇正根，对每个 \(\lambda\) 判定超平面上一维、之外为零；有公式的 35 个根上移位 Casimir 之积等于链和，并且等于 \(c\,v\)；运行时间共约 18 秒。见[公式演算](#/worked)。
- **同态的存在**（\(\beta\) 迷向、标准 Borel 时）本来已知：由 Šapovalov 元给出（见 [[conjecture-8]] 与“出处”）。非迷向的根，即 \(\mathfrak{osp}(2m+1|2n)\) 的 \(\delta_s\) 与 \(G(3)\) 的 \(\delta\)，已有文献给出奇异向量的存在与显式公式，那里没有确定 Hom 的维数是否为 1；那个公式与链和公式没有逐项比较。表里各型的内容是唯一性（对每个 \(\lambda\)，维数不超过 1）、超平面之外为零、显式公式和它的零点。
- **链和公式不是新公式**：它在 \(\mathfrak g_0\) 上的部分是经典的 Mickelsson–Zhelobenko 降算子公式（见 [[chain-formula]] 的“文献”一节）。
- **不能说论文的 Conjecture 8 已经完全证明**：标准 Borel 下它对每个 basic 型都已认证；对 \(\mathfrak{gl}(m|n)\) 的每个 Borel 它成立（纸面证明）。论文没有限定 Borel；按任意 Borel 来读，它的结论在 \(D(2,1;\alpha)\) 单根全是奇根的那个 Borel 上不成立（\(\lambda=0\) 与 \(\lambda=\beta\) 处恰好二维，已认证），在 \(\mathfrak{osp}(2m|2n)\) 的一族 Borel 上也不成立（纸面证明），在 \(\mathfrak{osp}\)、\(G(3)\)、\(F(4)\) 的另一些有几个奇单根的 Borel 上同样不成立（算出来的）。只有一个奇单根的 Borel 里，\(F(4)\) 的第三个有六个根是纸面证明，两个根有计算；其余的都已认证。
- **例外型的结果不当作新结果**：\(D(2,1;\alpha)\) 的唯一性，LLW 写明已有文献（见“出处”），现在的 Lean 证明是已知结果的形式化；\(G(3)\)、\(F(4)\) 的 Lean 证明给出唯一性、超平面之外为零与显式向量（同态的存在见上面“同态的存在”一条）；有文献在 2018 年写道，\(G(3)\) 与奇反射相应的奇异向量公式当时未知；之后关于 \(G(3)\) 的文献，以及 \(F(4)\) 的文献，没有做系统的检索。

## 出处

- LLW 2019：Theorem 1、Proposition 9、Conjecture 8、Example 10。
- 同态的存在（Šapovalov 元）：Musson 2017。
- 非迷向根的奇异向量的存在与公式：Sale 2017（arXiv:1710.09966）。
- \(D(2,1;\alpha)\) 的唯一性：Cheng–Wang 2017 的 Lemma 2.3（LLW 的说法）。
- \(G(3)\) 与奇反射相应的奇异向量公式当时未知：Cheng–Wang 2018（arXiv:1804.06951）引言第 1.5 小节。
- \(\mathfrak{psl}(2|2)\) 的一个既非标准也非反标准的 Borel 上 \(\mathrm{Hom}\) 二维（根空间二维）：Musson 2026 §4.9 末（arXiv:2607.29155）。两条支路与有几个奇单根的 Borel 的文献，见[下一章](#/borels)的“出处”。
- 分类：Kac 1977；核对用 Frappat–Sciarrino–Sorba 1996。
- 认证的条目：[形式化](#/lean)；纸面证明与计算核对：LeanProver 的证明稿与计算脚本（不在本站上）；例外型的符号计算在仓库的 `computations/exceptional/`，演算见[公式演算](#/worked)。
