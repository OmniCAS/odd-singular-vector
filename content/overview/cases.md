这里是 28 个 (代数, 根) 的奇异向量，逐项写出，来自[实验“奇异向量逐项写出”](#/exp/singular-vectors)：26 个 \(\beta=\delta_s+\epsilon_t\)，那里论文说公式不容易推广（[[conjecture-8]]、[[example-10]]；论文之外的 [[chain-formula]] 换了写法，不按 PBW 单项式写）；2 个 \(\beta=\delta_s-\epsilon_t\) 作对照，那里公式 (7) 已经给出答案（[[proposition-9|Proposition 9]]）。全部是**算出来的**（精确计算），不是证明。

## 记号

- 代数是 \(\mathfrak{osp}(M|2N)\)，生成元与 `Defs/OSP.lean` 相同，正根系是字典序的（distinguished Borel）。有 \(N\) 个 \(\delta_i\) 与 \(\lfloor M/2\rfloor\) 个 \(\epsilon_k\)。
- 权写成 \(\lambda=(a_N,\dots,a_1\mid b_1,\dots,b_{\lfloor M/2\rfloor})\)，\(a_i\) 对应 \(\delta_i\)，\(b_k\) 对应 \(\epsilon_k\)；内积 \((\delta_i,\delta_i)=-1\)，\((\epsilon_k,\epsilon_k)=1\)。\(\rho\) 用同样的写法。
- \(f_\gamma\) 是权为 \(-\gamma\) 的根向量，即对应的生成元。单项式按 PBW 次序写：偶的根向量在前（按高度），每个单项式恰有一个奇因子，写在最后。
- 超平面 \((\lambda+\rho,\beta)=0\) 解出 \(a_s\)；系数是其余坐标（“自由变量”）的多项式。
- 归一：单根向量的那个单项式（顶次唯一的单项式）系数为 1。
- “符号块”：第 \(d\) 次的对角块 \(\sigma_d\) 的列数、行数与秩（[方法](#/experiments)）。

## 三条结论

每个案例页列出三条，都是在多项式环上算出来的：

- **符号判据**：对每个 \(\lambda\)，权 \(\lambda-\beta\) 的奇异向量至多一维。
- **超平面上恰好一维**：对 \((\lambda+\rho,\beta)=0\) 的每个 \(\lambda\)，恰好一维。
- **对每个 \(\lambda\)**：一维当且仅当 \(\lambda\) 在超平面上，否则为零。

## 读系数

系数按因式分解写出，标出“一次因子之积”的项。\(\delta-\epsilon\) 的两个对照案例里全部是一次因子之积；\(\delta+\epsilon\) 里这种项的比例随 \(M\) 下降，例如 \(\mathfrak{osp}(6|2)\) 是 11/15，\(\mathfrak{osp}(8|2)\) 是 30/55。根向量 \(f_\beta\) 本身那一项（最后一项）的系数在这 28 个案例里都是一次因子之积，这是[猜测 C1](#/exp/fbeta-coefficient)说的那一项，它由 [[chain-formula]] 有纸面推导（没有写成 Lean）。项数超过 60 的案例只给摘要。
