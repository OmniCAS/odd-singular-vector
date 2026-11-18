## 内容

固定 \(\mathfrak g=\mathfrak{osp}(M|2n)\) 与一个 isotropic 奇正根 \(\beta\)。“单根向量零化”在 PBW 基下是线性方程组 \(D(\lambda)z=0\)，矩阵 \(D(\lambda)\) 对 \(\lambda\) 是仿射线性的。在 atypical 超平面的坐标环 \(\mathbb Q[\lambda]\) 上做消元，只用**非零常数**作主元（不够时，对行做有理系数的线性组合凑出常数）。如果消到只剩一列、没有剩余的方程，那么在超平面上的**每一个**权（任何特征零的域上），解空间都恰好一维，并且解可以取成 \(\lambda\) 的多项式。

## 证据与范围

下面 13 个代数的全部 isotropic 奇正根都消到了只剩一列：

| 代数 | isotropic 奇正根的个数 | 最大的权空间维数（根） |
| --- | --- | --- |
| \(\mathfrak{osp}(2|2)\)、\(\mathfrak{osp}(3|2)\)、\(\mathfrak{osp}(4|2)\) | 2、2、4 | 1、3、4 |
| \(\mathfrak{osp}(5|2)\)、\(\mathfrak{osp}(6|2)\)、\(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(8|2)\) | 4、6、6、8 | 11、15、40、55（\(\delta_1+\epsilon_1\)） |
| \(\mathfrak{osp}(2|4)\)、\(\mathfrak{osp}(3|4)\)、\(\mathfrak{osp}(4|4)\)、\(\mathfrak{osp}(5|4)\)、\(\mathfrak{osp}(6|4)\) | 4、4、8、8、12 | 2、6、8、22、30（\(\delta_2+\epsilon_1\)） |
| \(\mathfrak{osp}(4|6)\) | 12 | 16（\(\delta_3+\epsilon_1\)） |

共 80 个 (代数, 根)，其中 \(\delta+\epsilon\) 型 40 个。Example 10（\(\mathfrak{osp}(6|2)\)，\(\delta_1+\epsilon_1\)）是其中之一：论文只说“直接计算表明唯一”，这里得到的是对超平面上所有 \(\lambda\) 的唯一。\(\mathfrak{osp}(7|2)\)、\(\mathfrak{osp}(8|2)\) 的 \(\delta_1+\epsilon_1\) 只用常数主元时剩 2、3 列，需要用行的线性组合凑出常数主元；其余情形常数主元就够。

## 常见误区

- 对表中的情形，这是精确的符号计算，不是抽样；但程序本身没有经过验证，也不是 Lean 证明，所以本站把它列为“算出来的”。
- 只覆盖表中的代数。对一般的 \(\mathfrak{osp}(M|2n)\)（标准 Borel），Conjecture 8 后来在 Lean 里证明并认证了（[[conjecture-8]]）；这里的计算在那之前，现在是对照。
- 之后的 SageMath 实验换了方法（按 PBW 次数分块、只对与 \(\lambda\) 无关的块求逆），把 \(\delta_s+\epsilon_t\) 推到 50 个代数、401 个情形，并对每个 \(\lambda\) 给出完整的结论（[实验](#/exp/conjecture-8)，也是算出来的）。

## 在论文中的作用

在 Lean 证明之前，为 Conjecture 8 在 \(\mathfrak{osp}\) 型提供证据，包括论文说没有闭公式的 \(\delta_s+\epsilon_t\) 型。

## 出处

- LeanProver 计算：`explore_conjecture.py`（研究目录，不在本仓库）。
