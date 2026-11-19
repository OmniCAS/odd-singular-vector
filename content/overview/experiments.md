这一页收录 LeanProver 用 SageMath 做的六个实验：把 Conjecture 8 的 \(\delta_s+\epsilon_t\) 推到 50 个代数，重算公式 (7) 与 Example 10，写出 28 个案例的奇异向量，观察到奇异向量分解成 \(\mathfrak{gl}\) 部分与 \(\mathfrak{osp}(M|2)\) 部分，以及一个关于 \(f_\beta\) 那一项系数的猜测 C1。全部是**算出来的**：有理数与 \(\mathbb Q\) 上多项式的精确运算，不是 Lean 证明，也没有经过 comparator；C1 是**猜测**。另外两种状态（已证并认证、只有陈述）见[形式化总览](#/lean)；本站原来的计算核对见[计算](#/computations)。

## 数据从哪里来

数据由仓库 `OmniCAS/SingularVector.sage` 的 2026 年重写版生成；用的是哪个分支、哪个提交，写在下面“全部实验”的开头。这个仓库原来是 2022 年的一套 SageMath 工具，重写后的引擎按 Lean 形式化的约定建代数：\(\mathfrak{osp}(M|2N)\) 的生成元与 `Defs/OSP.lean` 相同，\(\mathfrak{gl}(m|n)\) 与 `Defs/GL.lean` 相同，所以算出的数据可以直接对照 Lean 的陈述。每个实验写一份 `data/experiments/<id>.json`（问题、方法、规模、结论、复现命令、逐例结果），逐例的奇异向量写在 `data/cases/<id>.json`。本站用 `scripts/sync-sage.mjs` 把它们原样复制到 `content/sage/`，只加中英文的说明与链接。

## 怎么复现

在那个仓库的根目录：

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r requirements.txt
.venv/bin/python tests/test_small.py
.venv/bin/python experiments/conjecture8.py --all
```

`requirements.txt` 钉住 passagemath 10.8.14 的 `passagemath-singular` 与 `passagemath-repl`（SageMath 10.8 的模块化二进制发行版，带 Singular、FLINT、PARI）。每个实验的命令写在它的页面上，命令里的 `python` 指这个环境的 Python。

**不要**把 `passagemath-symbolics` 装进跑实验的同一个环境：在 macOS arm64 上观察到，装了它以后 9 个变量的多项式环上的运算（例如 \(\mathfrak{osp}(6|12)\)、\(\mathfrak{osp}(8|10)\)、\(\mathfrak{osp}(10|8)\) 的完整结论）会在 libsingular 里崩溃，卸掉之后同样的计算正常。与 2022 年旧工具的比对（本页最后）需要它，要另建一个环境。

## 方法

固定 \(\mathfrak g\) 与 \(\beta\)。\(M(\lambda)=U(\mathfrak n^-)v_\lambda^+\) 取 PBW 基：偶的负根向量在前、按高度排，然后是一个奇的负根向量。“单根向量零化”在权 \(\lambda-\beta\) 上是线性方程组 \(D(\lambda)z=0\)，\(D(\lambda)\) 对 \(\lambda\) 是仿射的。按 PBW 次数分块，\(D\) 是块上三角的，对角块 \(\sigma_d\) 与 \(\lambda\) 无关，就是[[symbol-criterion|符号判据]]里的超导子 \(D_e\)。

1. **至多一维，对每个 \(\lambda\)**：顶次以下的 \(\sigma_d\) 都是单射，顶次只有一个单项式（单根向量之积）。这是 \(\mathbb Q\) 上的秩计算，与 \(\lambda\) 无关。
2. **存在，对超平面上每个 \(\lambda\)**：在超平面坐标的多项式环上，从顶次往下逐次解 \(\sigma_dz_d=-\sum_{d'>d}D_{d,d'}(\lambda)z_{d'}\)，只对常数块 \(\sigma_d\) 求逆，取顶次单项式的系数为 1；每一步检查这一次数的方程全部恒为零。没有剩下的方程，所以解是处处非零的多项式向量。1 与 2 合起来：超平面上每个 \(\lambda\) 恰好一维；秩在域扩张下不变，所以对任何特征零的域都对。
3. **对每个 \(\lambda\) 的完整结论**：只用偶单根重做 1 与 2，这次在整个 \(\mathbb Q[\lambda]\) 上解，得到对每个 \(\lambda\) 唯一的、只被偶单根零化的向量 \(v_0(\lambda)\)。把奇单根向量 \(e\) 作用上去，检查 \(e\cdot v_0(\lambda)=(\lambda+\rho,\beta)\,u(\lambda)\)，并且 \(u\) 有一个坐标是非零常数，所以 \(u(\lambda)\) 处处不为零。于是 \(\lambda\) 不在超平面上时没有奇异向量，在超平面上恰好一维。
4. **点上的核对**：在随机有理点上直接组装数值矩阵（不经过符号的 \(\lambda\)），检查解被单根向量零化、不为零、零化度为 1；超平面外的点（明确排除 \((\lambda+\rho,\beta)=0\) 的）零化度为 0。

## 怎么读结果

每个实验标一种结果：

- **算出来的**（数据里的 `confirmed`）：在“规模”所写的范围内由精确计算得到。范围外的情形不能据此下结论；程序没有经过验证，所以这不是证明。
- **猜测**（`evidence`）：由数据猜出的公式，在所列情形上算出来成立。目前只有 [C1](#/exp/fbeta-coefficient)；它后来由 [[chain-formula]] 得到纸面推导，没有写成 Lean。

“对每个 \(\lambda\)”与“超平面上每个 \(\lambda\)”的结论来自多项式环上的计算，对无穷多个权成立；标“随机点”的只对所取的点成立。每个实验页写明是哪一种。
