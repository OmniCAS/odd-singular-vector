这一页把 [[chain-formula]] 代入六个小例子，逐步写成 \(W(\lambda)=\dots=c_0\,v\)，再和 SageMath 直接解方程组得到的奇异向量 \(v_{\mathrm{Sage}}\) 对比。这里全部是**算出来的**演示（\(\mathbb Q\) 与 \(\mathbb Q[\lambda]\) 上的精确运算），不是证明；一般的结论哪些在 Lean 里认证过，每个例子的页面末尾列了 Lean 目标的名字，证明与认证见 [[chain-formula]] 与 [[conjecture-8]]。

## 两边怎么算

- **公式一侧**（纯 Python，不用 Sage）：按 Lean 的可信定义 `Defs/OSPChain.lean` 里的 `chainO` 逐个枚举子集 \((I,J)\)。一次式 \(A(x)\)、\(B(k)\) 照 Lean 的写法代入，字母 \(F(x,y)\) 按 `FO` 写成生成元；生成元的矩阵取自 `Defs/OSP.lean`。每条链的乘积在 \(U(\mathfrak n^-)\) 里重排成 PBW 正规形式（字母都是负根向量，重排与 \(\lambda\) 无关），系数是 \(\lambda\) 的全部坐标的多项式。另在两个随机有理权上核对：这样写出的 \(W\) 等于逐字转写的 `chainO`，并且被每个正生成元零化。D 型的 \(\delta_s+\epsilon_t\) 还按 `Defs/OSPChainDeriv.lean` 的 `dchainO` 写出沿 \(\beta\) 的导数 \(\partial_\beta W\)。
- **直接求解一侧**（SageMath，passagemath 10.8.14，[SingularVector.sage](#/experiments) 的重写版）：从矩阵自己算括号、自己建 Verma 模；超平面由它自己算的 \(\rho\) 从 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 解出。在权空间 \(M(\lambda)_{\lambda-\beta}\) 上解“每个单根向量作用为零”的方程组：\(\lambda\) 在超平面上取符号参数时按 PBW 次数自上而下精确解出，并归一化成 \([v:m_0]=1\)；另取一个具体的整权，求有理矩阵的核。
- 两边共用的只有 `Defs/OSP.lean` 的生成元矩阵，也就是要比较的对象的定义本身。两边的 PBW 基逐个根向量核对过是同一组，超平面方程两边各自得出、一致。
- **PBW 次序**：偶的根向量在前，同奇偶的按高度、再按权；所以奇字母总在最右。\(m_0\) 是单根向量之积的那个单项式，\(c_0=[W:m_0]\) 是 \(W\) 在它上面的系数。
- **记号**：\(\lambda=(a_N,\dots,a_1\mid b_1,\dots,b_M)\)，\(a_i=\lambda(h_{\delta_i})\)，\(b_k=\lambda(h_{\epsilon_k})\)；\(\bar x\) 是与 \(x\) 权相反的基向量，\(0\) 是 \(\mathfrak{osp}(2M+1|2N)\) 的零权基向量；\(f_\gamma\) 是权为 \(-\gamma\) 的生成元；\([x,y]\) 是超括号。

## “一致”是什么意思

在超平面上，\(W(\lambda)\) 的每个 PBW 坐标都等于 \(c_0(\lambda)\) 乘 \(v_{\mathrm{Sage}}\) 的同一坐标，作为 \(\lambda\) 的多项式恒等。另在一个具体的整权上，方程组的解是一维的，\(W(\lambda)\) 是解向量的 \(c_0(\lambda)\) 倍；把这个权移出超平面一点，解空间是零。六个例子都一致，没有发现不一致。

## 怎么复现

数据在仓库的 `content/worked/`（字段说明见那里的 `README.md`），由项目目录 `projects/11-17-odd-singular-vector-formalization/` 里的三个脚本生成，不在本仓库里：

```bash
python3 scripts/worked/chain_side.py
playground/sage-venv/bin/python scripts/worked/sage_side.py
python3 scripts/worked/render.py
```

## 没有做的

- \(\epsilon\) 在前的 Borel（例如 \(\mathfrak{osp}(2|4)\) 的 \(\epsilon_1+\delta_1\)）与例外型（例如 \(G(3)\) 的 Casimir 乘积公式）没有做演算。前者的一般结论已在 Lean 里认证；后者里 \(D(2,1;\alpha)\) 已在 Lean 里认证，\(G(3)\) 的 \(\mathrm{Hom}=\mathbb C\) 已认证、Casimir 乘积公式只有纸面证明，\(F(4)\) 只有纸面证明，见[各型的现状](#/classification)。
- 非迷向根只做了 \(\mathfrak{osp}(3|2)\) 的 \(\delta_1\)；\(\mathfrak{osp}(1|4)\) 没有做（SageMath 一侧的程序要求 \(M\ge1\)）。\(M=0\) 的一般结论已在 Lean 里认证：`chain_zero_unique_all` {{lean:chain_zero_unique_all}}、`hom_delta_all` {{lean:hom_delta_all}}。
- 方程组只在“超平面上的符号参数”和一个具体的权上解；“离开超平面解空间为零”只在一个点上核对。
- 重排成 PBW 正规形式只列出合并后的结果，以及字母里次序颠倒的每一对的超括号，没有逐步写出。
- 附带的观察（不是这里的例子）：\(\delta_s-\epsilon_t\) 在 \(N+M\le5\) 的 48 个 (代数, 根) 里，对**每个** \(\lambda\) 都有 \(W(\lambda)=S_{-\beta}(\lambda)v_\lambda\)，PBW 坐标逐个相等。两者作为链的和并不逐项相同；这只是算出来的观察，没有证明，也没有找逐项的对应。
