这一页把公式代入小例子，逐步写成 \(W(\lambda)=\dots=c\,v\)，再和直接解方程组得到的奇异向量对比：\(\mathfrak{osp}\) 的六个例子代入 [[chain-formula]]；例外型 \(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 的五个例子代入移位 Casimir 元之积；另有一张表，列出例外型七个 Borel 的全部 43 个奇正根。这里全部是**算出来的**（\(\mathbb Q\)、\(\mathbb Q(\alpha)\) 与 \(\mathbb Q[\lambda]\) 上的精确运算），不是证明，也不是 Lean；一般的结论哪些在 Lean 里认证过，每个例子的页面末尾写明了，证明与认证见 [[chain-formula]]、[[conjecture-8]] 与[各型的现状](#/classification)。

## 两边怎么算：osp

- **公式一侧**（纯 Python，不用 Sage）：按 Lean 的可信定义 `Defs/OSPChain.lean` 里的 `chainO` 逐个枚举子集 \((I,J)\)。一次式 \(A(x)\)、\(B(k)\) 照 Lean 的写法代入，字母 \(F(x,y)\) 按 `FO` 写成生成元；生成元的矩阵取自 `Defs/OSP.lean`。每条链的乘积在 \(U(\mathfrak n^-)\) 里重排成 PBW 正规形式（字母都是负根向量，重排与 \(\lambda\) 无关），系数是 \(\lambda\) 的全部坐标的多项式。另在两个随机有理权上核对：这样写出的 \(W\) 等于逐字转写的 `chainO`，并且被每个正生成元零化。D 型的 \(\delta_s+\epsilon_t\) 还按 `Defs/OSPChainDeriv.lean` 的 `dchainO` 写出沿 \(\beta\) 的导数 \(\partial_\beta W\)。
- **直接求解一侧**（SageMath，passagemath 10.8.14，[SingularVector.sage](#/experiments) 的重写版）：从矩阵自己算括号、自己建 Verma 模；超平面由它自己算的 \(\rho\) 从 \(2(\lambda+\rho,\beta)=(\beta,\beta)\) 解出。在权空间 \(M(\lambda)_{\lambda-\beta}\) 上解“每个单根向量作用为零”的方程组：\(\lambda\) 在超平面上取符号参数时按 PBW 次数自上而下精确解出，并归一化成 \([v:m_0]=1\)；另取一个具体的整权，求有理矩阵的核。
- 两边共用的只有 `Defs/OSP.lean` 的生成元矩阵，也就是要比较的对象的定义本身。两边的 PBW 基逐个根向量核对过是同一组，超平面方程两边各自得出、一致。
- **PBW 次序**：偶的根向量在前，同奇偶的按高度、再按权；所以奇字母总在最右。\(m_0\) 是单根向量之积的那个单项式，\(c_0=[W:m_0]\) 是 \(W\) 在它上面的系数。
- **记号**：\(\lambda=(a_N,\dots,a_1\mid b_1,\dots,b_M)\)，\(a_i=\lambda(h_{\delta_i})\)，\(b_k=\lambda(h_{\epsilon_k})\)；\(\bar x\) 是与 \(x\) 权相反的基向量，\(0\) 是 \(\mathfrak{osp}(2M+1|2N)\) 的零权基向量；\(f_\gamma\) 是权为 \(-\gamma\) 的生成元；\([x,y]\) 是超括号。

## 两边怎么算：例外型

- **代数**：\(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) 的括号表照 Lean 的可信定义 `Defs/D21.lean`、`Defs/G3.lean`、`Defs/F4.lean` 转写（程序不读 Lean 文件；\(G(3)\)、\(F(4)\) 用 `Defs/OSP.lean` 里 \(\mathfrak{so}(7)\) 的矩阵），基、记号、Cartan 基与权的坐标都和 Lean 相同。括号照 Lean 的关系计算：矩阵的交换子、在奇部分上的作用，奇奇括号由迹条件解出，没有手打结构常数。核对过：所有基元三元组上的超 Jacobi 恒等式（改一个结构常数就有 85 处不成立，所以这个核对不是空的）；偶的超对称不变型只有一条线，与 Lean 的型成比例；Lean 里有的 Borel，\(\rho\) 与正根与 Lean 的一致。
- **七个情形**：\(D(2,1;\alpha)\) 的三个只有一个奇单根的 Borel（标准的一个，以及把 \(\epsilon_1,\epsilon_2,\epsilon_3\) 轮换得到的两个）；\(G(3)\) 的标准 Borel；\(F(4)\) 的三个只有一个奇单根的 Borel (i)、(ii)、(iii)。奇正根共 \(4\cdot3+7+8\cdot3=43\) 个。\(D(2,1;\alpha)\) 在 \(\mathbb Q(\alpha)\) 上算，\(\alpha\) 是未定元；系数都是 \(\alpha\) 的多项式，结论对每个 \(\alpha\ne-1\) 成立。
- **直接求解**：PBW 基里偶字母在前，\(\mathfrak g_{-1}\) 的字母在最后。对 \(\mathfrak g_0\) 的单根向量写出方程组，\(\lambda\) 取符号参数：符号判据给出每个 \(\lambda\) 上解至多一维；从最高次数往下用常数主元消去，得到系数是 \(\lambda\) 的多项式、\([v:m_0]=1\) 的 \(v(\lambda)\)。再算 \(e_*v=h(\lambda)\,u(\lambda)\)，\(h=2(\lambda+\rho,\beta)-(\beta,\beta)\)，\(u\) 有非零的常数坐标；因为 \(\mathfrak n^+\) 由单根向量生成，所以对**每个** \(\lambda\)，超平面上奇异向量恰好是 \(\mathbb C\,v\)，超平面之外为零。另在超平面上、外各取一个整权求有理矩阵的核，作为核对。
- **公式**：取 \([\mathfrak g_0,\mathfrak g_0]\) 的单理想 \(\mathfrak s_i\)，\(\Omega_i\) 是它对 \(\mathfrak g_{-1}\) 上迹型的 Casimir 元，\(c_i(\mu)\) 是 \(\Omega_i\) 在最高权向量上的值。在 \(M(\lambda)\) 里算出 \(W=\prod_i\prod_{\mu\in U_i(-\beta),\,\mu\ne-\beta}\big(\Omega_i-c_i(\lambda+\mu)\big)f_\beta v_\lambda\)，再与链和（两个单理想时是链对之和）逐项比较。链和在 \(\mathfrak g_0\) 上就是经典的 Mickelsson–Zhelobenko 降算子公式，这里用于 \(\mathfrak g_{-1}\)，不是新公式（见 [[chain-formula]] 的“文献”一节）。
- **\(F(4)\) (iii)**：分次深度 4，纸面证明的方法不适用，也没有公式，只做直接求解。次数为 1 的六个根同上。次数为 3 的两个根没有 \(m_0\)（奇单根要出现三次），符号判据不适用，改为直接判定每个 \(\lambda\) 上的秩：超平面上某些 \(n-1\) 阶子式生成单位理想（Gröbner 基是 \(\{1\}\)），所以秩处处是 \(n-1\)；超平面之外，用到的 \(n\) 阶子式都是 \(h\cdot q\)，这些 \(q\) 生成单位理想，所以秩是 \(n\)。结果：八个根全部对每个 \(\lambda\) 在超平面上一维、之外为零。这是计算，不是证明。
- **归一化**：\(\Omega_i\) 取 \(\mathfrak g_{-1}\) 上的迹型，根向量取 Lean 的基向量，所以表里的 \(c\)、\(K\) 与纸面证明里的值差非零常数倍；检验的命题（\(c\) 是非零常数；\(c\) 是 \((\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)\) 的倍数；导数的公式）与归一化无关。
- **程序**：SageMath（passagemath 10.8.14）精确运算，\(\lambda\) 取符号参数；与以前的例外型计算（Python，逐个取权）是两套独立的程序，与 Lean 证明也无关，共用的只是对 Lean 可信定义的转写。

## “一致”是什么意思

\(\mathfrak{osp}\)：在超平面上，\(W(\lambda)\) 的每个 PBW 坐标都等于 \(c_0(\lambda)\) 乘 \(v_{\mathrm{Sage}}\) 的同一坐标，作为 \(\lambda\) 的多项式恒等。另在一个具体的整权上，方程组的解是一维的，\(W(\lambda)\) 是解向量的 \(c_0(\lambda)\) 倍；把这个权移出超平面一点，解空间是零。六个例子都一致，没有发现不一致。

例外型：Casimir 乘积等于链和，\(W\) 的每个 PBW 坐标等于 \(c\) 乘 \(v\) 的同一坐标，都是对每个 \(\lambda\) 的多项式恒等式（不只在超平面上）。\(c\) 在 \(D(2,1;\alpha)\)、\(G(3)\)、\(F(4)\) (ii) 的每个根上，以及 \(F(4)\) (i) 的五个根上，是非零常数，所以那里 \(W\) 处处不为零；\(F(4)\) (i) 的另三个根上 \(c=K\,(\lambda+\rho_{\mathfrak{so}(7)},\bar\beta)\)（\(\bar\beta\) 是 \(\beta\) 在 \(\mathfrak{so}(7)\) 的 Cartan 子代数上的限制），在 \(c=0\) 上 \(W=0\)，而沿 \(\beta\) 的导数 \(\partial_\beta W=K(\bar\beta,\bar\beta)\,v\) 张成奇异向量。43 个根全部一致，与纸面证明没有发现不一致。

## 怎么复现

数据在仓库的 `content/worked/`（字段说明见那里的 `README.md`），由项目目录 `projects/11-17-odd-singular-vector-formalization/` 里的三个脚本生成，不在本仓库里：

```bash
python3 scripts/worked/chain_side.py
playground/sage-venv/bin/python scripts/worked/sage_side.py
python3 scripts/worked/render.py
```

例外型的数据在仓库的 `computations/exceptional/site/`（字段说明见那里的 `README.md`），由仓库里的脚本生成，在 `computations/exceptional/` 下运行（SageMath 作为库：passagemath 10.8.14，Python 3.12；环境的建法见 `computations/exceptional/README.md`）：

```bash
.venv/bin/python run.py
.venv/bin/python f4iii_locus.py
.venv/bin/python worked.py
```

在 macOS arm64 上三步分别约 5.5、7.8、4.9 秒，共约 18 秒，内存都不超过 200 MB。

## 没有做的

- \(\epsilon\) 在前的 Borel（例如 \(\mathfrak{osp}(2|4)\) 的 \(\epsilon_1+\delta_1\)）没有做演算；它的一般结论已在 Lean 里认证。
- 例外型的演算与全表都是计算。Lean 里认证的是：\(D(2,1;\alpha)\) 的三个 Borel、\(G(3)\) 与 \(F(4)\) 的标准 Borel，连同移位 Casimir 之积给出的显式向量（包括 \(F(4)\) 三个根上为零处用的 \(v(\lambda)\)），以及 \(F(4)\) (ii) 的二分与显式向量。Casimir 乘积展开成链和，以及“\(v(\lambda)\) 是那三个根上导数的倍数”，只有纸面证明；\(F(4)\) (iii) 只有计算。见[各型的现状](#/classification)。
- 例外型：这里没有算有几个奇单根的 Borel（另一组计算见[第 10 章](#/borels)）；纸面证明里关于 \(\mathfrak g_{-1}\) 中被 \(Y\) 的中心化子零化的向量的那条引理，以及只用 \(\mathfrak g_0\) 的一个 Casimir 元的那条注记，没有在这里检验。具体的整权每个根只取超平面上、外各一个；“对每个 \(\lambda\)”的结论来自符号计算，不来自这些点。
- 非迷向根只做了 \(\mathfrak{osp}(3|2)\) 的 \(\delta_1\)；\(\mathfrak{osp}(1|4)\) 没有做（SageMath 一侧的程序要求 \(M\ge1\)）。\(M=0\) 的一般结论已在 Lean 里认证：`chain_zero_unique_all` {{lean:chain_zero_unique_all}}、`hom_delta_all` {{lean:hom_delta_all}}。
- \(\mathfrak{osp}\) 的方程组只在“超平面上的符号参数”和一个具体的权上解；“离开超平面解空间为零”只在一个点上核对。
- 重排成 PBW 正规形式只列出合并后的结果，以及字母里次序颠倒的每一对的超括号，没有逐步写出。
- 附带的观察（不是这里的例子）：\(\delta_s-\epsilon_t\) 在 \(N+M\le5\) 的 48 个 (代数, 根) 里，对**每个** \(\lambda\) 都有 \(W(\lambda)=S_{-\beta}(\lambda)v_\lambda\)，PBW 坐标逐个相等。两者作为链的和并不逐项相同；这只是算出来的观察，没有证明，也没有找逐项的对应。
