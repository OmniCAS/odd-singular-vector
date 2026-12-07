这一页写给不读 Lean 的数学家：Theorem 1 在 Lean 里是怎样陈述的，Lean 的位置记号怎样对应论文的指标，怎样把一条陈述读成通常的数学语言，以及哪些部分需要人来读和信任。例子是已经认证的 `primitive_S_smul_hwv`，出自 `lean/Challenge/Singular.lean`；可信定义都在 `lean/OddSingularVector/Defs/GL.lean`（约 170 行）。

## 主命题

```lean
theorem OddSingularVector.primitive_S_smul_hwv {m n : ℕ} (p q : Idx m n)
    (hp : (p : ℕ) < m) (hq : m ≤ (q : ℕ))
    (lam : Idx m n → ℂ) (hlam : Atypical lam p q) :
    IsPrimitive ℂ m n (S lam p q • hwv lam)
```

**用数学语言读。** 设 \(m,n\) 是自然数，\(p<m\le q\) 是两个位置，即 \(\beta=\delta_s-\epsilon_t\) 的两端，\(s=m-p\)，\(t=q-m+1\)。设 \(\lambda\) 是 \(\mathfrak{gl}(m|n)\) 的权，并且是 \(\beta\)-atypical 的。那么在 Verma 模 \(M(\lambda)\) 里，对所有 \(i<j\)，

\[
E_{ij}\cdot S_{-\beta}v_\lambda^+=0 .
\]

这条陈述现在的状态：{{lean:primitive_S_smul_hwv}}。它不说 \(S_{-\beta}v_\lambda^+\ne0\)：非零是另一条陈述 `theorem_1_singular`（见下文）。

## 位置记号与论文记号

Lean 用位置 \(0,1,\dots,m+n-1\) 代替论文的指标集 \(I=\{\bar m<\dots<\bar1<1<\dots<n\}\)。换算是出错的高发处，所以仓库里的检验脚本把两套写法各实现一遍并逐个对照。

| 论文 | Lean | 换算 |
| --- | --- | --- |
| 指标 \(\bar i\)（偶） | 位置 \(m-i\) | \(\bar m\mapsto0\)，\(\bar1\mapsto m-1\) |
| 指标 \(j\)（奇） | 位置 \(m+j-1\) | \(1\mapsto m\)，\(n\mapsto m+n-1\) |
| 全序 \(\bar m<\dots<\bar1<1<\dots<n\) | `Fin (m + n)` 的序 | 前 \(m\) 个位置为偶 |
| \(\mathfrak n^+\) | \(E_{pq}\)，\(p<q\) | 同一个条件 |
| 权 \(\lambda=(a_m,\dots,a_1\mid b_1,\dots,b_n)\) | `lam : Idx m n → ℂ` | \(a_i\) = `lam (m - i)`，\(b_j\) = `lam (m + j - 1)` |
| \(\beta=\delta_s-\epsilon_t\) | 一对位置 `p q`，\(p<m\le q\) | \(p=m-s\)，\(q=m+t-1\) |
| (2)：\(a_s+b_t+s-t=0\) | `Atypical lam p q` | \(\lambda_p+\lambda_q+(m-p)-(q-m+1)=0\) |
| \(\lambda-\beta\) | `shift lam p q` | 在 \(p\) 处减 1，在 \(q\) 处加 1 |
| (3)：\(c_{\overline{s-k}}=a_s-a_{s-k}+k-1\) | `cCoeff lam p q r`，\(r<m\) | \(\lambda_p-\lambda_r+(r-p-1)\)，\(r=p+k\) |
| (4)：\(c_{t-k}=b_t-b_{t-k}-k\) | `cCoeff lam p q r`，\(r\ge m\) | \(\lambda_q-\lambda_r-(q-r)\)，\(r=q-k\) |
| (5)：\(J\subseteq(\bar s,t)\) | `J ⊆ Finset.Ioo p q` | 开区间里的位置 |
| \(E_J=E_{t,j_p}\cdots E_{j_1,\bar s}\) | `EJ K p q J` | 沿降序表 \(q,j_p,\dots,j_1,p\) 相乘 |
| (6)(7)：\(d_J\)、\(S_{-\beta}\) | `dJ`、`S` | 对 `(Finset.Ioo p q).powerset` 求和 |

## 逐项对照

- `{m n : ℕ}`：自然数 \(m,n\)，即 \(\mathfrak{gl}(m|n)\)。花括号表示它们可以从后面的参数推出来。
- `(p q : Idx m n)`：两个位置。`Idx m n` 是 `Fin (m + n)`，即 \(\{0,\dots,m+n-1\}\)。
- `(hp : (p : ℕ) < m)`、`(hq : m ≤ (q : ℕ))`：两条假设，名字是 `hp`、`hq`。`(p : ℕ)` 只是把位置看成自然数。它们说 \(p\) 是偶的位置、\(q\) 是奇的位置，所以 \(\beta=\delta_s-\epsilon_t\) 是奇正根。
- `(lam : Idx m n → ℂ)`：权 \(\lambda\)，即位置上的复值函数，`lam p` \(=\lambda(E_{pp})\)。
- `(hlam : Atypical lam p q)`：\(\lambda\) 是 \(\beta\)-atypical 的，即式 (2)。
- `hwv lam`：Verma 模 `Verma lam` 的最高权向量 \(v_\lambda^+\)，即 \(1\) 的类。`Verma lam` 定义为 \(U(\mathfrak{gl}(m|n))\) 模去由 \(E_{ij}\)（\(i<j\)）与 \(E_{ii}-\lambda_i\) 生成的左理想。
- `S lam p q`：\(U(\mathfrak{gl}(m|n))\) 的元素 \(S_{-\beta}\)，即式 (7)。
- `•`：模的作用，`S lam p q • hwv lam` 就是 \(S_{-\beta}v_\lambda^+\)。
- `IsPrimitive ℂ m n w`：对所有 \(i<j\)，\(E_{ij}\cdot w=0\)。它不要求 \(w\ne0\)；要求非零的是 `IsSingular`。

## 一个算例

\(\mathfrak{gl}(2|1)\)，\(\beta=\delta_2-\epsilon_1\)：\(m=2\)，\(n=1\)；位置 \(0,1,2\) 依次是 \(\bar2,\bar1,1\)；\(s=2\) 给出 \(p=0\)，\(t=1\) 给出 \(q=2\)。`Finset.Ioo 0 2` \(=\{1\}\)，它的子集是 \(\varnothing\) 与 \(\{1\}\)：

- \(J=\{1\}\)：`EJ` 沿 \([2,1,0]\) 相乘，得 \(E_{21}E_{10}=E_{1\bar1}E_{\bar1\bar2}\)；`dJ` 是空积 \(1\)。
- \(J=\varnothing\)：`EJ` 沿 \([2,0]\)，得 \(E_{20}=E_{1\bar2}\)；`dJ` 是 `cCoeff lam 0 2 1` \(=\lambda_0-\lambda_1+(1-0-1)=a_2-a_1\)。

所以 `S lam 0 2` \(=E_{1\bar1}E_{\bar1\bar2}+(a_2-a_1)E_{1\bar2}\)，正是论文 Example 2 的第一个式子。`Atypical lam 0 2` 是 \(\lambda_0+\lambda_2+(2-0)-(2-2+1)=a_2+b_1+1=0\)，也与论文一致。

## 其余五个陈述

- `hasWeight_S_smul_hwv` {{lean:hasWeight_S_smul_hwv}}：结论 `HasWeight ℂ (shift lam p q) (S lam p q • hwv lam)`，即对所有 \(i\)，\(E_{ii}\cdot S_{-\beta}v_\lambda^+=(\lambda-\beta)_i\,S_{-\beta}v_\lambda^+\)。它不需要 atypical 的假设。
- `hwv_ne_zero` {{lean:hwv_ne_zero}}：`hwv lam ≠ 0`。从商的定义看不出 \(M(\lambda)\ne0\)，所以这也要证。
- `theorem_1_singular` {{lean:theorem_1_singular}}：`IsSingular ℂ m n (S lam p q • hwv lam) ∧ HasWeight …`，即向量非零、被 \(\mathfrak n^+\) 零化、权为 \(\lambda-\beta\)。
- `theorem_1_unique` {{lean:theorem_1_unique}}：若 `w : Verma lam` 被 \(\mathfrak n^+\) 零化且权为 \(\lambda-\beta\)，则存在 \(c\in\mathbb C\) 使 \(w=c\cdot S_{-\beta}v_\lambda^+\)。`algebraMap ℂ (U ℂ m n) c • x` 就是 \(c\,x\)。
- `theorem_1_hom` {{lean:theorem_1_hom}}：存在非零的 \(U\)-模同态 `f : Verma (shift lam p q) →ₗ[U ℂ m n] Verma lam`，并且任何这样的同态 `g` 都是 `f` 的标量倍，即式 (1)。

每条旁边的标记是它现在的状态，取自形式化清单。“非零”要 Verma 模的一个具体模型（[[super-pbw|超 PBW 定理]]的“线性无关”一半）；“唯一”与 Hom 还要知道 \(M(\lambda)\) 由有序单项式张成（“张成”一半）。形式化里这两半分别是[模型](#/lean/item/model)与[张成与权](#/lean/item/span)两个条目。

## 通用的读法

1. 格式是 `theorem 名字 (对象与假设) : 结论`。最后一个冒号之前是“设……”，之后是“则……”。
2. `x : X` 读作 \(x\in X\)；`h : P`（`P` 是命题）读作“假设 \(P\) 成立”，`h` 是这条假设的名字。
3. 圆括号是明确给出的对象或假设，花括号是能从上下文推出的对象，方括号是“结构”类的假设。在数学上它们没有区别。
4. 前缀 `OddSingularVector.` 只是命名空间。`ℂ` 出现在 `IsPrimitive ℂ m n` 里，是因为这些谓词对任意域都有定义。

## 需要人来读和信任的部分

陈述文件（`lean/Challenge/`）里证明的位置写的是 `sorry`，即“此处不给证明”；证明在 `lean/Solution/` 里同名的文件中。comparator 核对三件事：两边的陈述完全相同；证明通过 Lean 内核的检查；只用到三条标准公理（`propext`、`Quot.sound`、`Classical.choice`，即通常的经典数学）。现在共 36 个配置、159 条。检查的经过（在构建服务器上）：2026-12-06，除 `d21-mixed` 外的 34 个配置（149 条）在提交 `c4fe298` 的源码上一次全部重跑通过，`d21-mixed`（3 条）随后在同一棵源码树上单独通过（提交 `b4665cf`）；2026-12-07，在提交 `a19dc71` 的源码树整包构建之后，`d21-mixed-all`（7 条）与 `d21-mixed` 各自单独运行并通过。36 个配置没有在一次运行里一起重跑。一个 Challenge 文件有了同名的 Solution 文件，comparator 才能检查它；每条陈述现在的状态见上面的标记，或[形式化总览](#/lean)里的“三种状态”。

所以要人来读的只有两样：`lean/Challenge/` 里的陈述，以及它们用到的定义 `lean/OddSingularVector/Defs/` 里的文件：\(\mathfrak{gl}(m|n)\) 的 `GL.lean`，以及 \(\mathfrak{osp}\) 的 `OSP.lean`（Proposition 9 与 Conjecture 8 的陈述用它）。`OSP.lean` 不手写结构常数：生成元就是论文 §2.4 的根向量矩阵，关系是“超交换子等于矩阵的超括号”，所以读者只需核对那些矩阵；文件头有与论文记号的对照（Lean 的 \(N,M\) 是论文的 \(n,m\)）。这两处不引用本仓库的其他文件（除了 `Defs/` 本身），清单的导出脚本会检查这一点。证明本身不需要人来读。单个概念在 Lean 里怎样定义，见概念页末尾的“Lean 里怎么表达”一节，例如[超泛包络代数](#/c/enveloping-algebra)与 [Verma 模](#/c/verma-module)；全部陈述按状态列在[形式化总览](#/lean)。
