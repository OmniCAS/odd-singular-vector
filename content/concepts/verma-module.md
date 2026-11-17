## 定义

\(\mathfrak b=\mathfrak h\oplus\mathfrak n^+\)，\(\mathbb C_\lambda\) 是 \(\mathfrak b\) 的一维模：\(h\cdot1=\lambda(h)1\)，\(\mathfrak n^+\cdot1=0\)。Verma 模是

\[
M(\lambda)=\mathrm{Ind}_{\mathfrak b}^{\mathfrak g}\mathbb C_\lambda=U(\mathfrak g)\otimes_{U(\mathfrak b)}\mathbb C_\lambda,
\]

最高权向量 \(v_\lambda^+=1\otimes1\)。由张量积的右正合性，它等于 \(U(\mathfrak g)\) 模去一个左理想：

\[
M(\lambda)=U(\mathfrak g)\Big/\Big(U(\mathfrak g)\,\mathfrak n^++\sum_iU(\mathfrak g)\big(E_{ii}-\lambda(E_{ii})\big)\Big),
\]

\(v_\lambda^+\) 是 \(1\) 的类。

## 直观理解

\(M(\lambda)\) 是“最自由”的最高权为 \(\lambda\) 的模：任何由一个权为 \(\lambda\)、被 \(\mathfrak n^+\) 零化的向量生成的模都是它的商。由 [[super-pbw]]，\(M(\lambda)=U(\mathfrak n^-)v_\lambda^+\) 作为 \(U(\mathfrak n^-)\)-模是自由的，权 \(\lambda-\gamma\) 的子空间与 \(U(\mathfrak n^-)_{-\gamma}\) 同维。

## 例子

\(\mathfrak{gl}(1|1)\)：\(M(\lambda)\) 是二维的，基为 \(v,\ E_{1\bar1}v\)。由关系 \(E_{\bar11}E_{1\bar1}+E_{1\bar1}E_{\bar11}=E_{\bar1\bar1}+E_{11}\)，

\[
E_{\bar11}E_{1\bar1}v=(a_1+b_1)v-E_{1\bar1}E_{\bar11}v=(a_1+b_1)v .
\]

所以 \(E_{1\bar1}v\) 是奇异向量当且仅当 \(a_1+b_1=0\)，这正是 \(\beta=\delta_1-\epsilon_1\) 的 [[atypical]] 条件 \(a_1+b_1+1-1=0\)。

## 在论文中的作用

奇异向量都在 \(M(\lambda)\) 里找。“\(\mathrm{Hom}_{\mathfrak g}(M(\lambda-\beta),M(\lambda))=\mathbb C\)”与“权 \(\lambda-\beta\) 的奇异向量相差标量唯一”等价，用的就是商的泛性质：同态 \(f\) 由 \(f(v_{\lambda-\beta}^+)\) 决定，而它可以是任何一个权为 \(\lambda-\beta\)、被 \(\mathfrak n^+\) 零化的向量。

## 在形式化里

Lean 直接采用商的写法：`Verma lam` 是 `U ⧸ vermaIdeal lam`，`hwv lam` 是 \(1\) 的类。这样不需要非交换环上的张量积，也不需要先有 PBW。代价是从定义看不出商非零，所以 \(v_\lambda^+\ne0\) 本身也是一条要证的陈述：`hwv_ne_zero` {{lean:hwv_ne_zero}}。证明它要一个具体的模：把 \(M(\lambda)\) 映到一个能算的模里，看 \(v_\lambda^+\) 的像不为零。

## 出处

- LLW 2019 §2.2。
