## 内容

把 Kac 模取成 \(K(\lambda)=M(\lambda)/I_\lambda\)（式 (10)），在支配整的 atypical 权上，精确计算 \(K(\lambda)\) 里权为 \(\lambda-\beta\) 的奇异向量。

## 证据与范围

\(\mathfrak{gl}(2|1)\)、\(\mathfrak{gl}(1|2)\)、\(\mathfrak{gl}(2|2)\)、\(\mathfrak{gl}(3|1)\)、\(\mathfrak{gl}(1|3)\)、\(\mathfrak{gl}(3|2)\)、\(\mathfrak{gl}(2|3)\) 的全部奇正根，坐标在一个小盒子里的全部支配整 atypical 权：

- \(\lambda-\beta\) 支配时，奇异向量恰好一维，并且 \(S_{-\beta}v\notin I_\lambda\)，与 Theorem 5 一致；
- \(\lambda-\beta\) 不支配时，\(S_{-\beta}v\in I_\lambda\)，并且 \(K(\lambda)\) 里**没有**这个权的奇异向量。

所以在这些情形里，\(\lambda-\beta\in P^+\) 是充分必要的。论文的 Remark 7 只用 \(\mathfrak{gl}(2|1)\) 的一个例子说明它不能去掉。

## 常见误区

这是算出来的观察，一般情形没有证明。它也依赖于把 \(K(\lambda)\) 取成 \(M(\lambda)/I_\lambda\)，即论文的 (10)。

## 在论文中的作用

补充 Theorem 5 与 Remark 7。

## 出处

- LeanProver 计算：`check_paper_details.py`（研究目录，不在本仓库）。
