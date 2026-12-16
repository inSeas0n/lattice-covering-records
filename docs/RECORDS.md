# Certified Lattice Covering & Packing-Covering World Records (`v1.0.0`)

Complete 9-certificate record table (8 open world records + 1 dimension-12 ground-truth control) offloaded from [`../README.md`](../README.md). Exact JSON proof trees live in [`../certs/`](../certs/) (`CC0-1.0`).

## Rank-One Symmetric Family & Full Certified Table

All nine lattices belong to the rank-one symmetric family $`L_{n,m}(c) = (\mathbb{Z}^n + \mathbb{Z}\cdot\frac{1}{m}\mathbf{1},\ I_n + c\,\mathbf{1}\mathbf{1}^\top)`$ with exact Gram determinant $`\det G(c) = 1 + nc`$, exact subgroup index $`[L_{n,m} : \mathbb{Z}^n] = m`$, and exact covolume squared $`\mathrm{covol}^2 = (1 + nc)/m^2`$.

| Target | Lattice $`L_{n,m}(c)`$ | Exact $`R^2_{\mathrm{cert}}`$ | Exact $`\lambda_1^2`$ | Exact $`\mathrm{covol}^2`$ | Certified Bound | Prior Best | Prior Reference | B&B Leaves |
|---|---|---:|---:|---:|---:|---:|---|---:|
| Control | $`L_{12,5}(79/100)`$ | `243/200` | `179/100` | `262/625` | $`R^2 \le 1.215`$ | `1.209730` *(exact)* | Pullagurla (`decomposition.ai`, Dec 2026) | `979` |
| **$`\Theta_{13}`$** | **$`L_{13,5}(19/20)`$** | `2649/2000` | `39/20` | `267/500` | **`7.742992`** | `7.762108` | $`L_{13}^c`$ (DSV 2008; Garber `arXiv:2611.28562v2` Table 1) | `1,039` |
| **$`\gamma_{13}`$** | **$`L_{13,5}(1)`$** | `133/100` | `2` | `14/25` | **`1.630951`** | `1.698416` | Pullagurla Nov 25, 2026 rescaled $`A_{14}^5`$ proj. ($`\gamma^2 = 75/26`$) | `930` |
| **$`\Theta_{15}`$** | **$`L_{15,6}(13/25)`$** | `1423/1000` | `38/25` | `11/45` | **`10.873691`** | `10.911549` | Pullagurla $`L_{15,7}(1/2)`$ (`decomposition.ai`, 2026-12-07) | `1,652` |
| **$`\gamma_{15}`$** | **$`L_{15,6}(1)`$** | `307/200` | `2` | `4/9` | **`1.752142`** | `1.755942` | Pullagurla Dec 2026 $`BW_{16}`$ min-vec proj. ($`\gamma^2 = 37/12`$) | `236` |
| **$`\gamma_{18}`$** | **$`L_{18,7}(1)`$** | `427/250` | `2` | `19/49` | **`1.848243`** | `1.848654` | Pullagurla implicit $`L_{18,7}(5/4)`$ & $`BW_{16} \oplus A_2`$ (`2.081666`) | `3,612` |
| **$`\gamma_{19}`$** | **$`L_{19,7}(1)`$** | `37/20` | `2` | `20/49` | **`1.923539`** | `1.959592` | $`A_{19}^5`$ ($`\gamma^2 = 96/25`$) | `482` |
| **$`\gamma_{21}`$** | **$`L_{21,8}(1)`$** | `199/100` | `2` | `11/32` | **`1.994994`** | `2.000000` | $`\Lambda_{21}^{\ast}`$ (`<= 2.0`, Leech dual proj.; $`A_{21}^{11}`$ `2.044949`) | `856` |
| **$`\Theta_{21}`$** | **$`L_{21,8}(4/5)`$** | `242/125` | `9/5` | `89/320` | **`27.222903`** | `27.773140` | $`A_{21}^{11}`$ (Garber `arXiv:2611.28562v2` Table 1) | `3,193` |

*(Total across all 9 certificates: `67` contiguous $`\bar{x}`$ intervals, `12,979` B&B leaves = `12,037` feasible + `35` box-infeasible + `907` Farkas-infeasible. All $`\Theta_n`$ inequalities use Mathlib4's proved upper bound $`\pi \lt 3141593/1000000`$ (`Real.pi_lt_d6`); conservative rational cutoffs `< 7.762107` and `< 10.911548` are enforced for $`\Theta_{13}`$ and $`\Theta_{15}`$.)*
