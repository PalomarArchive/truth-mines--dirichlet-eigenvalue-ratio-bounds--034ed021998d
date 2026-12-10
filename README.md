# Improved Upper Bounds for Planar Dirichlet Laplacian Eigenvalue Ratios

A standalone Lean 4 (`v4.35.0`) formalization over Mathlib proving universal upper bounds for the ratios of the first three Dirichlet Laplacian eigenvalues $0 < \lambda_1 \le \lambda_2 \le \lambda_3$ on bounded open planar domains $\Omega \subset \mathbb{R}^2$ (via the sufficient weak-spectral interface `DirichletFirstThreeSpectrum Ω`) that improve upon the cited published benchmarks of Ashbaugh–Benguria (1996) and Chen–Zheng (2011).

## Main Results

Let $\Omega \subset \mathbb{R}^2$ be a bounded open domain equipped with a record `S : DirichletFirstThreeSpectrum Ω` (a sufficient weak-spectral interface; applying the bounds to the actual Dirichlet spectrum relies externally on the classical min–max theorem to supply the true third eigenvalue $\lambda_3$ as `S.lam3`), and let $K := (j_{1,1} / j_{0,1})^2$ (`ashbaughBenguriaConstant`) denote the Ashbaugh–Benguria constant defined directly from the first positive zeros of Mathlib's `Complex.besselJ 0` and `Complex.besselJ 1`.

### 1. Universal Bounds under Ashbaugh–Benguria (Theorem 1.1)

Under the sole external spectral theorem hypothesis `hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (Ashbaugh–Benguria 1992):

| Theorem | Formal bound | Decimal | Cited published benchmark |
|---|---:|---:|---|
| `planar_dirichlet_third_eigenvalue_ratio_lt` | $\dfrac{\lambda_3}{\lambda_1} < \dfrac{3775663}{1024000}$ | $< 3.687171 < 3.6872$ | $3.83103$ (Ashbaugh–Benguria 1996) |
| `planar_dirichlet_sum_eigenvalue_ratio_lt` | $\dfrac{\lambda_2 + \lambda_3}{\lambda_1} < \dfrac{5400747}{1024000}$ | $< 5.274167 < 5.2742$ | $5.3507$ (Chen–Zheng 2011) |

*Comparison scope and novelty:* The bounds above were obtained in this project and strictly improve upon these two specifically cited published benchmarks. Because no exhaustive literature search was performed, global novelty beyond these two named benchmarks—whether equivalent or stronger estimates have already appeared elsewhere in the literature—is unknown.

### 2. Certified 13-Segment Upper-Bound Curve (Theorem 1.2)

- **`planar_dirichlet_certified_curve_lt`**: Without assuming `hAB`, for every segment `I ∈ certifiedCurveSegments` and every `S` with $\lambda_2 / \lambda_1 \in [x_{\mathrm{lo}}, x_{\mathrm{hi}}]$,
  $$\frac{\lambda_3}{\lambda_1} < t_{\mathrm{lo}} + \frac{t_{\mathrm{hi}} - t_{\mathrm{lo}}}{x_{\mathrm{hi}} - x_{\mathrm{lo}}}\left(\frac{\lambda_2}{\lambda_1} - x_{\mathrm{lo}}\right).$$

| # | $[x_{\mathrm{lo}}, x_{\mathrm{hi}}]$ | $t_{\mathrm{lo}}$ | $t_{\mathrm{hi}}$ | $\beta$ | $\alpha$ | $\gamma$ | Cells |
|---:|---|---:|---:|---:|---|---|---:|
| 1 | $[189/125,\; 153/100]$ | $3775663/1024000$ | $751769/204800$ | $3/2$ | $(1, 3/4)$ | $(1, 1/16)$ | 22 |
| 2 | $[153/100,\; 39/25]$ | $751769/204800$ | $373069/102400$ | $3/2$ | $(1, 3/4)$ | $(1, 1/16)$ | 25 |
| 3 | $[39/25,\; 8/5]$ | $373069/102400$ | $36929/10240$ | $3/2$ | $(1, 3/4)$ | $(1, 1/16)$ | 33 |
| 4 | $[8/5,\; 17/10]$ | $147911/40960$ | $144087/40960$ | $7/5$ | $(1, 1)$ | $(1, 1/4)$ | 41 |
| 5 | $[17/10,\; 9/5]$ | $144087/40960$ | $70139/20480$ | $7/5$ | $(1, 1)$ | $(1, 1/4)$ | 40 |
| 6 | $[9/5,\; 19/10]$ | $35077/10240$ | $68227/20480$ | $7/5$ | $(1, 1)$ | $(1, 1/2)$ | 27 |
| 7 | $[19/10,\; 2]$ | $68227/20480$ | $26523/8192$ | $7/5$ | $(1, 1)$ | $(1, 1/2)$ | 33 |
| 8 | $[2,\; 21/10]$ | $26523/8192$ | $128791/40960$ | $7/5$ | $(1, 1)$ | $(1, 1/2)$ | 29 |
| 9 | $[21/10,\; 11/5]$ | $128791/40960$ | $124997/40960$ | $7/5$ | $(1, 1)$ | $(1, 1/2)$ | 23 |
| 10 | $[11/5,\; 23/10]$ | $31253/10240$ | $60579/20480$ | $7/5$ | $(1, 1)$ | $(1, 1)$ | 19 |
| 11 | $[23/10,\; 12/5]$ | $60579/20480$ | $117319/40960$ | $7/5$ | $(1, 1)$ | $(1, 1)$ | 24 |
| 12 | $[12/5,\; 5/2]$ | $117319/40960$ | $11351/4096$ | $7/5$ | $(1, 1)$ | $(1, 1)$ | 22 |
| 13 | $[5/2,\; 2539/1000]$ | $11351/4096$ | $2800811/1024000$ | $7/5$ | $(1, 1)$ | $(1, 1)$ | 22 |

Total: **360** kernel-checked exact integer dual SDP cell-pair certificates with shifted-Cholesky plus strict diagonal-dominance witnesses and linear-size BSP coverage trees over $[0, \infty) \times [0, 1]^2$.

### 3. Conditional Sum-Ratio Bound under Reciprocal Gap (Corollary 1.3)

- **`planar_dirichlet_reciprocal_gap_sum_ratio_lt`**: Under `hAB` together with the planar reciprocal-gap inequality
  $$\frac{2}{K - 1} \le \frac{\lambda_1}{\lambda_2 - \lambda_1} + \frac{\lambda_1}{\lambda_3 - \lambda_1}$$
  (`hRG`, motivated by the unrefereed preprint Li–Tang–Zhang 2026, `arXiv:2607.01135`),
  $$\frac{\lambda_2 + \lambda_3}{\lambda_1} < \frac{1345251}{256000} \approx 5.254887 < 5.2549.$$
  Theorems 1.1 and 1.2 do not depend on `hRG`.

### 4. Classical Operator Identities, Bessel Bounds, and Yang's Inequality

- **`planarLaplacian_eq_mathlib_laplacian`**: Classical Laplacian comparison identifying `planarLaplacian` of a $C^2(\mathbb{R}^2)$ function on `Plane := ℝ × ℝ` with Mathlib's `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)` after the coordinate equivalence `planeEuclideanEquiv`.
- **`greens_first_identity_testFunction`**: Classical Green's first identity $\int \nabla u \cdot \nabla \varphi = \int (-\Delta u)\varphi$, pairing the classical gradient `planeGrad u` of $u \in C^2(\mathbb{R}^2)$ with the classical gradient `planeGrad φ` of a compactly supported $C^1$ test function $\varphi \in C^1_c(\Omega)$.
- **`besselFirstZeroZero_mem_and_bounds`**, **`besselFirstZeroOne_mem_and_bounds`**, and **`ashbaughBenguriaConstant_lt_rational`**: Alternating-series remainder bounds on Mathlib's `Complex.besselJ` proving $24048/10000 < j_{0,1} < 3$, $2 < j_{1,1} < 38318/10000$, and $K = (j_{1,1}/j_{0,1})^2 < 367067281/144576576 < 2539/1000$.
- **`yang_first_inequality_planar`**: Lean formalization from Mathlib primitives of the planar ($n = m = 2$) case of Yang's first inequality $(\lambda_3 - \lambda_1)(\lambda_3 - 3\lambda_1) + (\lambda_3 - \lambda_2)(\lambda_3 - 3\lambda_2) \le 0$ (Yang 1991), proved via Yang's projected coordinate trial-function and Cauchy–Schwarz argument in $H^1_0(\Omega)$; this covers the regime $\lambda_2 / \lambda_1 \le 189/125$.

## Proof Architecture

| Module | Role |
|---|---|
| `Challenge.lean` | Self-contained Comparator specification (Mathlib imports only, 10 `sorry` theorem stubs, `0` `_private` constants) |
| `DirichletEigenvalueRatioBounds/ChallengeDefs.lean` | Byte-identical mirror of definitions from `Challenge.lean` |
| `DirichletEigenvalueRatioBounds/SobolevCalculus.lean` | Concrete $C^1_c(\Omega)$, $H^1_0(\Omega)$, and $W^{1,1}_0(\Omega)$ calculus (defining weak gradients via Sobolev approximation), 2D Fubini + 1D FTC integration by parts, classical $C^2$ Laplacian comparison with Mathlib's `Laplacian.laplacian`, classical $C^2/C^1_c(\Omega)$ Green's first identity, and truncated-power closure $u^s \in H^1_0(\Omega)$ ($s > 1$) |
| `DirichletEigenvalueRatioBounds/BesselZeroRatio.lean` | Alternating-series bounds on `Complex.besselJ 0` and `Complex.besselJ 1`, characterizing $j_{0,1}$, $j_{1,1}$, and $K < 367067281/144576576 < 2539/1000$ |
| `DirichletEigenvalueRatioBounds/YangInequality.lean` | Two-mode shifted Rayleigh–Ritz inequality, Lean formalization of the planar ($n = m = 2$) case of Yang's first inequality (Yang 1991), and bounds for $\lambda_2 / \lambda_1 \le 189/125$ |
| `DirichletEigenvalueRatioBounds/RelaxedSystem.lean` | Shared specification of the 29-moment affine semidefinite relaxation $\mathcal{S}(x, t; C)$ |
| `DirichletEigenvalueRatioBounds/VariationalMoments.lean` | Nonlinear power trial functions $f_0 = u_1$, $f_1 = u_1^\beta / \|u_1^\beta\|_2$, orthonormal frame selection, and proof that any spectrum with $\lambda_3 / \lambda_1 \ge t > \lambda_2 / \lambda_1$ satisfies $\mathcal{S}(x, t; C)$ |
| `DirichletEigenvalueRatioBounds/MomentCertificateEngine.lean` | Exact integer Farkas dual SDP certificate verifier, shifted-Cholesky + strict diagonal dominance soundness, affine-segment interpolation, and BSP coverage verification |
| `DirichletEigenvalueRatioBounds/CertificateBatching.lean` | Kernel-reducible `mkRat` rational arithmetic (`CertLit`, `buildRelaxedSystemQ`), compact upper-triangular witnesses, and list-append batching |
| `DirichletEigenvalueRatioBounds/*Certs.lean` (19 files) | 360 kernel-checked dual SDP certificates and BSP coverage proofs across the 13 subintervals of $[189/125, 2539/1000]$ |
| `DirichletEigenvalueRatioBounds/MainBounds.lean` | Assembly of Theorems 1.1, 1.2, and Corollary 1.3 |
| `DirichletEigenvalueRatioBounds.lean` / `Solution.lean` | Library root and Comparator solution entry point |

## Scope and Trust Boundary

- **Sufficient weak-spectral interface (`DirichletFirstThreeSpectrum Ω`)**: Constructing the self-adjoint spectral resolution of the Dirichlet Laplacian $-\Delta_\Omega$ from scratch in Mathlib or instantiating `DirichletFirstThreeSpectrum Ω` on a concrete planar domain is outside the scope of this formalization. The theorems quantify over any bounded open set $\Omega \subset \mathbb{R}^2$ carrying a record `S : DirichletFirstThreeSpectrum Ω` specifying `0 < lam1 ≤ lam2 ≤ lam3`, two $L^2$-orthonormal weak eigenfunctions `u1, u2` in `MemH1Zero Ω` (including a pointwise nonnegative bounded representative of `u1` via `u1_nonneg` and `u1_le_upper`, justified analytically on arbitrary bounded open planar domains without boundary regularity by heat-kernel / free-resolvent domination $\|u_1\|_\infty \le (\lambda_1 / \pi)^{1/2} \|u_1\|_2$, Davies 1989), and the Rayleigh lower bound `rayleigh_lam3`. Crucially, `DirichletFirstThreeSpectrum Ω` is a **sufficient interface** rather than a variational characterization identifying the third eigenvalue by itself: `rayleigh_lam3` requires only that `S.lam3` be a lower bound on Rayleigh quotients of functions in `MemH1Zero Ω` orthogonal to `u1` and `u2` (not equality with the variational infimum, so any value in $[\lambda_2, \lambda_3]$ satisfies the record fields). Applying the bounds to the actual Dirichlet spectrum of $\Omega$ therefore relies externally on the classical min–max theorem to supply the true third eigenvalue $\lambda_3$ as `S.lam3`.
- **Classical operator identities vs. Sobolev weak gradients**: `planarLaplacian_eq_mathlib_laplacian` identifies the classical Laplacian `planarLaplacian u` of a $C^2(\mathbb{R}^2)$ function with Mathlib's `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)` after the coordinate equivalence `planeEuclideanEquiv`, and `greens_first_identity_testFunction` proves classical Green's first identity pairing the classical gradient `planeGrad u` of a $C^2(\mathbb{R}^2)$ function with the classical gradient `planeGrad φ` of a compactly supported $C^1$ test function $\varphi \in C^1_c(\Omega)$. Separately, weak gradients in `MemH1Zero Ω u du` are defined directly via Sobolev $H^1(\mathbb{R}^2)$ norm approximation by $C^1_c(\Omega)$ test functions ($\varphi_n \to u$ and `planeGrad (φ n)` $\to du$ in $L^2$). Neither classical theorem formally relates the weak gradient `du` supplied by `MemH1Zero` to a Mathlib weak derivative.
- **Sole external spectral theorem for Theorem 1.1**: `hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (Ashbaugh–Benguria 1992) is assumed as an explicit hypothesis. The planar ($n = m = 2$) case of Yang's first inequality (Yang 1991) is formalized in Lean from Mathlib primitives (following Yang's projected coordinate trial-function and Cauchy–Schwarz argument in $H^1_0(\Omega)$) rather than assumed as an external hypothesis.
- **Provenance and novelty status**: `yang_first_inequality_planar` formalizes the known planar ($n = m = 2$) case of Yang's first inequality (Yang 1991), while `planarLaplacian_eq_mathlib_laplacian`, `greens_first_identity_testFunction`, and the Bessel-zero theorems (`besselFirstZeroZero_mem_and_bounds`, `besselFirstZeroOne_mem_and_bounds`, `ashbaughBenguriaConstant_lt_rational`) provide self-contained Lean-verified classical statements and rational enclosures. Separately, Theorem 1.1 (`planar_dirichlet_third_eigenvalue_ratio_lt` and `planar_dirichlet_sum_eigenvalue_ratio_lt`), the 13-segment certified piecewise-affine upper-bound curve of Theorem 1.2 (`planar_dirichlet_certified_curve_lt`, proved via a 29-moment nonlinear-power SDP relaxation and 360 kernel-checked dual SDP certificates), and Corollary 1.3 (`planar_dirichlet_reciprocal_gap_sum_ratio_lt`) were obtained in this project (authored by Toru Tanaka using the agentic LLM workflow disclosed in `formalization.yaml`).
- **Literature comparison scope**: Theorem 1.1 is compared specifically against the cited published benchmarks $3.83103$ (Ashbaugh–Benguria 1996) and $5.3507$ (Chen–Zheng 2011). Because no exhaustive literature search was performed, universal novelty beyond those two named benchmarks (whether equivalent or stronger estimates have already appeared elsewhere) is unknown.
- **Conditional hypothesis in Corollary 1.3**: `planar_dirichlet_reciprocal_gap_sum_ratio_lt` additionally assumes `hRG`, motivated by the unrefereed preprint Li–Tang–Zhang (2026, `arXiv:2607.01135`). Under Lean's total real division (`a / 0 = 0`), `hRG` is never invoked near $\lambda_2 = \lambda_1$: Corollary 1.3 splits at $\lambda_2 / \lambda_1 \le 281/125$ (unconditional) versus $\lambda_2 / \lambda_1 \ge 281/125$ (where $\lambda_2 - \lambda_1 > 0$ and $\lambda_3 - \lambda_1 > 0$ strictly).
- **Axioms and verification**: Every theorem in `Solution.lean` is proved in Lean 4.35.0 using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## References

- M. S. Ashbaugh and R. D. Benguria (1992), *A Sharp Bound for the Ratio of the First Two Eigenvalues of Dirichlet Laplacians and Extensions*, Annals of Mathematics 135(3), 601–628, [`doi:10.2307/2946578`](https://doi.org/10.2307/2946578).
- M. S. Ashbaugh and R. D. Benguria (1996), *Bounds for ratios of the first, second, and third membrane eigenvalues*, in *Nonlinear Problems in Applied Mathematics: In Honor of Ivar Stakgold on his Seventieth Birthday*, SIAM, pp. 30–42.
- M. S. Ashbaugh (1999), *Isoperimetric and universal inequalities for eigenvalues*, in *Spectral Theory and Geometry* (Edinburgh, 1998), LMS Lecture Note Series 273, Cambridge University Press, pp. 95–139, [`doi:10.1017/CBO9780511566165.007`](https://doi.org/10.1017/CBO9780511566165.007) / [`arXiv:math/0008087`](https://arxiv.org/abs/math/0008087).
- J. J. A. M. Brands (1964), *Bounds for the ratios of the first three membrane eigenvalues*, Archive for Rational Mechanics and Analysis 16, 265–268, [`doi:10.1007/BF00276187`](https://doi.org/10.1007/BF00276187).
- D. Chen and T. Zheng (2011), *Bounds for ratios of the membrane eigenvalues*, Journal of Differential Equations 250(3), 1575–1590, [`doi:10.1016/j.jde.2010.10.009`](https://doi.org/10.1016/j.jde.2010.10.009).
- E. B. Davies (1989), *Heat Kernels and Spectral Theory*, Cambridge Tracts in Mathematics 92, Cambridge University Press, [`doi:10.1017/CBO9780511566158`](https://doi.org/10.1017/CBO9780511566158).
- A. Henrot (2006), *Extremum Problems for Eigenvalues of Elliptic Operators*, Frontiers in Mathematics, Birkhäuser Basel, [`doi:10.1007/3-7643-7706-2`](https://doi.org/10.1007/3-7643-7706-2).
- M. Levitin and R. Yagudin (2003), *Range of the First Three Eigenvalues of the Planar Dirichlet Laplacian*, LMS Journal of Computation and Mathematics 6, 1–17, [`doi:10.1112/S1461157000000346`](https://doi.org/10.1112/S1461157000000346) / [`arXiv:math/0203231`](https://arxiv.org/abs/math/0203231).
- Y. Li, Q. Tang, and H. Zhang (2026), *The Ashbaugh--Benguria reciprocal-gap conjecture for Dirichlet eigenvalues*, unrefereed preprint, [`arXiv:2607.01135`](https://arxiv.org/abs/2607.01135).
- P. Marcellini (1980), *Bounds for the third membrane eigenvalue*, Journal of Differential Equations 37(3), 438–443, [`doi:10.1016/0022-0396(80)90108-4`](https://doi.org/10.1016/0022-0396%2880%2990108-4).
- L. E. Payne, G. Pólya, and H. F. Weinberger (1956), *On the Ratio of Consecutive Eigenvalues*, Journal of Mathematics and Physics 35(1–4), 289–298, [`doi:10.1002/sapm1956351289`](https://doi.org/10.1002/sapm1956351289).
- H. C. Yang (1991), *Estimates of the difference between consecutive eigenvalues*, ICTP Preprint IC/91/60 (revised 1995).

## Building and Verification

```bash
lake build Challenge Solution
```

To verify axioms locally:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms DirichletEigenvalueRatioBounds.planarLaplacian_eq_mathlib_laplacian
#print axioms DirichletEigenvalueRatioBounds.greens_first_identity_testFunction
#print axioms DirichletEigenvalueRatioBounds.besselFirstZeroZero_mem_and_bounds
#print axioms DirichletEigenvalueRatioBounds.besselFirstZeroOne_mem_and_bounds
#print axioms DirichletEigenvalueRatioBounds.ashbaughBenguriaConstant_lt_rational
#print axioms DirichletEigenvalueRatioBounds.yang_first_inequality_planar
#print axioms DirichletEigenvalueRatioBounds.planar_dirichlet_certified_curve_lt
#print axioms DirichletEigenvalueRatioBounds.planar_dirichlet_third_eigenvalue_ratio_lt
#print axioms DirichletEigenvalueRatioBounds.planar_dirichlet_sum_eigenvalue_ratio_lt
#print axioms DirichletEigenvalueRatioBounds.planar_dirichlet_reciprocal_gap_sum_ratio_lt
EOF
```

To run Palomar Comparator locally (requires `comparator` and `bwrap`):

```bash
lake comparator --config comparator.json
```

## License

MIT — see [`LICENSE`](LICENSE).
