module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Improved Upper Bounds for Planar Dirichlet Laplacian Eigenvalue Ratios

This challenge file states the machine-checked universal upper bounds for the first three
Dirichlet Laplacian eigenvalues `0 < λ₁ ≤ λ₂ ≤ λ₃` on bounded open planar domains `Ω ⊂ ℝ²`:

- **Theorem 1.1** (`planar_dirichlet_third_eigenvalue_ratio_lt`,
  `planar_dirichlet_sum_eigenvalue_ratio_lt`): under the Ashbaugh–Benguria inequality
  `λ₂ / λ₁ ≤ (j_{1,1} / j_{0,1})²` (`hAB`),
  `λ₃ / λ₁ < 3775663 / 1024000` (`< 3.6872`, improving `3.83103` of Ashbaugh–Benguria 1996) and
  `(λ₂ + λ₃) / λ₁ < 5400747 / 1024000` (`< 5.2742`, improving `5.3507` of Chen–Zheng 2011).
- **Theorem 1.2** (`planar_dirichlet_certified_curve_lt`): a 13-segment piecewise-affine upper
  bound `λ₃ / λ₁ < t_I(λ₂ / λ₁)` covering `[189 / 125, 2539 / 1000]`.
- **Corollary 1.3** (`planar_dirichlet_reciprocal_gap_sum_ratio_lt`): under `hAB` together with
  the planar reciprocal-gap inequality `hRG`,
  `(λ₂ + λ₃) / λ₁ < 1345251 / 256000` (`< 5.2549`).
- **Classical operator identities, Bessel bounds, and Yang's inequality**: identification of the
  classical Laplacian `planarLaplacian` of a `C²` function with Mathlib's `Laplacian.laplacian` on
  `EuclideanSpace ℝ (Fin 2)` after the coordinate change `planeEuclideanEquiv`, classical Green's
  first identity pairing the classical gradient of a `C²` function with that of a compactly
  supported `C¹_c(Ω)` test function, rational bounds on the first positive zeros `j_{0,1}, j_{1,1}`
  of Mathlib's `Complex.besselJ`, and a first-principles proof of Yang's first inequality in
  dimension 2 (`yang_first_inequality_planar`).

## Scope and trust boundary

- `DirichletFirstThreeSpectrum Ω` is a sufficient weak-spectral interface rather than a full
  variational characterization identifying the third eigenvalue by itself: it packages
  `0 < λ₁ ≤ λ₂ ≤ λ₃`, two `L²`-orthonormal weak eigenfunctions `u1, u2` in `MemH1Zero Ω`
  (with `u1_nonneg` and `u1_le_upper`, justified analytically on arbitrary bounded open planar
  domains without boundary regularity by Davies 1989 heat-kernel domination
  `‖u₁‖_∞ ≤ (λ₁ / π)^(1/2) ‖u₁‖_2`), and `rayleigh_lam3`. Because `rayleigh_lam3` requires only
  that `S.lam3` be a lower bound on Rayleigh quotients orthogonal to `u1` and `u2` (not equality
  with the variational infimum), applying the bounds to the actual Dirichlet spectrum relies
  externally on the classical min–max theorem to supply the true third eigenvalue `λ₃` as `S.lam3`.
  Constructing the spectral resolution of `-Δ_Ω` in Mathlib or instantiating
  `DirichletFirstThreeSpectrum Ω` on a concrete planar domain is outside scope.
- `MemH1Zero Ω u du` defines the weak gradient `du` via `H¹(ℝ²)`-norm Sobolev approximation by
  `C¹_c(Ω)` test functions; `planarLaplacian_eq_mathlib_laplacian` and
  `greens_first_identity_testFunction` are classical `C²` / `C¹_c(Ω)` identities and do not
  formally relate `MemH1Zero`'s weak gradient to a Mathlib weak derivative.
- `hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (Ashbaugh–Benguria 1992,
  `doi:10.2307/2946578`) is the sole external spectral theorem hypothesis for Theorem 1.1.
  Yang's first inequality (1991) is proved from first principles in Lean.
- Corollary 1.3 additionally assumes `hRG`, motivated by the unrefereed preprint Li–Tang–Zhang
  (`arXiv:2607.01135`, 2026); Theorems 1.1 and 1.2 do not depend on `hRG`.
-/

@[expose] public section

namespace DirichletEigenvalueRatioBounds

open scoped Topology
open Filter MeasureTheory Set

/-- The Euclidean plane `ℝ × ℝ` equipped with Lebesgue product measure `volume`. -/
abbrev Plane : Type := ℝ × ℝ

/-- Standard Euclidean inner product on `ℝ × ℝ`. -/
def euclidDot (u v : Plane) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Gradient of a function `φ : Plane → ℝ` via Fréchet partial derivatives along `(1, 0)` and
`(0, 1)`. -/
noncomputable def planeGrad (φ : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))

/-- A function `φ : Plane → ℝ` belongs to `C¹_c(Ω)` when it is `C¹` on `ℝ²`, compactly supported,
and its topological support `tsupport φ` lies inside `Ω`. -/
def IsTestFunction (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Planar Laplacian `∂_x² u + ∂_y² u` on `Plane = ℝ × ℝ`. -/
noncomputable def planarLaplacian (u : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ u q (1, 0)) p (1, 0) +
    fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p (0, 1)

/-- Canonical continuous linear equivalence `Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeEuclideanEquiv : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

/-- Concrete `H¹_0(Ω)` membership defined as the `H¹(ℝ²)` norm closure of `C¹_c(Ω)` test
functions, defining the weak gradient `du : Plane → Plane` by Sobolev `L²` approximation from the
classical gradients `planeGrad (φ n)`. -/
structure MemH1Zero (Ω : Set Plane) (u : Plane → ℝ) (du : Plane → Plane) : Prop where
  aestronglyMeasurable_val : AEStronglyMeasurable u volume
  aestronglyMeasurable_grad_fst : AEStronglyMeasurable (fun p => (du p).1) volume
  aestronglyMeasurable_grad_snd : AEStronglyMeasurable (fun p => (du p).2) volume
  integrable_sq : Integrable (fun p => (u p) ^ 2)
  integrable_grad_fst_sq : Integrable (fun p => ((du p).1) ^ 2)
  integrable_grad_snd_sq : Integrable (fun p => ((du p).2) ^ 2)
  zero_outside : ∀ p, p ∉ Ω → u p = 0 ∧ du p = (0, 0)
  approx : ∃ φ : ℕ → Plane → ℝ,
    (∀ n, IsTestFunction Ω (φ n)) ∧
    Tendsto (fun n => ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2) atTop (𝓝 0)

/-- Sufficient weak-spectral interface for the first three Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3` and first two `L²`-orthonormal weak eigenfunctions `u1, u2 ∈ H¹_0(Ω)` on
a bounded open planar domain `Ω ⊂ ℝ²`, with a pointwise nonnegative bounded representative of `u1`.
This record does not by itself identify `lam3` variationally: `rayleigh_lam3` requires only that
`lam3` is a lower bound on Rayleigh quotients orthogonal to `u1` and `u2` (not equality with the
variational infimum). Applying the theorems to the actual Dirichlet spectrum relies externally on
the classical min–max theorem to supply the true third eigenvalue `λ₃` as `lam3`. -/
structure DirichletFirstThreeSpectrum (Ω : Set Plane) where
  isOpen_domain : IsOpen Ω
  isBounded_domain : Bornology.IsBounded Ω
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  lam1_pos : 0 < lam1
  lam1_le_lam2 : lam1 ≤ lam2
  lam2_le_lam3 : lam2 ≤ lam3
  u1 : Plane → ℝ
  du1 : Plane → Plane
  u2 : Plane → ℝ
  du2 : Plane → Plane
  memH1_u1 : MemH1Zero Ω u1 du1
  memH1_u2 : MemH1Zero Ω u2 du2
  u1_nonneg : ∀ p, 0 ≤ u1 p
  u1_upper : ℝ
  u1_upper_nonneg : 0 ≤ u1_upper
  u1_le_upper : ∀ p, u1 p ≤ u1_upper
  norm_sq_u1 : ∫ p : Plane, (u1 p) ^ 2 = 1
  norm_sq_u2 : ∫ p : Plane, (u2 p) ^ 2 = 1
  orth_u1_u2 : ∫ p : Plane, u1 p * u2 p = 0
  weak_eigen_u1 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du1 p) (dφ p) = lam1 * ∫ p : Plane, u1 p * φ p
  weak_eigen_u2 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du2 p) (dφ p) = lam2 * ∫ p : Plane, u2 p * φ p
  rayleigh_lam3 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      (∫ p : Plane, φ p * u1 p = 0) →
      (∫ p : Plane, φ p * u2 p = 0) →
      lam3 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p)

/-- Set of positive real zeros of Mathlib's `Complex.besselJ n`. -/
def positiveBesselZeros (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ Complex.besselJ (n : ℂ) (x : ℂ) = 0}

/-- First positive zero `j_{0,1}` of Mathlib's `Complex.besselJ 0`. -/
noncomputable def besselFirstZeroZero : ℝ :=
  sInf (positiveBesselZeros 0)

/-- First positive zero `j_{1,1}` of Mathlib's `Complex.besselJ 1`. -/
noncomputable def besselFirstZeroOne : ℝ :=
  sInf (positiveBesselZeros 1)

/-- The Ashbaugh–Benguria constant `K = (j_{1,1} / j_{0,1})²`. -/
noncomputable def ashbaughBenguriaConstant : ℝ :=
  (besselFirstZeroOne / besselFirstZeroZero) ^ 2

/-- Rational specification of one affine upper-bound segment `[xLo, xHi]` with endpoint values
`tLo` and `tHi`. -/
structure AffineBoundSegment where
  xLo : ℚ
  xHi : ℚ
  tLo : ℚ
  tHi : ℚ

/-- Affine upper-bound curve
`t(x) = tLo + ((tHi - tLo) / (xHi - xLo)) * (x - xLo)` on `[xLo, xHi]`. -/
noncomputable def AffineBoundSegment.eval (I : AffineBoundSegment) (x : ℝ) : ℝ :=
  (I.tLo : ℝ) + (((I.tHi : ℝ) - (I.tLo : ℝ)) / ((I.xHi : ℝ) - (I.xLo : ℝ))) * (x - (I.xLo : ℝ))

/-- The 13 rational affine upper-bound segments covering `[189 / 125, 2539 / 1000]`. -/
def certifiedCurveSegments : List AffineBoundSegment :=
  [⟨189 / 125, 153 / 100, 3775663 / 1024000, 751769 / 204800⟩,
   ⟨153 / 100, 39 / 25, 751769 / 204800, 373069 / 102400⟩,
   ⟨39 / 25, 8 / 5, 373069 / 102400, 36929 / 10240⟩,
   ⟨8 / 5, 17 / 10, 147911 / 40960, 144087 / 40960⟩,
   ⟨17 / 10, 9 / 5, 144087 / 40960, 70139 / 20480⟩,
   ⟨9 / 5, 19 / 10, 35077 / 10240, 68227 / 20480⟩,
   ⟨19 / 10, 2, 68227 / 20480, 26523 / 8192⟩,
   ⟨2, 21 / 10, 26523 / 8192, 128791 / 40960⟩,
   ⟨21 / 10, 11 / 5, 128791 / 40960, 124997 / 40960⟩,
   ⟨11 / 5, 23 / 10, 31253 / 10240, 60579 / 20480⟩,
   ⟨23 / 10, 12 / 5, 60579 / 20480, 117319 / 40960⟩,
   ⟨12 / 5, 5 / 2, 117319 / 40960, 11351 / 4096⟩,
   ⟨5 / 2, 2539 / 1000, 11351 / 4096, 2800811 / 1024000⟩]

/-- Classical Laplacian comparison: agreement of `planarLaplacian` for a `C²` function on
`Plane = ℝ × ℝ` with Mathlib's `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)` after the
coordinate change `planeEuclideanEquiv`. -/
theorem planarLaplacian_eq_mathlib_laplacian {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    planarLaplacian u p =
      (Laplacian.laplacian (u ∘ planeEuclideanEquiv.symm)) (planeEuclideanEquiv p) := by
  sorry

/-- Classical Green's first identity on `ℝ × ℝ`: pairing the classical gradient `planeGrad u` of
`u ∈ C²(ℝ²)` with the classical gradient `planeGrad φ` of a compactly supported `C¹` test function
`φ ∈ C¹_c(Ω)` yields `∫ ∇u · ∇φ = ∫ (-Δu) φ`. -/
theorem greens_first_identity_testFunction {Ω : Set Plane} {u φ : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hφ : IsTestFunction Ω φ) :
    ∫ p : Plane, euclidDot (planeGrad u p) (planeGrad φ p) =
      ∫ p : Plane, (-planarLaplacian u p) * φ p := by
  sorry

/-- `besselFirstZeroZero` is the least positive real zero of `Complex.besselJ 0` and satisfies
`24048 / 10000 < j_{0,1} < 3`. -/
theorem besselFirstZeroZero_mem_and_bounds :
    0 < besselFirstZeroZero ∧
    Complex.besselJ 0 (besselFirstZeroZero : ℂ) = 0 ∧
    24048 / 10000 < besselFirstZeroZero ∧
    besselFirstZeroZero < 3 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ 0 (x : ℂ) = 0 → besselFirstZeroZero ≤ x) := by
  sorry

/-- `besselFirstZeroOne` is the least positive real zero of `Complex.besselJ 1` and satisfies
`2 < j_{1,1} < 38318 / 10000`. -/
theorem besselFirstZeroOne_mem_and_bounds :
    0 < besselFirstZeroOne ∧
    Complex.besselJ 1 (besselFirstZeroOne : ℂ) = 0 ∧
    2 < besselFirstZeroOne ∧
    besselFirstZeroOne < 38318 / 10000 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ 1 (x : ℂ) = 0 → besselFirstZeroOne ≤ x) := by
  sorry

/-- Rational upper bound on the Ashbaugh–Benguria constant:
`(j_{1,1} / j_{0,1})² < 367067281 / 144576576 < 2539 / 1000`. -/
theorem ashbaughBenguriaConstant_lt_rational :
    ashbaughBenguriaConstant < 367067281 / 144576576 ∧
    (367067281 : ℝ) / 144576576 < 2539 / 1000 := by
  sorry

/-- First-principles proof of Yang's first inequality in dimension 2:
`(λ₃ - λ₁)(λ₃ - 3 λ₁) + (λ₃ - λ₂)(λ₃ - 3 λ₂) ≤ 0`. -/
theorem yang_first_inequality_planar {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω) :
    (S.lam3 - S.lam1) * (S.lam3 - 3 * S.lam1) +
      (S.lam3 - S.lam2) * (S.lam3 - 3 * S.lam2) ≤ 0 := by
  sorry

/-- **Theorem 1.2**: On each of the 13 certified rational segments `I ∈ certifiedCurveSegments`
covering `[189 / 125, 2539 / 1000]`, every `S : DirichletFirstThreeSpectrum Ω` with
`S.lam2 / S.lam1 ∈ [I.xLo, I.xHi]` satisfies `S.lam3 / S.lam1 < I.eval (S.lam2 / S.lam1)`. -/
theorem planar_dirichlet_certified_curve_lt
    {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω)
    {I : AffineBoundSegment} (hI : I ∈ certifiedCurveSegments)
    (hxLo : (I.xLo : ℝ) ≤ S.lam2 / S.lam1)
    (hxHi : S.lam2 / S.lam1 ≤ (I.xHi : ℝ)) :
    S.lam3 / S.lam1 < I.eval (S.lam2 / S.lam1) := by
  sorry

/-- **Theorem 1.1 (first bound)**: under `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant`
(Ashbaugh–Benguria 1992), `λ₃ / λ₁ < 3775663 / 1024000` (`< 3.6872`, improving `3.83103` of
Ashbaugh–Benguria 1996). -/
theorem planar_dirichlet_third_eigenvalue_ratio_lt
    {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant) :
    S.lam3 / S.lam1 < 3775663 / 1024000 := by
  sorry

/-- **Theorem 1.1 (second bound)**: under `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant`
(Ashbaugh–Benguria 1992), `(λ₂ + λ₃) / λ₁ < 5400747 / 1024000` (`< 5.2742`, improving `5.3507` of
Chen–Zheng 2011). -/
theorem planar_dirichlet_sum_eigenvalue_ratio_lt
    {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant) :
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000 := by
  sorry

/-- **Corollary 1.3**: under `hAB` together with the planar reciprocal-gap inequality
`2 / (K - 1) ≤ λ₁ / (λ₂ - λ₁) + λ₁ / (λ₃ - λ₁)` (motivated by the unrefereed preprint
Li–Tang–Zhang 2026, `arXiv:2607.01135`), `(λ₂ + λ₃) / λ₁ < 1345251 / 256000` (`< 5.2549`). -/
theorem planar_dirichlet_reciprocal_gap_sum_ratio_lt
    {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω)
    (hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant)
    (hRG : 2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1)) :
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000 := by
  sorry

end DirichletEigenvalueRatioBounds
