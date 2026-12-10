module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Shared definitions for planar Dirichlet Laplacian eigenvalue ratio bounds

This module mirrors the imports and definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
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

end DirichletEigenvalueRatioBounds
