import Uniruledness.AbelianCover.NormalizationConjugationOrientation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Real fixed spaces of conjugate-linear involutions
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The real subspace fixed pointwise by a real-linear involution. -/
def conjugateLinearFixedSpace (D : V →L[ℝ] V) : Submodule ℝ V :=
  LinearMap.ker (D.toLinearMap - LinearMap.id)

@[simp] theorem mem_conjugateLinearFixedSpace_iff (D : V →L[ℝ] V) (v : V) :
    v ∈ conjugateLinearFixedSpace D ↔ D v = v := by
  change D v - v = 0 ↔ _
  exact sub_eq_zero

private def fixedComplexification (D : V →L[ℝ] V) :
    (conjugateLinearFixedSpace D × conjugateLinearFixedSpace D) →ₗ[ℝ] V where
  toFun x := x.1.val + Complex.I • x.2.val
  map_add' x y := by
    change x.1.val + y.1.val + Complex.I • (x.2.val + y.2.val) = _
    rw [smul_add]
    abel
  map_smul' r x := by
    change r • x.1.val + Complex.I • (r • x.2.val) = r • (x.1.val + Complex.I • x.2.val)
    rw [smul_add, smul_comm Complex.I r]

private theorem fixedComplexification_involute (D : V →L[ℝ] V)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v)
    (x : conjugateLinearFixedSpace D × conjugateLinearFixedSpace D) :
    D (fixedComplexification D x) = fixedComplexification D (x.1, -x.2) := by
  change D (x.1.val + Complex.I • x.2.val) = x.1.val + Complex.I • (-x.2.val)
  rw [map_add, hAnti, Complex.conj_I, (mem_conjugateLinearFixedSpace_iff D _).mp x.1.property,
    (mem_conjugateLinearFixedSpace_iff D _).mp x.2.property, neg_smul, smul_neg]

set_option maxHeartbeats 4000000 in
private theorem fixedComplexification_bijective (D : V →L[ℝ] V)
    (hInv : ∀ v, D (D v) = v)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v) :
    Function.Bijective (fixedComplexification D) := by
  constructor
  · apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h : D (fixedComplexification D x) = 0 := by rw [hx, map_zero]
    rw [fixedComplexification_involute D hAnti] at h
    change x.1.val + Complex.I • x.2.val = 0 at hx
    change x.1.val + Complex.I • (-x.2.val) = 0 at h
    rw [smul_neg, ← sub_eq_add_neg] at h
    have hRe : x.1.val = 0 := by
      have hSum := congrArg₂ (· + ·) hx h
      have hTwice : (2 : ℝ) • x.1.val = 0 := by
        rw [two_smul]
        rwa [add_zero, show (x.1.val + Complex.I • x.2.val) + (x.1.val - Complex.I • x.2.val) =
          x.1.val + x.1.val by abel] at hSum
      exact (smul_eq_zero.mp hTwice).resolve_left (by norm_num)
    have hIm : x.2.val = 0 := by
      rw [hRe, zero_add] at hx
      exact (smul_eq_zero.mp hx).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hRe) (Subtype.ext hIm)
  · intro v
    let u := (2 : ℝ)⁻¹ • (v + D v)
    let w := (-Complex.I) • ((2 : ℝ)⁻¹ • (v - D v))
    have hu : u ∈ conjugateLinearFixedSpace D := by
      rw [mem_conjugateLinearFixedSpace_iff]
      dsimp [u]
      rw [map_smul, map_add, hInv, add_comm]
    have hw : w ∈ conjugateLinearFixedSpace D := by
      rw [mem_conjugateLinearFixedSpace_iff]
      dsimp [w]
      rw [hAnti, map_neg, Complex.conj_I, neg_neg, map_smul, map_sub, hInv,
        ← neg_sub v (D v), smul_neg, smul_neg, neg_smul]
    refine ⟨(⟨u, hu⟩, ⟨w, hw⟩), ?_⟩
    change u + Complex.I • w = v
    have hIw : Complex.I • w = (2 : ℝ)⁻¹ • (v - D v) := by
      dsimp [w]
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hIw]
    change (2 : ℝ)⁻¹ • (v + D v) + (2 : ℝ)⁻¹ • (v - D v) = v
    rw [← smul_add, show (v + D v) + (v - D v) = v + v by abel, ← two_smul ℝ v,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- The real fixed space of a conjugate-linear involution complexifies
to all three-dimensional complex coordinate space. -/
def conjugateLinearFixedSpaceComplexification (D : V →L[ℝ] V)
    (hInv : ∀ v, D (D v) = v)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v) :
    (conjugateLinearFixedSpace D × conjugateLinearFixedSpace D) ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (fixedComplexification D) (fixedComplexification_bijective D hInv hAnti)).toContinuousLinearEquiv

/-- In complex dimension three the real fixed subspace has real dimension three. -/
theorem conjugateLinearFixedSpace_finrank (D : V →L[ℝ] V)
    (hInv : ∀ v, D (D v) = v)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v) :
    Module.finrank ℝ (conjugateLinearFixedSpace D) = 3 := by
  have hDim := (conjugateLinearFixedSpaceComplexification D hInv hAnti).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, normalizationRealChart_finrank] at hDim
  omega

/-- A linear coordinate change identifies the derivative involution with
identity on one real three-space and minus identity on the other. -/
theorem conjugateLinearInvolution_exists_split_coordinates (D : V →L[ℝ] V)
    (hInv : ∀ v, D (D v) = v)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v) :
    ∃ E : V ≃L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)), ∀ v, E (D v) = ((E v).1, -(E v).2) := by
  let K := conjugateLinearFixedSpaceComplexification D hInv hAnti
  let L : conjugateLinearFixedSpace D ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [conjugateLinearFixedSpace_finrank D hInv hAnti]; simp)
  let E := K.symm.trans (L.prodCongr L)
  refine ⟨E, fun v => ?_⟩
  have hD : K.symm (D v) = ((K.symm v).1, -(K.symm v).2) := by
    apply K.injective
    rw [K.apply_symm_apply]
    have h := fixedComplexification_involute D hAnti (K.symm v)
    change D (K (K.symm v)) = K ((K.symm v).1, -(K.symm v).2) at h
    rwa [K.apply_symm_apply] at h
  change (L.prodCongr L) (K.symm (D v)) = ((L.prodCongr L (K.symm v)).1, -(L.prodCongr L (K.symm v)).2)
  rw [hD]
  exact Prod.ext rfl (L.map_neg _)


/-- The same fixed-space splitting intertwines multiplication by the
complex unit with the usual quarter-turn in the two real factors. -/
theorem conjugateLinearInvolution_exists_complex_split_coordinates (D : V →L[ℝ] V)
    (hInv : ∀ v, D (D v) = v)
    (hAnti : ∀ (r : ℂ) (v : V), D (r • v) = starRingEnd ℂ r • D v) :
    ∃ E : V ≃L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      (∀ v, E (D v) = ((E v).1, -(E v).2)) ∧
      ∀ v, E (Complex.I • v) = (-(E v).2, (E v).1) := by
  let K := conjugateLinearFixedSpaceComplexification D hInv hAnti
  let L : conjugateLinearFixedSpace D ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [conjugateLinearFixedSpace_finrank D hInv hAnti]; simp)
  let E := K.symm.trans (L.prodCongr L)
  refine ⟨E, ?_, ?_⟩
  · intro v
    have hD : K.symm (D v) = ((K.symm v).1, -(K.symm v).2) := by
      apply K.injective
      rw [K.apply_symm_apply]
      have h := fixedComplexification_involute D hAnti (K.symm v)
      change D (K (K.symm v)) = K ((K.symm v).1, -(K.symm v).2) at h
      rwa [K.apply_symm_apply] at h
    change (L.prodCongr L) (K.symm (D v)) = ((L.prodCongr L (K.symm v)).1, -(L.prodCongr L (K.symm v)).2)
    rw [hD]
    exact Prod.ext rfl (L.map_neg _)
  · intro v
    have hI : K.symm (Complex.I • v) = (-(K.symm v).2, (K.symm v).1) := by
      apply K.injective
      rw [K.apply_symm_apply]
      let x := K.symm v
      have h : Complex.I • K x = K (-x.2, x.1) := by
        change Complex.I • (x.1.val + Complex.I • x.2.val) =
          -x.2.val + Complex.I • x.1.val
        rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
      rw [show K x = v from K.apply_symm_apply v] at h
      exact h
    change (L.prodCongr L) (K.symm (Complex.I • v)) =
      (-(L.prodCongr L (K.symm v)).2, (L.prodCongr L (K.symm v)).1)
    rw [hI]
    exact Prod.ext (L.map_neg _) rfl

end

end Uniruledness.AbelianCover
