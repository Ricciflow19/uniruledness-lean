import Uniruledness.AbelianCover.ToricRealBranchDifferentials
import Uniruledness.AbelianCover.RealProjectiveCubicAffineDerivative
import Uniruledness.AbelianCover.RadialQuadraticCalculus
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The real incidence equations are transverse throughout the cubic interpolation
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev J (d : Fin 4) := {j : Fin 4 // j ≠ d}

/-- The ordinary real affine chart of the branch projective map. -/
def realToricBranchRatios (i : MaximalChart) (d : Fin 4) (z : U) : J d → ℝ :=
  fun j => realToricBranchVector i z j.val / realToricBranchVector i z d

/-- The normalized branch ratios are smooth whenever the chosen denominator is nonzero. -/
theorem realToricBranchRatios_contDiffAt (i : MaximalChart) (d : Fin 4) (z : U)
    (hd : realToricBranchVector i z d ≠ 0) : ContDiffAt ℝ ∞ (realToricBranchRatios i d) z := by
  apply contDiffAt_pi.mpr
  intro j
  have hB (b : Fin 4) : ContDiffAt ℝ ∞ (fun w => realToricBranchVector i w b) z :=
    (ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp z
      (realToricBranchVector_contDiff i).contDiffAt
  exact (hB j.val).div (hB d) hd

private theorem branchCoordinate_hasFDerivAt (i : MaximalChart) (z : U) (b : Fin 4) :
    HasFDerivAt (fun w => realToricBranchVector i w b) (fderiv ℝ (fun w => realToricBranchVector i w b) z) z := by
  have h : ContDiffAt ℝ ∞ (fun w => realToricBranchVector i w b) z :=
    (ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp z
      (realToricBranchVector_contDiff i).contDiffAt
  exact (h.differentiableAt (by simp)).hasFDerivAt

private theorem branchRatios_fderiv_active (i : MaximalChart) (d : Fin 4) (z v : U)
    (hd : realToricBranchVector i z d ≠ 0) (j : J d) (hj : realToricBranchVector i z j.val = 0) :
    fderiv ℝ (realToricBranchRatios i d) z v j =
      (realToricBranchVector i z d)⁻¹ * fderiv ℝ (fun w => realToricBranchVector i w j.val) z v := by
  let A := fderiv ℝ (realToricBranchRatios i d) z
  let L : (J d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hA : HasFDerivAt (realToricBranchRatios i d) A z :=
    ((realToricBranchRatios_contDiffAt i d z hd).differentiableAt (by simp)).hasFDerivAt
  have hL := L.hasFDerivAt.comp z hA
  have hQ := realHasFDerivAt_quotient (branchCoordinate_hasFDerivAt i z j.val) (branchCoordinate_hasFDerivAt i z d) hd
  have hEq : (fun w => realToricBranchVector i w j.val / realToricBranchVector i w d) = L ∘ realToricBranchRatios i d := rfl
  rw [hEq] at hQ
  have h := DFunLike.congr_fun (hL.unique hQ) v
  change A v j = _ at h
  rw [h]
  simp [hj, smul_eq_mul]

/-- At a real point the derivatives of the vanishing ratios can prescribe
arbitrary real values in their corresponding numerator coordinates. -/
theorem realToricBranchRatios_active_differentials_surjective (i : MaximalChart) (d : Fin 4)
    (z : U) (hd : realToricBranchVector i z d ≠ 0) (target : J d → ℝ) :
    ∃ v : U, ∀ j : J d, realToricBranchVector i z j.val = 0 →
      fderiv ℝ (realToricBranchRatios i d) z v j = target j := by
  let π := Equiv.swap (3 : Fin 4) d
  have hπ : π 3 = d := Equiv.swap_apply_left _ _
  let θ (k : Fin 3) : J d := ⟨π k.castSucc, fun h =>
    (ne_of_lt k.castSucc_lt_last) (π.injective (h.trans hπ.symm))⟩
  let S := realToricBranchVector i z d
  obtain ⟨v, hv⟩ := realToricBranchVector_active_differentials_surjective i z π (fun k => S * target (θ k))
  refine ⟨v, fun j hj => ?_⟩
  have hNotLast : π.symm j.val ≠ Fin.last 3 := by
    intro h
    apply j.property
    rw [← π.apply_symm_apply j.val, h]
    exact hπ
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hNotLast
  have hK : θ k = j := by
    apply Subtype.ext
    change π k.castSucc = j.val
    rw [hk, π.apply_symm_apply]
  have hN : realToricBranchVector i z (π k.castSucc) = 0 := by
    change realToricBranchVector i z (θ k).val = 0
    rwa [hK]
  have hV := hv k hN
  change fderiv ℝ (fun w => realToricBranchVector i w (θ k).val) z v = S * target (θ k) at hV
  rw [hK] at hV
  rw [branchRatios_fderiv_active i d z v hd j hj, hV]
  change S⁻¹ * (S * target j) = target j
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The local incidence equation with parameter, base affine coordinates,
and normalized radical coordinates. -/
def realIncidenceLocalEquation (i : MaximalChart) (d : Fin 4) (t : ℝ) (p : U × (J d → ℝ)) : J d → ℝ :=
  realProjectiveAffineCubic d t p.2 - realToricBranchRatios i d p.1

/-- The incidence equations are smooth in all seven real local variables. -/
theorem realIncidenceLocalEquation_contDiffAt (i : MaximalChart) (d : Fin 4) (t : ℝ) (ht : t ∈ Icc 0 1)
    (z : U) (u : J d → ℝ) (hd : realToricBranchVector i z d ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (U × (J d → ℝ)) => realIncidenceLocalEquation i d p.1 p.2) (t, z, u) := by
  have hA := realProjectiveAffineCubic_contDiffAt d t ht u
  have hB := realToricBranchRatios_contDiffAt i d z hd
  have hP : ContDiff ℝ ∞ (fun p : ℝ × (U × (J d → ℝ)) => (p.1, p.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hQ : ContDiff ℝ ∞ (fun p : ℝ × (U × (J d → ℝ)) => p.2.1) := contDiff_fst.comp contDiff_snd
  exact (hA.comp (t, z, u) hP.contDiffAt).sub (hB.comp (t, z, u) hQ.contDiffAt)

private theorem realIncidenceLocalEquation_hasFDerivAt (i : MaximalChart) (d : Fin 4) (t : ℝ)
    (ht : t ∈ Icc 0 1) (z : U) (u : J d → ℝ) (hd : realToricBranchVector i z d ≠ 0) :
    HasFDerivAt (realIncidenceLocalEquation i d t)
      ((realProjectiveAffineCubicDerivative d t u).comp (ContinuousLinearMap.snd ℝ U (J d → ℝ)) -
        (fderiv ℝ (realToricBranchRatios i d) z).comp (ContinuousLinearMap.fst ℝ U (J d → ℝ))) (z, u) := by
  have hA := realProjectiveAffineCubic_hasFDerivAt d t ht u
  have hB := ((realToricBranchRatios_contDiffAt i d z hd).differentiableAt (by simp)).hasFDerivAt
  exact (hA.comp (z, u) (ContinuousLinearMap.snd ℝ U (J d → ℝ)).hasFDerivAt).sub
    (hB.comp (z, u) (ContinuousLinearMap.fst ℝ U (J d → ℝ)).hasFDerivAt)

private theorem realProjectiveAffineCubicDerivative_zero_apply (d : Fin 4) (u w : J d → ℝ) (j : J d) :
    realProjectiveAffineCubicDerivative d 0 u w j = 3 * u j ^ 2 * w j := by
  let D : (J d → ℝ) →L[ℝ] (J d → ℝ) :=
    ContinuousLinearMap.pi fun j => (3 * u j ^ 2) • ContinuousLinearMap.proj j
  have h : HasFDerivAt (fun v : J d → ℝ => fun k => v k ^ 3) D u := by
    unfold D
    rw [hasFDerivAt_pi]
    intro k
    simpa using ((ContinuousLinearMap.proj k : (J d → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := u)).pow 3
  have h' := realProjectiveAffineCubic_hasFDerivAt d 0 (by simp) u
  have hEq : realProjectiveAffineCubic d 0 = (fun v : J d → ℝ => fun k => v k ^ 3) := funext (realProjectiveAffineCubic_zero d)
  rw [hEq] at h'
  rw [h'.unique h]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
/-- At every solution, including the ramified endpoint, the differential
in the six spatial coordinates is onto all three incidence equations. -/
theorem realIncidenceLocalEquation_spatial_fderiv_surjective (i : MaximalChart) (d : Fin 4)
    (t : ℝ) (ht : t ∈ Icc 0 1) (z : U) (u : J d → ℝ) (hd : realToricBranchVector i z d ≠ 0)
    (hSol : realProjectiveAffineCubic d t u = realToricBranchRatios i d z) :
    Function.Surjective (fderiv ℝ (realIncidenceLocalEquation i d t) (z, u)) := by
  rw [(realIncidenceLocalEquation_hasFDerivAt i d t ht z u hd).fderiv]
  let A := realProjectiveAffineCubicDerivative d t u
  let B := fderiv ℝ (realToricBranchRatios i d) z
  intro target
  rcases ht.1.eq_or_lt with hZero | hPos
  · subst t
    obtain ⟨v, hv⟩ := realToricBranchRatios_active_differentials_surjective i d z hd (-target)
    have hActive (j : J d) (hj : u j = 0) : realToricBranchVector i z j.val = 0 := by
      rw [realProjectiveAffineCubic_zero] at hSol
      have h := congrFun hSol j
      change u j ^ 3 = realToricBranchVector i z j.val / realToricBranchVector i z d at h
      rw [hj, zero_pow (by decide : (3 : ℕ) ≠ 0)] at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right hd
    let w (j : J d) := if u j = 0 then 0 else (target j + B v j) / (3 * u j ^ 2)
    refine ⟨(v, w), funext fun j => ?_⟩
    change realProjectiveAffineCubicDerivative d 0 u w j - B v j = target j
    rw [realProjectiveAffineCubicDerivative_zero_apply]
    by_cases hj : u j = 0
    · have h := hv j (hActive j hj)
      change B v j = -target j at h
      rw [h, hj]
      simp
    · dsimp [w]
      rw [if_neg hj, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hj))]
      ring
  · have hA : Function.Injective A := realProjectiveAffineCubicDerivative_injective d t hPos ht.2 u
    have hSurj : Function.Surjective A := (A.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA
    obtain ⟨w, hw⟩ := hSurj target
    refine ⟨(0, w), ?_⟩
    change A w - B 0 = target
    rwa [map_zero, sub_zero]

end

end Uniruledness.AbelianCover
