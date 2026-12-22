import Uniruledness.AbelianCover.CircleSurgeryCapNormalDisk
import Uniruledness.AbelianCover.NormalizationWallSphereDiskCharts

/-! In inverse affine coordinates the dual sphere has a fixed smooth
immersed outer collar, parametrized by complex inversion in the cap. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

/-- The portion of the inverse affine chart contained in the
interior of the other closed disk. -/
def dualSphereOuterAnnulus : Opens ℂ := ⟨{z | 1 < ‖z‖}, isOpen_lt continuous_const continuous_norm⟩

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 7500000 in
/-- If a continuous sphere agrees on its first closed disk with the
marked cap disk, its inverse affine expression on the outer annulus
is smooth, injective, and immersed. -/
theorem dualSphere_outerAffine_smooth_immersion [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (F : C(OnePoint ℂ, Y))
    (hF : ∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q hr hrb i z) :
    let f := F.comp complexSphereInverseAffineChart
    ContMDiffOn (J ℂ) (H n) ∞ f (dualSphereOuterAnnulus : Set ℂ) ∧
      InjOn f (dualSphereOuterAnnulus : Set ℂ) ∧
      ∀ z ∈ (dualSphereOuterAnnulus : Set ℂ), Injective (mfderiv (J ℂ) (H n) f z) := by
  let O := dualSphereOuterAnnulus
  let X := circleSurgeryComplexDisk b
  let f := F.comp complexSphereInverseAffineChart
  have hNZ (z : O) : z.val ≠ 0 := fun h => (show ¬ 1 < ‖z.val‖ by simp [h]) z.property
  have hInvNorm (z : O) : ‖z.val⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ z.property.le
  let v (z : O) : X := ⟨r • z.val⁻¹, mem_ball_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (hInvNorm z)).trans_lt hrb)⟩
  let k := S.capNormalDisk i q
  have hfk (z : O) : f z.val = k (v z) := by
    let w : D := ⟨z.val⁻¹, mem_closedBall_zero_iff.mpr (hInvNorm z)⟩
    change F (complexSphereInverseAffineChart z.val) = _
    rw [complexSphereInverseAffineChart_apply, ite_eq_right (hNZ z)]
    exact hF w
  have hvS : ContMDiff (J ℂ) (J ℂ) ∞ (fun z : O => (v z).val) := by
    change ContMDiff (J ℂ) (J ℂ) ∞ (fun z : O => r • z.val⁻¹)
    intro z
    have hzInv : ContMDiffAt (J ℂ) (J ℂ) ∞ (fun w : ℂ => r • w⁻¹) z.val :=
      ((contDiffAt_const (c := r)).smul (contDiffAt_inv ℝ (hNZ z))).contMDiffAt
    exact hzInv.comp z (contMDiff_subtype_val (U := O) (I := J ℂ) (n := ∞) z)
  have hv : ContMDiff (J ℂ) (J ℂ) ∞ v :=
    (ContMDiff.subtypeVal_comp_iff X v).mp hvS
  obtain ⟨hk, hkImm⟩ := S.capNormalDisk_smooth_immersion i q
  have hs : ContMDiff (J ℂ) (H n) ∞ (fun z : O => f z.val) :=
    (hk.comp hv).congr hfk
  have hD (z : O) : ContMDiffAt (J ℂ) (H n) ∞ f z.val :=
    (contMDiffAt_subtype_iff (U := O) (x := z)).mp (hs z)
  let w (z : X) : ℂ := r • z.val⁻¹
  have hvInv (z : O) : w (v z) = z.val := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change r • (r • z.val⁻¹ : ℂ)⁻¹ = z.val
    simp only [Complex.real_smul]
    field_simp [hr', hNZ z]
  have hvInj : Injective v := fun x y he => Subtype.ext
    ((hvInv x).symm.trans ((congrArg w he).trans (hvInv y)))
  have hvDer (z : O) : Injective (mfderiv (J ℂ) (J ℂ) v z) := by
    have hv₀ : (v z).val ≠ 0 := smul_ne_zero hr.ne' (inv_ne_zero (hNZ z))
    have hw : ContMDiffAt (J ℂ) (J ℂ) ∞ w (v z) := by
      change ContMDiffAt (J ℂ) (J ℂ) ∞ (fun y : X => r • y.val⁻¹) (v z)
      have hInv : ContMDiffAt (J ℂ) (J ℂ) ∞ (fun y : ℂ => r • y⁻¹) (v z).val :=
        ((contDiffAt_const (c := r)).smul (contDiffAt_inv ℝ hv₀)).contMDiffAt
      exact hInv.comp (v z) (contMDiff_subtype_val (U := X) (I := J ℂ) (n := ∞) (v z))
    have hwv : w ∘ v = (Subtype.val : O → ℂ) := funext hvInv
    obtain ⟨L, hL⟩ := ((isLocalDiffeomorph_opensInclusion (I := J ℂ) O) z).isInvertible_mfderiv (by simp)
    have hComp := mfderiv_comp z (hw.mdifferentiableAt (by simp)) ((hv z).mdifferentiableAt (by simp))
    rw [hwv, ← hL] at hComp
    intro x y he
    apply L.injective
    change (L : TangentSpace (J ℂ) z →L[ℝ] TangentSpace (J ℂ) z.val) x =
      (L : TangentSpace (J ℂ) z →L[ℝ] TangentSpace (J ℂ) z.val) y
    rw [hComp]
    exact congrArg (mfderiv (J ℂ) (J ℂ) w (v z)) he
  refine ⟨fun z hz => (hD ⟨z, hz⟩).contMDiffWithinAt, ?_, ?_⟩
  · intro x hx y hy he
    have hxy : k (v ⟨x, hx⟩) = k (v ⟨y, hy⟩) :=
      (hfk ⟨x, hx⟩).symm.trans (he.trans (hfk ⟨y, hy⟩))
    exact congrArg Subtype.val (hvInj (S.capNormalDisk_injective i q hxy))
  · intro z hz
    let z' : O := ⟨z, hz⟩
    have hImmK : Injective (mfderiv (J ℂ) (H n) (k ∘ v) z') := by
      rw [mfderiv_comp z' ((hk (v z')).mdifferentiableAt (by simp))
        ((hv z').mdifferentiableAt (by simp))]
      exact (hkImm (v z')).comp (hvDer z')
    have hEq : k ∘ v = f ∘ (Subtype.val : O → ℂ) := funext (fun y => (hfk y).symm)
    rw [hEq, mfderiv_comp z' ((hD z').mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (U := O) (I := J ℂ) (n := ∞) z').mdifferentiableAt (by simp))] at hImmK
    obtain ⟨L, hL⟩ := ((isLocalDiffeomorph_opensInclusion (I := J ℂ) O) z').isInvertible_mfderiv (by simp)
    rw [← hL] at hImmK
    intro x y he
    obtain ⟨x', rfl⟩ := L.surjective x
    obtain ⟨y', rfl⟩ := L.surjective y
    exact congrArg L (hImmK he)

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
