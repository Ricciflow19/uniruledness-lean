import Uniruledness.AbelianCover.CubeBoundaryHomotopyExtension
import Uniruledness.AbelianCover.CircleNullHomotopy
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The boundary of the square is a circle. A map of this boundary
into a simply connected space contracts at its marked point. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval Topology

noncomputable section

private abbrev S (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem sphereMapNorm_pos (L : E ≃L[ℝ] F) (x : S E) : 0 < ‖L x.val‖ := by
  have h : x.val ≠ 0 := by
    intro hz
    have hx := mem_sphere_zero_iff_norm.mp x.property
    rw [hz, norm_zero] at hx
    exact zero_ne_one hx
  exact norm_pos_iff.mpr (fun hz => h (L.injective (hz.trans L.map_zero.symm)))

private def sphereNormalize (L : E ≃L[ℝ] F) (x : S E) : S F :=
  ⟨‖L x.val‖⁻¹ • L x.val, mem_sphere_zero_iff_norm.mpr (by
    have h := sphereMapNorm_pos L x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩

private theorem sphereNormalize_cancel (L : E ≃L[ℝ] F) (x : S E) :
    sphereNormalize L.symm (sphereNormalize L x) = x := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hL := sphereMapNorm_pos L x
  apply Subtype.ext
  change ‖L.symm (‖L x.val‖⁻¹ • L x.val)‖⁻¹ • L.symm (‖L x.val‖⁻¹ • L x.val) = x.val
  rw [map_smul, L.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
    hx, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

private theorem continuous_sphereNormalize (L : E ≃L[ℝ] F) : Continuous (sphereNormalize L) := by
  have h : Continuous (fun x : S E => L x.val) := L.continuous.comp continuous_subtype_val
  exact (((h.norm.inv₀ (fun x => (sphereMapNorm_pos L x).ne')).smul h).subtype_mk _)

/-- A continuous linear equivalence gives a radial
homeomorphism of unit spheres. -/
def continuousLinearEquivUnitSphereHomeomorph (L : E ≃L[ℝ] F) : S E ≃ₜ S F where
  toFun := sphereNormalize L
  invFun := sphereNormalize L.symm
  left_inv := sphereNormalize_cancel L
  right_inv := sphereNormalize_cancel L.symm
  continuous_toFun := continuous_sphereNormalize L
  continuous_invFun := continuous_sphereNormalize L.symm

/-- The boundary of the square is the additive circle of period
one, using radial normalization between the two norms. -/
def squareBoundaryAddCircleHomeomorph : Cube.boundary (Fin 2) ≃ₜ AddCircle (1 : ℝ) := by
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ :=
    (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by simp [Complex.finrank_real_complex])).some
  exact (cubeBoundaryToSupNormSphere (Fin 2)).trans
    ((continuousLinearEquivUnitSphereHomeomorph L.toContinuousLinearEquiv).trans
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm)

/-- The mark corresponding to zero in the additive circle. -/
def squareBoundaryMark : Cube.boundary (Fin 2) := squareBoundaryAddCircleHomeomorph.symm 0

/-- The boundary map of a square in a simply connected space is
nullhomotopic relative to the chosen mark. -/
theorem squareBoundary_homotopicRel_const_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] (f : C(Cube.boundary (Fin 2), X)) :
    f.HomotopicRel (ContinuousMap.const _ (f squareBoundaryMark)) {squareBoundaryMark} := by
  let e := squareBoundaryAddCircleHomeomorph
  let g := f.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨H⟩ := additiveCircle_homotopicRel_const_of_simplyConnected g
  let k : C(I × Cube.boundary (Fin 2), I × AddCircle (1 : ℝ)) :=
    ⟨fun q => (q.1, e q.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  let L := H.toContinuousMap.comp k
  refine ⟨{ toFun := L
            continuous_toFun := L.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    exact (H.apply_zero (e z)).trans (congrArg f (e.symm_apply_apply z))
  · intro z
    exact H.apply_one (e z)
  · intro t z hz
    have hZ : z = squareBoundaryMark := hz
    subst z
    have he : e squareBoundaryMark = 0 := e.apply_symm_apply _
    change H (t, e squareBoundaryMark) = f squareBoundaryMark
    rw [he]
    exact H.prop t 0 (mem_singleton 0)

/-- The contraction can end at any prescribed point in the
simply connected target. -/
theorem squareBoundary_homotopic_const_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (f : C(Cube.boundary (Fin 2), X)) (x : X) :
    f.Homotopic (ContinuousMap.const _ x) := by
  let p := PathConnectedSpace.somePath (f squareBoundaryMark) x
  refine (squareBoundary_homotopicRel_const_of_simplyConnected f).homotopic.trans ⟨?_⟩
  exact
    { toFun := fun q => p q.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ => p.source
      map_one_left := fun _ => p.target }

end

end Uniruledness.AbelianCover
