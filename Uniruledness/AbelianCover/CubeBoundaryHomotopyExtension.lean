import Uniruledness.AbelianCover.DiskCylinderBoundaryRetraction
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Group.Constructions

/-! The centered unit cube is the closed ball of the sup norm.
Its boundary therefore has the disk homotopy extension property. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval Topology

noncomputable section

variable (ι : Type*) [Fintype ι]
private abbrev V := ι → ℝ
private abbrev D := closedBall (0 : V ι) 1
private abbrev S := sphere (0 : V ι) 1

/-- Affinely center the cube to identify it with the closed unit
ball in the sup norm. -/
def cubeToSupNormDisk : (I^ι) ≃ₜ D ι where
  toFun p := ⟨fun i => 2 * (p i).val - 1, mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(p i).property.1], by linarith [(p i).property.2]⟩))⟩
  invFun p i := ⟨(p.val i + 1) / 2, by
    have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp p.property) i
    rw [Real.norm_eq_abs, abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  left_inv p := funext fun i => Subtype.ext (by change (2 * (p i).val - 1 + 1) / 2 = (p i).val; ring)
  right_inv p := Subtype.ext (funext fun i => by change 2 * ((p.val i + 1) / 2) - 1 = p.val i; ring)
  continuous_toFun := (continuous_pi fun i => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk _

/-- The cubical boundary becomes the unit sphere under centering. -/
theorem cubeToSupNormDisk_unitNorm_iff (p : I^ι) :
    ‖(cubeToSupNormDisk ι p).val‖ = 1 ↔ p ∈ Cube.boundary ι := by
  have hLe := mem_closedBall_zero_iff.mp (cubeToSupNormDisk ι p).property
  constructor
  · intro h
    by_contra! h'
    have h' : ∀ i, p i ≠ 0 ∧ p i ≠ 1 := fun i =>
      ⟨fun hi => h' ⟨i, Or.inl hi⟩, fun hi => h' ⟨i, Or.inr hi⟩⟩
    have hLt : ‖(cubeToSupNormDisk ι p).val‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro i
      change ‖2 * (p i).val - 1‖ < 1
      rw [Real.norm_eq_abs, abs_lt]
      have h0 : 0 < (p i).val := lt_of_le_of_ne (p i).property.1 (fun h => (h' i).1 (Subtype.ext h.symm))
      have h1 : (p i).val < 1 := lt_of_le_of_ne (p i).property.2 (fun h => (h' i).2 (Subtype.ext h))
      constructor <;> linarith
    exact (ne_of_lt hLt) h
  · rintro ⟨i, hi⟩
    apply le_antisymm hLe
    by_contra! h
    have hCoord := (pi_norm_lt_iff zero_lt_one).mp h i
    change ‖2 * (p i).val - 1‖ < 1 at hCoord
    rcases hi with hi | hi
    · rw [hi] at hCoord
      norm_num at hCoord
    · rw [hi] at hCoord
      norm_num at hCoord

/-- The cubical boundary and the unit sphere in the sup norm
have the same topology. -/
def cubeBoundaryToSupNormSphere : Cube.boundary ι ≃ₜ S ι := by
  let e := cubeToSupNormDisk ι
  let f (p : Cube.boundary ι) : S ι := ⟨(e p.val).val, mem_sphere_zero_iff_norm.mpr
    ((cubeToSupNormDisk_unitNorm_iff ι p.val).mpr p.property)⟩
  let g (z : S ι) : Cube.boundary ι := ⟨e.symm (sphereToClosedUnitDisk (V ι) z), by
    have h := mem_sphere_zero_iff_norm.mp z.property
    apply (cubeToSupNormDisk_unitNorm_iff ι _).mp
    change ‖(e (e.symm (sphereToClosedUnitDisk (V ι) z))).val‖ = 1
    rw [e.apply_symm_apply]
    exact h⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun z => Subtype.ext (congrArg (fun q : D ι => q.val)
        (e.apply_symm_apply (sphereToClosedUnitDisk (V ι) z)))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have h : Continuous (fun p : Cube.boundary ι => (e p.val).val) :=
      continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)
    exact h.subtype_mk _
  · have h : Continuous (sphereToClosedUnitDisk (V ι)) := continuous_subtype_val.subtype_mk _
    exact (e.symm.continuous.comp h).subtype_mk _

/-- A homotopy specified on the boundary of a cube extends to
the interior of that cube, with the prescribed initial map. -/
theorem exists_cube_boundary_homotopy_extension {X : Type*} [TopologicalSpace X]
    (f : C(I^ι, X)) (h : C(I × Cube.boundary ι, X)) (h₀ : ∀ z, h (0, z) = f z.val) :
    ∃ F : C(I × (I^ι), X), (∀ z, F (0, z) = f z) ∧
      ∀ t (z : Cube.boundary ι), F (t, z.val) = h (t, z) := by
  let e := cubeToSupNormDisk ι
  let b := cubeBoundaryToSupNormSphere ι
  let f' := f.comp ⟨e.symm, e.symm.continuous⟩
  let w : C(I × S ι, I × Cube.boundary ι) :=
    ⟨fun q => (q.1, b.symm q.2), continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)⟩
  let h' := h.comp w
  have h₀' (z : S ι) : h' (0, z) = f' (sphereToClosedUnitDisk (V ι) z) := h₀ (b.symm z)
  obtain ⟨F, hF₀, hF⟩ := exists_disk_homotopy_extension (V ι) f' h' h₀'
  let w' : C(I × (I^ι), I × D ι) :=
    ⟨fun q => (q.1, e q.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  refine ⟨F.comp w', ?_, ?_⟩
  · intro z
    exact (hF₀ (e z)).trans (congrArg f (e.symm_apply_apply z))
  · intro t z
    change F (t, e z.val) = h (t, z)
    have he : sphereToClosedUnitDisk (V ι) (b z) = e z.val := rfl
    rw [← he, hF]
    exact congrArg (fun x : Cube.boundary ι => h (t, x)) (b.symm_apply_apply z)

end

end Uniruledness.AbelianCover
