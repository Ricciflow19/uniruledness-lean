import Uniruledness.AbelianCover.CliffordSpinLinearAction
import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-! Functoriality of the Clifford Spin construction under quadratic
isometries, including isometric inclusions. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {Q : QuadraticForm ℝ V} {P : QuadraticForm ℝ W}

/-- A Clifford map of quadratic spaces commutes with Clifford conjugation. -/
theorem cliffordMap_star (f : Q →qᵢ P) (a : CliffordAlgebra Q) :
    CliffordAlgebra.map f (star a) = star (CliffordAlgebra.map f a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [CliffordAlgebra.star_def']
  | ι v => simp [CliffordAlgebra.star_def']
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The Clifford map restricts to the even subalgebras. -/
theorem cliffordMap_mem_even (f : Q →qᵢ P) {a : CliffordAlgebra Q} (ha : a ∈ even Q) :
    CliffordAlgebra.map f a ∈ even P := by
  induction a, ha using even_induction Q with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (even P).algebraMap_mem r
  | add a b ha hb ha' hb' =>
    rw [map_add]
    exact (even P).add_mem ha' hb'
  | ι_mul_ι_mul u v a ha ih =>
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι]
    exact (even P).mul_mem (ι_mul_ι_mem_evenOdd_zero P _ _) ih

private theorem cliffordMap_mem_lipschitz (f : Q →qᵢ P) (a : (CliffordAlgebra Q)ˣ)
    (ha : a ∈ lipschitzGroup Q) :
    Units.map (CliffordAlgebra.map f).toMonoidHom a ∈ lipschitzGroup P := by
  let F := Units.map (CliffordAlgebra.map f).toMonoidHom
  have h : lipschitzGroup Q ≤ (lipschitzGroup P).comap F := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro b ⟨v, hv⟩
    apply Subgroup.subset_closure
    refine ⟨f v, ?_⟩
    change ι P (f v) = CliffordAlgebra.map f b.val
    rw [← hv, map_apply_ι]
  exact h ha

/-- Quadratic isometries carry Spin elements to Spin elements. -/
theorem cliffordMap_mem_spin (f : Q →qᵢ P) {a : CliffordAlgebra Q} (ha : a ∈ spinGroup Q) :
    CliffordAlgebra.map f a ∈ spinGroup P := by
  refine spinGroup.mem_iff.mpr ⟨pinGroup.mem_iff.mpr ⟨?_, ?_⟩,
    cliffordMap_mem_even f (spinGroup.mem_even ha)⟩
  · obtain ⟨u, hu, rfl⟩ := pinGroup.mem_lipschitzGroup (spinGroup.mem_pin ha)
    exact ⟨Units.map (CliffordAlgebra.map f).toMonoidHom u, cliffordMap_mem_lipschitz f u hu, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [← cliffordMap_star, ← map_mul, spinGroup.star_mul_self_of_mem ha, map_one]
    · rw [← cliffordMap_star, ← map_mul, spinGroup.mul_star_self_of_mem ha, map_one]

/-- The homomorphism of Spin groups induced by a quadratic isometry. -/
def cliffordSpinMap (f : Q →qᵢ P) : spinGroup Q →* spinGroup P where
  toFun a := ⟨CliffordAlgebra.map f a.val, cliffordMap_mem_spin f a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- An isometry equivalence identifies the even Clifford algebras. -/
def cliffordEvenEquiv (f : Q.IsometryEquiv P) : even Q ≃ₐ[ℝ] even P :=
  (equivOfIsometry f).subalgebraMap (even Q) |>.trans
    (Subalgebra.equivOfEq _ _ (by
      apply le_antisymm
      · rintro a ⟨b, hb, rfl⟩
        exact cliffordMap_mem_even f.toIsometry hb
      · intro a ha
        refine ⟨equivOfIsometry f.symm a, cliffordMap_mem_even f.symm.toIsometry ha, ?_⟩
        change equivOfIsometry f (equivOfIsometry f.symm a) = a
        rw [← equivOfIsometry_symm, AlgEquiv.apply_symm_apply]))

end

end Uniruledness.AbelianCover
