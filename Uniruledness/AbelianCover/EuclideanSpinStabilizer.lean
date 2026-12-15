import Uniruledness.AbelianCover.EuclideanSpinOrthogonalRestriction
import Uniruledness.AbelianCover.CliffordSpinUnitWords

/-! The stabilizer of a unit vector in the Euclidean Spin group is
homeomorphic to the Spin group of its orthogonal complement. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev W (u : U E) := (ℝ ∙ u.val)ᗮ

local instance euclideanSpinStabilizerNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinStabilizerNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

private def includeUnit (u : U E) (v : U (W u)) : U E :=
  ⟨v.val.val, mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere v)⟩

omit [FiniteDimensional ℝ E] in
private theorem cliffordUnitWord_map_orthogonal (u : U E) (l : List (U (W u))) :
    CliffordAlgebra.map (euclideanOrthogonalInclusion u) (cliffordUnitWord l) =
      cliffordUnitWord (l.map (includeUnit u)) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [cliffordUnitWord_cons, List.map_cons, cliffordUnitWord_cons, map_mul,
      map_apply_ι, ih]
    rfl

private theorem orthogonalReflectionWord_fixes (u : U E) (l : List (U (W u))) :
    (((l.map (includeUnit u)).map euclideanUnitReflection).prod : E ≃ₗᵢ[ℝ] E) u.val = u.val := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    change euclideanUnitReflection (includeUnit u v)
      ((((l.map (includeUnit u)).map euclideanUnitReflection).prod : E ≃ₗᵢ[ℝ] E) u.val) = u.val
    rw [ih, euclideanUnitReflection_formula]
    have h : ⟪(includeUnit u v).val, u.val⟫_ℝ = 0 :=
      mem_orthogonal_singleton_iff_inner_left.mp v.val.property
    rw [h, mul_zero, neg_zero, zero_smul, zero_add]

/-- The Spin map from the orthogonal complement fixes the given unit vector. -/
theorem euclideanSpinMap_orthogonal_fixes (u : U E) (a : S (W u)) :
    cliffordSpinMap (euclideanOrthogonalInclusion u) a • u = u := by
  obtain ⟨l, hl, ha⟩ := cliffordSpin_exists_even_unitWord a
  let m := l.map (includeUnit u)
  obtain ⟨b, hb, hbA⟩ := euclideanUnitReflection_list_spin_lift m (by simpa [m] using hl)
  have hbF := hbA u.val
  rw [orthogonalReflectionWord_fixes u l] at hbF
  have hImage : (cliffordSpinMap (euclideanOrthogonalInclusion u) a).val = b.val ∨
      (cliffordSpinMap (euclideanOrthogonalInclusion u) a).val = -b.val := by
    change CliffordAlgebra.map (euclideanOrthogonalInclusion u) a.val = b.val ∨
      CliffordAlgebra.map (euclideanOrthogonalInclusion u) a.val = -b.val
    rw [hb]
    rcases ha with h | h
    · exact Or.inl (by rw [h, cliffordUnitWord_map_orthogonal]; rfl)
    · exact Or.inr (by rw [h, map_neg, cliffordUnitWord_map_orthogonal]; rfl)
  apply Subtype.ext
  apply euclideanClifford_vector_injective
  change ι Q (cliffordSpinLinearAction Q euclideanClifford_vector_injective
    (cliffordSpinMap (euclideanOrthogonalInclusion u) a) u.val) = ι Q u.val
  rw [cliffordSpinLinearAction_ι]
  rcases hImage with h | h
  · rwa [h]
  · simpa only [h, star_neg, neg_mul, mul_neg, neg_neg] using hbF

private theorem spin_ne_neg_self (a : S E) : a.val ≠ -a.val := by
  intro h
  have hZero : (2 : ℝ) • a.val = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h
  have ha : a.val = 0 := (smul_eq_zero.mp hZero).resolve_left two_ne_zero
  have hUnit := spinGroup.mul_star_self_of_mem a.property
  rw [ha, zero_mul] at hUnit
  exact zero_ne_one hUnit

/-- The Spin map from the orthogonal complement is injective. -/
theorem euclideanSpinMap_orthogonal_injective (u : U E) :
    Injective (cliffordSpinMap (euclideanOrthogonalInclusion u)) := by
  intro a b h
  let f := euclideanOrthogonalInclusion u
  have hAct (v : W u) : (euclideanSpinProjection a).val v = (euclideanSpinProjection b).val v := by
    apply Subtype.ext
    change f ((euclideanSpinProjection a).val v) = f ((euclideanSpinProjection b).val v)
    rw [← euclideanSpinMap_action, ← euclideanSpinMap_action, h]
  obtain ha | ha := cliffordSpin_same_euclidean_action_eq_or_neg a b (fun v => by
    rw [← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective,
      ← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective]
    exact congrArg (ι _) (hAct v))
  · exact Subtype.ext ha
  · have hVal := congrArg Subtype.val h
    change CliffordAlgebra.map f a.val = CliffordAlgebra.map f b.val at hVal
    rw [ha, map_neg] at hVal
    exact (spin_ne_neg_self (cliffordSpinMap f b) hVal.symm).elim

private theorem euclideanSpinMap_orthogonal_exists (u : U E) (w : U (W u))
    (a : MulAction.stabilizer (S E) u) :
    ∃ b : S (W u), cliffordSpinMap (euclideanOrthogonalInclusion u) b = a.val := by
  let T := euclideanSpinLinearEquiv a.val
  have hT : T u.val = u.val := congrArg Subtype.val a.property
  let R := euclideanOrthogonalRestriction u T hT
  have hR : R.toLinearMap.det = 1 :=
    (euclideanOrthogonalRestriction_det u T hT).trans (euclideanSpinProjection a.val).property.2
  obtain ⟨b, hb⟩ := cliffordSpin_lift_of_det_one R hR
  let f := euclideanOrthogonalInclusion u
  let c := cliffordSpinMap f b
  have hAction : (euclideanSpinProjection c).val.toLinearMap = (euclideanSpinProjection a.val).val.toLinearMap := by
    apply linearMap_eq_of_orthogonal_and_unit u
    · exact (congrArg Subtype.val (euclideanSpinMap_orthogonal_fixes u b)).trans hT.symm
    · intro v
      change (euclideanSpinProjection c).val (f v) = T v.val
      rw [euclideanSpinMap_action f]
      have hB : (euclideanSpinProjection b).val v = R v := euclideanClifford_vector_injective
        ((cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective b v).trans (hb v))
      rw [hB]
      rfl
  obtain hc | hc := cliffordSpin_same_euclidean_action_eq_or_neg c a.val (fun v => by
    rw [← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective,
      ← cliffordSpinLinearAction_ι _ euclideanClifford_vector_injective]
    exact congrArg (ι Q) (DFunLike.congr_fun hAction v))
  · exact ⟨b, Subtype.ext hc⟩
  · let m := euclideanSpinReflectionPair w w
    have hm : m.val = -1 := by
      change ι (negativeInnerProductForm (W u)) w.val * ι (negativeInnerProductForm (W u)) w.val = -1
      rw [ι_sq_scalar]
      simp [norm_eq_of_mem_sphere w]
    refine ⟨m * b, Subtype.ext ?_⟩
    change CliffordAlgebra.map f (m.val * b.val) = a.val.val
    rw [map_mul, hm, map_neg, map_one]
    change (-1 : A E) * c.val = a.val.val
    rw [hc, neg_one_mul, neg_neg]

/-- The stabilizer of a unit vector is the Spin group of the
orthogonal complement with its Euclidean topology. -/
def euclideanSpinStabilizerHomeomorph (u : U E) (w : U (W u)) :
    S (W u) ≃ₜ MulAction.stabilizer (S E) u := by
  let g : S (W u) → MulAction.stabilizer (S E) u := fun a =>
    ⟨cliffordSpinMap (euclideanOrthogonalInclusion u) a, euclideanSpinMap_orthogonal_fixes u a⟩
  have hg : Continuous g := (euclideanSpinMap_continuous (euclideanOrthogonalInclusion u)).subtype_mk _
  have hInject : Injective g := fun _ _ h => euclideanSpinMap_orthogonal_injective u (congrArg Subtype.val h)
  have hSurject : Surjective g := fun a =>
    (euclideanSpinMap_orthogonal_exists u w a).imp (fun _ h => Subtype.ext h)
  let : CompactSpace (S (W u)) := euclideanSpin_compactSpace w
  exact (Equiv.ofBijective g ⟨hInject, hSurject⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap

end

end Uniruledness.AbelianCover
