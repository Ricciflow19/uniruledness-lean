import Uniruledness.AbelianCover.ReducedPointClosure
import Uniruledness.AbelianCover.ClosedImmersionReducedLift

/-!
# Closing an integral closed subscheme of an open chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Scheme.Pullback

noncomputable section

universe u

variable {X A Y : Scheme.{u}} [IsNoetherian X] [IsIntegral Y]
variable (j : A ⟶ X) [IsOpenImmersion j]
variable (i : Y ⟶ A) [IsClosedImmersion i]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduced closure of a closed integral subscheme inside an
open chart contains that closed subscheme as its actual open chart. -/
theorem exists_integralOpenChartCompletion :
    let z := j (i (genericPoint Y))
    ∃ l : Y ⟶ reducedPointClosure X z,
      IsOpenImmersion l ∧ l ≫ reducedPointClosureInclusion X z = i ≫ j := by
  let η := genericPoint Y
  let z := j (i η)
  let C := reducedPointClosure X z
  let c := reducedPointClosureInclusion X z
  letI : IsIntegral C := reducedPointClosure_isIntegral X z
  letI : IsNoetherian C := reducedPointClosure_isNoetherian X z
  let B := pullback j c
  let k : B ⟶ A := pullback.fst j c
  let m : B ⟶ C := pullback.snd j c
  letI : IsClosedImmersion k := inferInstance
  letI : IsOpenImmersion m := inferInstance
  letI : IsReduced B := isReduced_of_isOpenImmersion m
  have hSet : Set.range k = j ⁻¹' Set.range c := by
    ext y
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨m b, (congrArg (fun r : B ⟶ X => r b) (pullback.condition (f := j) (g := c))).symm⟩
    · rintro ⟨v,hv⟩
      obtain ⟨b,hb,_⟩ := exists_preimage_pullback y v hv.symm
      exact ⟨b,hb⟩
  have hClosure : closure ({i η} : Set A) = Set.range i := by
    apply le_antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨η,rfl⟩) i.isClosedEmbedding.isClosed_range
    · rintro _ ⟨v,rfl⟩
      exact specializes_iff_mem_closure.mp
        (((genericPoint_spec Y).specializes (Set.mem_univ v)).map i.continuous)
  have hEq : Set.range k = Set.range i := by
    rw [hSet,reducedPointClosure_range,← hClosure]
    have h := j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image ({i η} : Set A)
    rw [Set.image_singleton] at h
    exact h.symm
  obtain ⟨r,hr⟩ := closedImmersion_exists_lift_of_range_subset k i hEq.ge
  letI : IsClosedImmersion (r ≫ k) := hr.symm ▸ inferInstanceAs (IsClosedImmersion i)
  letI : IsClosedImmersion r := IsClosedImmersion.of_comp r k
  letI : Surjective r := ⟨fun b => by
    have h : k b ∈ Set.range i := hEq ▸ Set.mem_range_self b
    obtain ⟨v,hv⟩ := h
    have he := (congrArg (fun t : Y ⟶ A => t v) hr).trans hv
    exact ⟨v,k.isClosedEmbedding.injective he⟩⟩
  letI : IsIso r := isIso_of_isClosedImmersion_of_surjective r
  refine ⟨r ≫ m,inferInstance,?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hr]

/-- The open completion chart has exactly the portion of the closed
completion lying inside the original ambient chart as its image. -/
theorem integralOpenChartCompletion_range
    {C : Scheme.{u}} (c : C ⟶ X)
    (l : Y ⟶ C) [IsOpenImmersion l]
    (h : l ≫ c = i ≫ j)
    (hRange : Set.range c = closure ({j (i (genericPoint Y))} : Set X))
    [IsClosedImmersion c] : Set.range l = c ⁻¹' Set.range j := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨i v, (congrArg (fun f : Y ⟶ X => f v) h).symm⟩
  · rintro ⟨a,ha⟩
    have ha' : j a ∈ closure ({j (i (genericPoint Y))} : Set X) := by
      rw [← hRange,ha]
      exact Set.mem_range_self y
    have hc := j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image
      ({i (genericPoint Y)} : Set A)
    rw [Set.image_singleton] at hc
    have ha'' : a ∈ closure ({i (genericPoint Y)} : Set A) := hc.symm ▸ ha'
    have hSub : closure ({i (genericPoint Y)} : Set A) ⊆ Set.range i :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨_,rfl⟩) i.isClosedEmbedding.isClosed_range
    obtain ⟨v,hv⟩ := hSub ha''
    refine ⟨v,c.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : Y ⟶ X => f v) h).trans ((congrArg j hv).trans ha)

end

end Uniruledness.AbelianCover
