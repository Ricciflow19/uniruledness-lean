import Uniruledness.AbelianCover.FiniteTypeCurveTranscendenceDimension
import Uniruledness.AbelianCover.ClosedImmersionReducedLift
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The reduced closure of an affine line in an open chart of a scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Scheme.Pullback
open Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {X A : Scheme.{u}} [IsNoetherian X]
variable (j : A ⟶ X) [IsOpenImmersion j]
variable (i : Spec (CommRingCat.of (Polynomial K)) ⟶ A) [IsClosedImmersion i]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The closure of a closed affine line in an ambient open chart has
a reduced integral closed scheme structure and contains that line
as an actual open subscheme. -/
theorem exists_affineLine_integralClosedCompletion :
    ∃ (C : Scheme.{u}) (c : C ⟶ X) (l : Spec (CommRingCat.of (Polynomial K)) ⟶ C),
      IsIntegral C ∧ IsNoetherian C ∧ IsClosedImmersion c ∧ IsOpenImmersion l ∧ l ≫ c = i ≫ j := by
  let L := Spec (CommRingCat.of (Polynomial K))
  let η := genericPoint L
  let z := j (i η)
  let S : Closeds X := ⟨closure ({z} : Set X), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let C := I.subscheme
  let c := I.subschemeι
  have hRange : Set.range c = closure ({z} : Set X) := Scheme.IdealSheafData.range_subschemeι I
  have hIrred : IsIrreducible (Set.range c) := by
    rw [hRange]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace (Set.range c) := Subtype.irreducibleSpace hIrred
  let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
  letI : IsIntegral C := (isIntegral_iff_irreducibleSpace_and_isReduced C).mpr
    ⟨e.irreducibleSpace_iff.mpr inferInstance,vanishingSubscheme_isReduced S⟩
  letI : IsClosedImmersion c := inferInstance
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  letI : IsNoetherian C := AlgebraicGeometry.IsNoetherian.mk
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
        (((genericPoint_spec L).specializes (Set.mem_univ v)).map i.continuous)
  have hEq : Set.range k = Set.range i := by
    rw [hSet,hRange,← hClosure]
    have h := j.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image ({i η} : Set A)
    rw [Set.image_singleton] at h
    exact h.symm
  obtain ⟨r,hr⟩ := closedImmersion_exists_lift_of_range_subset k i hEq.ge
  letI : IsClosedImmersion (r ≫ k) := hr.symm ▸ inferInstanceAs (IsClosedImmersion i)
  letI : IsClosedImmersion r := IsClosedImmersion.of_comp r k
  letI : Surjective r := ⟨fun b => by
    have h : k b ∈ Set.range i := hEq ▸ Set.mem_range_self b
    obtain ⟨v,hv⟩ := h
    have he := (congrArg (fun t : L ⟶ A => t v) hr).trans hv
    exact ⟨v,k.isClosedEmbedding.injective he⟩⟩
  letI : IsIso r := isIso_of_isClosedImmersion_of_surjective r
  refine ⟨C,c,r ≫ m,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hr]

end

end Uniruledness.AbelianCover
