import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Normalization

/-!
# Relative normalization in an extension of the function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L]

/-- The map from the extension field point to the generic point of the base. -/
noncomputable def extensionGenericMap : Spec (CommRingCat.of L) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ X.fromSpecStalk (genericPoint X)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem extensionGenericMap_apply (x : Spec (CommRingCat.of L)) :
    extensionGenericMap X L x = genericPoint X := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L))
  have hx : g x = IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)) :=
    Subsingleton.elim _ _
  change X.fromSpecStalk (genericPoint X) (g x) = genericPoint X
  rw [hx, Scheme.fromSpecStalk_closedPoint]

instance extensionGenericMap_affine : IsAffineHom (extensionGenericMap X L) := by
  constructor
  intro U _
  let V := (extensionGenericMap X L) ⁻¹ᵁ U
  let x : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  change IsAffineOpen V
  by_cases hx : x ∈ V
  · have h : V = ⊤ := by
      apply top_unique
      intro y _
      exact (Subsingleton.elim y x).symm ▸ hx
    rw [h]
    exact isAffineOpen_top _
  · have h : V = ⊥ := by
      apply bot_unique
      intro y hy
      exact (hx ((Subsingleton.elim y x) ▸ hy)).elim
    rw [h]
    exact isAffineOpen_bot _

/-- The integral scheme obtained by normalizing the base in the field extension. -/
noncomputable def fieldNormalization : Scheme.{u} := (extensionGenericMap X L).normalization

/-- The structural map from the normalization to the original integral scheme. -/
noncomputable def fieldNormalizationMap : fieldNormalization X L ⟶ X :=
  (extensionGenericMap X L).fromNormalization

instance fieldNormalization_isIntegral : IsIntegral (fieldNormalization X L) :=
  inferInstanceAs (IsIntegral (extensionGenericMap X L).normalization)

instance fieldNormalizationMap_integral : IsIntegralHom (fieldNormalizationMap X L) :=
  inferInstanceAs (IsIntegralHom (extensionGenericMap X L).fromNormalization)

/-- The field point maps to the relative normalization above the base generic point. -/
noncomputable def extensionToNormalization : Spec (CommRingCat.of L) ⟶ fieldNormalization X L :=
  (extensionGenericMap X L).toNormalization

@[reassoc (attr := simp)]
theorem extensionToNormalization_comp :
    extensionToNormalization X L ≫ fieldNormalizationMap X L = extensionGenericMap X L :=
  (extensionGenericMap X L).toNormalization_fromNormalization

/-- The normalization map surjects onto the integral base. -/
theorem fieldNormalizationMap_surjective :
    Function.Surjective (fieldNormalizationMap X L) := by
  let f := fieldNormalizationMap X L
  let z := extensionToNormalization X L (IsLocalRing.closedPoint L)
  have hz : f z = genericPoint X := by
    have h := congrArg (fun g : Spec (CommRingCat.of L) ⟶ X => g (IsLocalRing.closedPoint L))
      (extensionToNormalization_comp X L)
    exact h.trans (extensionGenericMap_apply X L _)
  have hClosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hRange : ({genericPoint X} : Set X) ⊆ Set.range f :=
    Set.singleton_subset_iff.mpr ⟨z, hz⟩
  have h := closure_mono hRange
  have hGeneric : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  rw [hGeneric, hClosed.closure_eq] at h
  exact fun x => h (Set.mem_univ x)

end Uniruledness.AbelianCover
