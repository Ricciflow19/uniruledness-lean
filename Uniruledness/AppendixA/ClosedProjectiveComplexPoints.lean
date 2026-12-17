import Uniruledness.AppendixA.ClosedAffineComplexPoints
import Uniruledness.AppendixA.ComplexProjectiveCompactness
import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology
import Uniruledness.AppendixA.ProjectiveFieldPointsCoordinates

/-!
# Compact complex points of a closed projective subscheme
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Limits Set
open scoped LinearAlgebra.Projectivization

noncomputable section

variable (I : Type) [DecidableEq I] [Fintype I]

private abbrev V := I → ℂ
private abbrev P := ℙ ℂ (V I)
private abbrev Y := polynomialProjectiveSpace I ℂ
private abbrev C := Spec (CommRingCat.of ℂ)

private theorem nonzero_coordinate (w : V I) (hw : w ≠ 0) : ∃ i, w i ≠ 0 := by
  by_contra! h
  exact hw (funext h)

/-- The `ℂ`-valued scheme point represented by a line in the
ordinary complex projectivization. -/
def complexProjectiveSchemePoint (q : P I) : C ⟶ Y I :=
  polynomialProjectivePoint ℂ q.rep (Classical.choose_spec (nonzero_coordinate I q.rep q.rep_ne_zero))

theorem complexProjectiveSchemePoint_over_ground (q : P I) :
    complexProjectiveSchemePoint I q ≫ polynomialProjectiveStructureMap I ℂ = 𝟙 C := by
  unfold complexProjectiveSchemePoint
  rw [polynomialProjectivePoint_comp_structureMap]
  simp

set_option maxRecDepth 3072 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem complexProjectiveSchemePoint_mk (w : V I) (hw : w ≠ 0) {i : I} (hi : w i ≠ 0) :
    complexProjectiveSchemePoint I (Projectivization.mk ℂ w hw) = polynomialProjectivePoint ℂ w hi := by
  let q := Projectivization.mk ℂ w hw
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ q.rep w q.rep_ne_zero hw).mp
    (Projectivization.mk_rep q)
  unfold complexProjectiveSchemePoint
  apply (polynomialProjectivePoint_eq_iff_scalar ℂ _ _ _ _).mpr
  refine ⟨↑u⁻¹, Units.ne_zero _, fun j => ?_⟩
  have h : q.rep j = (u : ℂ) * w j := (congrFun hu j).symm
  rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The topological affine chart parametrization agrees on the nose
with the evaluation morphism into the actual scheme chart. -/
theorem complexProjectiveSchemePoint_coordinate (i : I) (z : {j : I // j ≠ i} → ℂ) :
    complexProjectiveSchemePoint I (complexProjectiveCoordinateMap i z) =
      complexAffinePoint z ≫ projectiveCoordinateInclusion ℂ i := by
  unfold complexProjectiveCoordinateMap
  rw [complexProjectiveSchemePoint_mk I _ _ (i := i) (by simp [complexProjectiveChartVector]),
    polynomialProjectivePoint_eq_coordinateInclusion ℂ _ _ i (by simp [complexProjectiveChartVector])]
  have h : (fun k : {j : I // j ≠ i} =>
      complexProjectiveChartVector i z k.val / complexProjectiveChartVector i z i) = z := by
    funext k
    simp [complexProjectiveChartVector, k.property]
  rw [h]
  rfl

/-- The set of projective complex points which lift to the given
closed subscheme. -/
def projectiveComplexPointImage {X : Scheme} (f : X ⟶ Y I) : Set (P I) :=
  {q | ∃ x : C ⟶ X, x ≫ f = complexProjectiveSchemePoint I q}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projectiveComplexPointImage_preimage {X : Scheme} (f : X ⟶ Y I) (i : I) :
    complexProjectiveCoordinateMap i ⁻¹' projectiveComplexPointImage I f =
      {z | ∃ x : C ⟶ pullback f (projectiveCoordinateInclusion ℂ i),
        x ≫ pullback.snd f (projectiveCoordinateInclusion ℂ i) = complexAffinePoint z} := by
  ext z
  let j := projectiveCoordinateInclusion ℂ i
  change (∃ x : C ⟶ X, x ≫ f = complexProjectiveSchemePoint I (complexProjectiveCoordinateMap i z)) ↔ _
  rw [complexProjectiveSchemePoint_coordinate]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨pullback.lift x (complexAffinePoint z) hx, pullback.lift_snd _ _ _⟩
  · rintro ⟨x, hx⟩
    refine ⟨x ≫ pullback.fst f j, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed algebraic subscheme of projective space gives a closed
subset in the ordinary complex projective topology. -/
theorem projectiveComplexPointImage_isClosed {X : Scheme} (f : X ⟶ Y I) [IsClosedImmersion f] :
    IsClosed (projectiveComplexPointImage I f) := by
  let T := projectiveComplexPointImage I f
  have hChart (i : I) : IsClosed (complexProjectiveCoordinateMap i ⁻¹' T) := by
    rw [show complexProjectiveCoordinateMap i ⁻¹' T =
      _ from projectiveComplexPointImage_preimage I f i]
    exact complexAffinePoints_closedImmersion_isClosed (pullback.snd f (projectiveCoordinateInclusion ℂ i))
  have hUnion : Tᶜ = ⋃ i : I, complexProjectiveCoordinateMap i '' (complexProjectiveCoordinateMap i ⁻¹' T)ᶜ := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, z, hz⟩ := complexProjectiveCoordinateMap_exists q
      exact Set.mem_iUnion.mpr ⟨i, z, fun h => hq (hz ▸ h), hz⟩
    · intro hq
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hq
      exact hz
  apply isOpen_compl_iff.mp
  change IsOpen Tᶜ
  rw [hUnion]
  exact isOpen_iUnion (fun i =>
    (complexProjectiveCoordinateMap_isOpenEmbedding i).isOpenMap _ (hChart i).isOpen_compl)

/-- The complex points of a closed projective subscheme are compact
in the topology induced by that projective embedding. -/
theorem projectiveComplexPointImage_isCompact {X : Scheme} (f : X ⟶ Y I) [IsClosedImmersion f] :
    IsCompact (projectiveComplexPointImage I f) := by
  letI : CompactSpace (P I) := complexProjectivization_compactSpace I
  exact (projectiveComplexPointImage_isClosed I f).isCompact

end

end Uniruledness.AppendixA
