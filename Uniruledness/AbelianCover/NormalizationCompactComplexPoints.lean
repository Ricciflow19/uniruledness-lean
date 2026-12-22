import Uniruledness.AbelianCover.NormalizationProjectiveEmbedding
import Uniruledness.AppendixA.ClosedProjectiveComplexPoints

/-!
# The compact complex point space of the actual normalized cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev C := Spec (CommRingCat.of ℂ)

/-- Complex points as morphisms over the complex ground field. -/
abbrev complexSchemePoints {X : Scheme.{0}} (p : X ⟶ C) :=
  {x : C ⟶ X // x ≫ p = 𝟙 C}

variable (I : Type) [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ
private abbrev Y := polynomialProjectiveSpace I ℂ
private abbrev pY := polynomialProjectiveStructureMap I ℂ

private theorem schemePoint_over_ground (q : ℙ ℂ (V I)) :
    complexProjectiveSchemePoint I q ≫ pY I = 𝟙 C := by
  unfold complexProjectiveSchemePoint
  rw [polynomialProjectivePoint_comp_structureMap]
  simp

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary projective lines are exactly the complex scheme points
of the corresponding polynomial projective scheme. -/
def complexProjectiveSchemePointsEquiv : ℙ ℂ (V I) ≃ complexSchemePoints (pY I) :=
  Equiv.ofBijective (fun q => ⟨complexProjectiveSchemePoint I q, schemePoint_over_ground I q⟩) ⟨by
    intro a b h
    have H : complexProjectiveSchemePoint I a = complexProjectiveSchemePoint I b := congrArg Subtype.val h
    unfold complexProjectiveSchemePoint at H
    obtain ⟨c, _, hC⟩ := (polynomialProjectivePoint_eq_iff_scalar ℂ _ _ _ _).mp H
    rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b]
    exact ((Projectivization.mk_eq_mk_iff' ℂ b.rep a.rep b.rep_ne_zero a.rep_ne_zero).mpr
      ⟨c, (funext hC).symm⟩).symm, by
    intro x
    have hx : x.val ≫ pY I = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
      rw [x.property]
      simp
    obtain ⟨w, i, hi, _, hw⟩ := exists_polynomialProjectivePoint_eq ℂ x.val hx
    have hW : w ≠ 0 := by intro h; exact hi (congrFun h i)
    exact ⟨Projectivization.mk ℂ w hW, Subtype.ext
      ((complexProjectiveSchemePoint_mk I w hW hi).trans hw)⟩⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An embedding over the ground field identifies the actual points
of its source with its closed complex projective point set. -/
def projectiveComplexPointImageEquiv {X : Scheme.{0}} (p : X ⟶ C) (j : X ⟶ Y I)
    [IsClosedImmersion j] (hj : j ≫ pY I = p) :
    complexSchemePoints p ≃ projectiveComplexPointImage I j := by
  let E := complexProjectiveSchemePointsEquiv I
  let T (x : complexSchemePoints p) : complexSchemePoints (pY I) :=
    ⟨x.val ≫ j, by rw [Category.assoc, hj, x.property]⟩
  let F (x : complexSchemePoints p) : projectiveComplexPointImage I j :=
    ⟨E.symm (T x), ⟨x.val, (congrArg Subtype.val (E.apply_symm_apply (T x))).symm⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y h
    have hxy : E.symm (T x) = E.symm (T y) := congrArg Subtype.val h
    apply Subtype.ext
    exact (cancel_mono j).mp (congrArg Subtype.val (E.symm.injective hxy))
  · intro q
    obtain ⟨x, hx⟩ := q.property
    have hp : x ≫ p = 𝟙 C := by
      rw [← hj, ← Category.assoc, hx]
      exact schemePoint_over_ground I q.val
    refine ⟨⟨x, hp⟩, Subtype.ext ?_⟩
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext hx

/-- The topology on the scheme points induced by a closed projective embedding over `ℂ`. -/
def complexSchemePointsTopology {X : Scheme.{0}} (p : X ⟶ C) (j : X ⟶ Y I)
    [IsClosedImmersion j] (hj : j ≫ pY I = p) : TopologicalSpace (complexSchemePoints p) :=
  TopologicalSpace.induced (projectiveComplexPointImageEquiv I p j hj) inferInstance

/-- With the topology given by its complex projective embedding, the
actual scheme point space is compact. -/
theorem complexSchemePoints_compactSpace {X : Scheme.{0}} (p : X ⟶ C) (j : X ⟶ Y I)
    [IsClosedImmersion j] (hj : j ≫ pY I = p) :
    @CompactSpace (complexSchemePoints p) (complexSchemePointsTopology I p j hj) := by
  let e := projectiveComplexPointImageEquiv I p j hj
  letI : TopologicalSpace (complexSchemePoints p) := complexSchemePointsTopology I p j hj
  letI : CompactSpace (projectiveComplexPointImage I j) :=
    isCompact_iff_compactSpace.mp (projectiveComplexPointImage_isCompact I j)
  have he : IsInducing e := ⟨rfl⟩
  let H := e.toHomeomorphOfIsInducing he
  exact Function.Surjective.compactSpace H.symm.continuous H.symm.surjective

local instance normalizationCompactIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance normalizationCompactCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev J := ToricHomogeneousIndex × Fin 4

/-- The actual explicit Kummer threefold has a compact space of complex
points in the topology of its closed projective embedding. -/
theorem hBranchComplexKummer_compactComplexPoints :
    ∃ (j : Z ⟶ Y J) (hi : IsClosedImmersion j) (hj : j ≫ pY J = z),
      letI := hi
      @CompactSpace (complexSchemePoints z) (complexSchemePointsTopology J z j hj) := by
  obtain ⟨j, hi, hj⟩ := hBranchNormalization_has_projectiveEmbedding ℂ hBranchComplexCubeRoot_primitive
  letI := hi
  exact ⟨j, hi, hj, complexSchemePoints_compactSpace J z j hj⟩

end

end Uniruledness.AbelianCover
