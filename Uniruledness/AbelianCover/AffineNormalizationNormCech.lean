import Uniruledness.AbelianCover.AffineNormalizationNormDLog
import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.CotangentCechUnitTransitions

/-!
# Norms of affine Čech transition cocycles
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
  [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))
variable {I : Type} [DecidableEq I] (W : I → X.Opens)

private abbrev normSource := normalizationSectionsOverBase K X L f
private abbrev normTarget := schemeSectionsOver K f

variable (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf W))
variable (hN : ∀ T : Finset I, T.Nonempty → Nonempty ↥(show X.Opens from T.inf W))
variable (hIC : ∀ T : Finset I, T.Nonempty → IsIntegrallyClosed Γ(X, T.inf W))

set_option backward.isDefEq.respectTransparency false in
private def normalizationNormCechUnit (T : Finset I) (hT : T.Nonempty) :
    CechSectionUnit (normSource K X L f) W T →* CechSectionUnit (normTarget K X f) W T := by
  exact @affineNormalizationNormUnit X _ L _ _ _ (T.inf W) (hA T hT) (hN T hT) (hIC T hT)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationNormCechUnit_restrict {J T : Finset I} (h : J ⊆ T)
    (hJ : J.Nonempty) (hT : T.Nonempty) (a : CechSectionUnit (normSource K X L f) W J) :
    cechSectionUnitRes (normTarget K X f) W h (normalizationNormCechUnit K X L f W hA hN hIC J hJ a) =
      normalizationNormCechUnit K X L f W hA hN hIC T hT
        (cechSectionUnitRes (normSource K X L f) W h a) := by
  letI : Nonempty ↥(show X.Opens from J.inf W) := hN J hJ
  letI : IsIntegrallyClosed Γ(X, J.inf W) := hIC J hJ
  letI : Nonempty ↥(show X.Opens from T.inf W) := hN T hT
  letI : IsIntegrallyClosed Γ(X, T.inf W) := hIC T hT
  exact affineNormalizationNormUnit_restrict X L (J.inf W) (hA J hJ) (T.inf W) (hA T hT)
    (Finset.le_inf fun _ hi => Finset.inf_le (h hi)) a

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Norms of transition units on the affine preimages give a transition
cocycle on the base with the same pair and triple intersections. -/
def normalizationNormCechTransitions (c : CechUnitTransitions (normSource K X L f) W) :
    CechUnitTransitions (normTarget K X f) W where
  unit i j := normalizationNormCechUnit K X L f W hA hN hIC {i, j} ⟨i, by simp⟩ (c.unit i j)
  cocycle i j k := by
    let T : Finset I := {i, j, k}
    let hT : T.Nonempty := ⟨i, by simp [T]⟩
    rw [normalizationNormCechUnit_restrict K X L f W hA hN hIC (J := {i, j}) (T := T) (by simp [T])
        ⟨i, by simp⟩ hT,
      normalizationNormCechUnit_restrict K X L f W hA hN hIC (J := {j, k}) (T := T) (by simp [T])
        ⟨j, by simp⟩ hT,
      normalizationNormCechUnit_restrict K X L f W hA hN hIC (J := {i, k}) (T := T) (by simp [T])
        ⟨i, by simp⟩ hT,
      ← map_mul, c.cocycle i j k]

variable [IsGalois X.functionField L]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling the base norm Chern cocycle back to the normalization
gives the sum of the deck-transformed original cocycles, on each
affine overlap. -/
theorem normalizationNormCechDLog_eq_deck_sum (c : CechUnitTransitions (normSource K X L f) W) (i j : I) :
    let U := ({i, j} : Finset I).inf W
    let ρ := ((schemeSectionsOverPullback K f (fieldNormalizationMap X L)).app (op U)).hom
    cotangentOfAlgHom ρ (unitDLog K ((normalizationNormCechTransitions K X L f W hA hN hIC c).unit i j)) =
      ∑ σ : Gal(L/X.functionField),
        cotangentOfAlgHom ((normalizationSectionsOverBaseDeck K X L f σ).app (op U)).hom
          (unitDLog K (c.unit i j)) := by
  let T : Finset I := {i, j}
  let hT : T.Nonempty := ⟨i, by simp [T]⟩
  letI : Nonempty ↥(show X.Opens from T.inf W) := hN T hT
  letI : IsIntegrallyClosed Γ(X, T.inf W) := hIC T hT
  exact affineNormalizationNormUnit_dLog_eq_deck_sum X L (T.inf W) (hA T hT) K f (c.unit i j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The class of the norm Chern cocycle pulls back to the geometric
deck trace of the original first Čech class. -/
theorem normalizationNormCechClass_eq_deck_sum (c : CechUnitTransitions (normSource K X L f) W) :
    modulePresheafCechHOneMap (schemeCotangentPresheafCechPullback K f (fieldNormalizationMap X L) W)
        (cotangentCechUnitClass _ W (normalizationNormCechTransitions K X L f W hA hN hIC c)) =
      ∑ σ : Gal(L/X.functionField), modulePresheafCechHOneMap
        (modulePresheafCechMap (normalizationCotangentOverBaseDeck K X L f σ) W)
        (cotangentCechUnitClass _ W c) := by
  let P := normTarget K X f ⋙ cotangentModuleFunctor K
  let Q := normSource K X L f ⋙ cotangentModuleFunctor K
  let F := schemeCotangentPresheafCechPullback K f (fieldNormalizationMap X L) W
  let G (σ : Gal(L/X.functionField)) := modulePresheafCechMap (normalizationCotangentOverBaseDeck K X L f σ) W
  let d₀ := modulePresheafCechDifferentialZero Q W
  let d₁ := modulePresheafCechDifferentialOne Q W
  let c₀ := normalizationNormCechTransitions K X L f W hA hN hIC c
  let zBase : (modulePresheafCechDifferentialOne P W).ker :=
    ⟨cotangentCechUnitCochain _ W c₀, cotangentCechUnitCochain_closed _ W c₀⟩
  let zCover : d₁.ker := ⟨cotangentCechUnitCochain _ W c, cotangentCechUnitCochain_closed _ W c⟩
  have hz : modulePresheafCechCyclesOneMap F zBase = ∑ σ, modulePresheafCechCyclesOneMap (G σ) zCover := by
    apply Subtype.ext
    change F.τ₂.hom zBase.val = (d₁.ker.subtype) (∑ σ, modulePresheafCechCyclesOneMap (G σ) zCover)
    rw [map_sum]
    funext i j
    simp only [Finset.sum_apply]
    exact normalizationNormCechDLog_eq_deck_sum K X L f W hA hN hIC c i j
  let q := (cechOneBoundaries d₀ d₁ (modulePresheafCech_square Q W)).range.mkQ
  simp only [cotangentCechUnitClass, modulePresheafCechHOneMap_apply_mk]
  change q (modulePresheafCechCyclesOneMap F zBase) =
    ∑ σ, q (modulePresheafCechCyclesOneMap (G σ) zCover)
  rw [hz, map_sum]

end

end Uniruledness.AbelianCover
