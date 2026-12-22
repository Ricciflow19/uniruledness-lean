import Uniruledness.AbelianCover.CotangentCechPreimagePullback
import Uniruledness.AbelianCover.CotangentCechRefinementNaturality

/-!
# Cotangent Čech pullback commutes with refinement of the cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable (p : Y ⟶ X) (U : I → X.Opens) (V : J → X.Opens)
variable (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))

private abbrev U' := fun i => p ⁻¹ᵁ U i
private abbrev V' := fun j => p ⁻¹ᵁ V j
private abbrev onBase (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} K) := (TopologicalSpace.Opens.map p.base).op ⋙ P
private abbrev hρ' (j : J) : V' p V j ≤ U' p U (ρ j) := p.preimage_mono (hρ j)

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cechPreimageEquivOne_refinement (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} K)
    (x : ModulePresheafCechOne (onBase p P) U) :
    cechPreimageEquivOne p P V ((modulePresheafCechRefinement (onBase p P) U V ρ hρ).τ₂ x) =
      (modulePresheafCechRefinement P (U' p U) (V' p V) ρ (hρ' p U V ρ hρ)).τ₂
        (cechPreimageEquivOne p P U x) := by
  funext j k
  let S : Finset I := {ρ j, ρ k}
  let T : Finset J := {j, k}
  have hL : T.inf V ≤ S.inf U := by
    rw [show S.inf U = U (ρ j) ⊓ U (ρ k) from by simp [S]]
    exact le_inf ((Finset.inf_le (show j ∈ T by simp [T])).trans (hρ j))
      ((Finset.inf_le (show k ∈ T by simp [T])).trans (hρ k))
  let eU := schemePreimage_cechInf p U S
  let eV := schemePreimage_cechInf p V T
  have hR : T.inf (V' p V) ≤ S.inf (U' p U) :=
    eV.symm.le.trans ((p.preimage_mono hL).trans eU.le)
  let a := (TopologicalSpace.Opens.map p.base).op.map (homOfLE hL).op
  let b := (homOfLE hR).op
  let c := eqToHom (congrArg op eU)
  let d := eqToHom (congrArg op eV)
  change P.map d (P.map a (x (ρ j) (ρ k))) = P.map b (P.map c (x (ρ j) (ρ k)))
  let z := x (ρ j) (ρ k)
  calc
    _ = P.map (a ≫ d) z := (ConcreteCategory.congr_hom (P.map_comp a d) z).symm
    _ = P.map (c ≫ b) z := congrArg (fun m => P.map m z) (Subsingleton.elim (a ≫ d) (c ≫ b))
    _ = _ := ConcreteCategory.congr_hom (P.map_comp c b) z

set_option maxHeartbeats 8200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling cotangent classes back and refining produces the same
first Čech class as refining first and then pulling back. -/
theorem schemeCotangentCechHOnePullback_refinement
    (f : X ⟶ Spec (CommRingCat.of K)) (x : ModulePresheafCechHOne (schemeCotangentPresheaf K f) U) :
    schemeCotangentCechHOnePullback (K := K) (p := p) (U := V) (f := f)
      (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ x) =
      modulePresheafCechRefinementHOne (schemeCotangentPresheaf K (p ≫ f)) (U' p U) (V' p V) ρ
        (hρ' p U V ρ hρ) (schemeCotangentCechHOnePullback (K := K) (p := p) (U := U) (f := f) x) := by
  let P := schemeCotangentPresheaf K f
  let Q := schemeCotangentPresheaf K (p ≫ f)
  let η := schemeCotangentPresheafPullback K f p
  let R := modulePresheafCechRefinement P U V ρ hρ
  let R' := modulePresheafCechRefinement Q (U' p U) (V' p V) ρ (hρ' p U V ρ hρ)
  let F := schemeCotangentPresheafCechPullback K f p U ≫ cechPreimageComparison p Q U
  let F' := schemeCotangentPresheafCechPullback K f p V ≫ cechPreimageComparison p Q V
  have hOne : (R ≫ F').τ₂ = (F ≫ R').τ₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change cechPreimageEquivOne p Q V ((modulePresheafCechMap η V).τ₂ (R.τ₂ z)) =
      R'.τ₂ (cechPreimageEquivOne p Q U ((modulePresheafCechMap η U).τ₂ z))
    rw [← modulePresheafCechRefinement_natural_one U V ρ hρ η z]
    exact cechPreimageEquivOne_refinement p U V ρ hρ Q ((modulePresheafCechMap η U).τ₂ z)
  have h := (modulePresheafCechHOneMap_comp R F').symm.trans
    ((modulePresheafCechHOneMap_eq_of_one_eq (R ≫ F') (F ≫ R') hOne).trans
      (modulePresheafCechHOneMap_comp F R'))
  exact DFunLike.congr_fun h x

end

end Uniruledness.AbelianCover
