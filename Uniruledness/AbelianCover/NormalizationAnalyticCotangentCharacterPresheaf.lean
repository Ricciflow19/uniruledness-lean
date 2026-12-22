import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDeckLaws
import Uniruledness.AbelianCover.NormalizationDeckCharacterComparison
import Uniruledness.AbelianCover.NormalizationCotangentCharacterDecomposition

/-!
# Analytic cotangent characters on the toric base
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace
open scoped BigOperators

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev f := normalizationComplexProjectionTopCat

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deck pullback is a natural endomorphism of the analytic cotangent
direct image on the ordinary complex toric base. -/
def normalizationAnalyticCotangentDirectImageDeck (g : NormalizationComplexDeckGroup) : P ⟶ P where
  app U := ModuleCat.ofHom (normalizationAnalyticCotangentDirectImageDeckPullback g (unop U))
  naturality U W a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    let U' := f.frameHom (unop U)
    let W' := f.frameHom (unop W)
    have h : W' ≤ U' := (OrderHom.ofClass f.frameHom).monotone (leOfHom a.unop)
    let hW := normalizationDeck_mapsTo_toricPreimage g (unop W)
    let hU := normalizationDeck_mapsTo_toricPreimage g (unop U)
    symm
    change holomorphicCotangentRestrict c h (normalizationAnalyticCotangentDeckPullback g U' hU b) =
      normalizationAnalyticCotangentDeckPullback g W' hW (holomorphicCotangentRestrict c h b)
    exact normalizationAnalyticCotangentDeckPullback_restrict g h hW hU b

private abbrev ScalarDeckParameter := ZMod 3 ≃+ Additive (rootsOfUnity 3 ℂ)

private abbrev deckParameter (e : ScalarDeckParameter) := normalizationComplexDeckCharacterEquiv e

/-- Index the analytic deck action by the same finite character group
used for the algebraic cotangent complex. -/
def normalizationAnalyticCotangentCharacterDeck (e : ScalarDeckParameter) (g : CoverCharacter) : P ⟶ P :=
  normalizationAnalyticCotangentDirectImageDeck ((deckParameter e).symm g).toMul

/-- The simultaneous analytic weight spaces on the toric base. -/
def normalizationAnalyticCotangentCharacterPresheaf (e : ScalarDeckParameter) (ξ : ℂ)
    (a : CoverCharacter) : (Opens Y)ᵒᵖ ⥤ ModuleCat ℂ :=
  simultaneousEigenPresheaf P (normalizationAnalyticCotangentCharacterDeck e) (cubicDeckWeight ξ a)

/-- The analytic weight spaces include naturally in the analytic
cotangent direct image. -/
def normalizationAnalyticCotangentCharacterInclusion (e : ScalarDeckParameter) (ξ : ℂ)
    (a : CoverCharacter) : normalizationAnalyticCotangentCharacterPresheaf e ξ a ⟶ P :=
  simultaneousEigenPresheafInclusion P (normalizationAnalyticCotangentCharacterDeck e) (cubicDeckWeight ξ a)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each analytic cotangent section admits a unique sum of the
twenty-seven complex character components. -/
theorem normalizationAnalyticCotangentCharacterAssembly_bijective (e : ScalarDeckParameter)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (U : (Opens Y)ᵒᵖ) :
    Function.Bijective (modulePresheafFamilyAssembly P
      (normalizationAnalyticCotangentCharacterPresheaf e ξ)
      (normalizationAnalyticCotangentCharacterInclusion e ξ) U) := by
  let A := P.obj U
  let D (g : CoverCharacter) : A →ₗ[ℂ] A := ((normalizationAnalyticCotangentCharacterDeck e g).app U).hom
  have hZero (b : A) : D 0 b = b := by
    have h : ((deckParameter e).symm 0).toMul = 1 := by rw [map_zero]; rfl
    change normalizationAnalyticCotangentDirectImageDeckPullback ((deckParameter e).symm 0).toMul
      (unop U) b = b
    rw [h]
    exact normalizationAnalyticCotangentDeckPullback_one (f.frameHom (unop U))
      (normalizationDeck_mapsTo_toricPreimage 1 (unop U)) b
  have hAdd (g h : CoverCharacter) (b : A) : D (g + h) b = D g (D h b) := by
    let g' := ((deckParameter e).symm g).toMul
    let h' := ((deckParameter e).symm h).toMul
    have he : ((deckParameter e).symm (g + h)).toMul = h' * g' := by
      rw [map_add, mul_comm h' g']
      rfl
    change normalizationAnalyticCotangentDirectImageDeckPullback ((deckParameter e).symm (g + h)).toMul
      (unop U) b = normalizationAnalyticCotangentDirectImageDeckPullback g' (unop U)
        (normalizationAnalyticCotangentDirectImageDeckPullback h' (unop U) b)
    rw [he]
    exact normalizationAnalyticCotangentDeckPullback_comp g' h' (f.frameHom (unop U))
      (normalizationDeck_mapsTo_toricPreimage g' (unop U))
      (normalizationDeck_mapsTo_toricPreimage h' (unop U))
      (normalizationDeck_mapsTo_toricPreimage (h' * g') (unop U)) b
  change Function.Bijective (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype))
  have hAssembly : (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype) :
      (∀ a : CoverCharacter, cubicDeckEigenspace D ξ a) → A) = fun v => ∑ a, (v a).val := by
    funext v
    simp only [linearFamilyAssembly_apply, Submodule.subtype_apply]
  rw [hAssembly]
  exact cubicDeckEigenspaces_assembly_bijective D hZero hAdd hξ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic cotangent Čech group on the toric base splits into its
twenty-seven analytic character Čech groups. -/
def normalizationAnalyticCotangentCechHOneCharacterDecomposition
    (e : ScalarDeckParameter) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    {I : Type} [DecidableEq I] (U : I → Opens Y) :
    ModulePresheafCechHOne P U ≃ₗ[ℂ]
      (∀ a : CoverCharacter, ModulePresheafCechHOne (normalizationAnalyticCotangentCharacterPresheaf e ξ a) U) :=
  modulePresheafCechFamilyHOneEquiv P (normalizationAnalyticCotangentCharacterPresheaf e ξ)
    (normalizationAnalyticCotangentCharacterInclusion e ξ) U
    (fun J => normalizationAnalyticCotangentCharacterAssembly_bijective e hξ (op (J.inf U)))

end

end Uniruledness.AbelianCover
