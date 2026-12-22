import Uniruledness.AbelianCover.HolomorphicFunctionSheaf
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCharacterPresheaf

/-!
# The deck-character decomposition of holomorphic functions
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

/-- Holomorphic functions on the ordinary complex normalization. -/
def normalizationAnalyticFunctionSheaf : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of Z) :=
  holomorphicFunctionModuleSheaf c

/-- The holomorphic function sheaf pushed to the ordinary toric base. -/
def normalizationAnalyticFunctionDirectImage : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of Y) :=
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).obj normalizationAnalyticFunctionSheaf

private abbrev P := normalizationAnalyticFunctionDirectImage.obj

/-- The pointwise pullback of holomorphic functions by one deck
transformation on a preimage open. -/
def normalizationAnalyticFunctionDeckPullback (g : NormalizationComplexDeckGroup)
    (U : Opens Y) :
    holomorphicFunctions c (f.frameHom U) →ₐ[ℂ] holomorphicFunctions c (f.frameHom U) :=
  holomorphicFunctionPullback c (normalizationDeck_holomorphicAtlasChartMap g)
    (fun p => ⟨p, (normalizationComplexPoint_has_analyticChart p).choose_spec⟩)
    (normalizationDeck_mapsTo_toricPreimage g U)

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Deck pullback acts naturally on the function direct image. -/
def normalizationAnalyticFunctionDirectImageDeck (g : NormalizationComplexDeckGroup) : P ⟶ P where
  app U := ModuleCat.ofHom (normalizationAnalyticFunctionDeckPullback g (unop U)).toLinearMap
  naturality U W a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    funext x
    rfl

private abbrev ScalarDeckParameter := ZMod 3 ≃+ Additive (rootsOfUnity 3 ℂ)

/-- The analytic deck action expressed in the finite character group. -/
def normalizationAnalyticFunctionCharacterDeck (e : ScalarDeckParameter) (g : CoverCharacter) : P ⟶ P :=
  normalizationAnalyticFunctionDirectImageDeck ((normalizationComplexDeckCharacterEquiv e).symm g).toMul

/-- The character components of the analytic function direct image. -/
def normalizationAnalyticFunctionCharacterPresheaf (e : ScalarDeckParameter) (ξ : ℂ)
    (a : CoverCharacter) : (Opens Y)ᵒᵖ ⥤ ModuleCat ℂ :=
  simultaneousEigenPresheaf P (normalizationAnalyticFunctionCharacterDeck e) (cubicDeckWeight ξ a)

/-- The character components include naturally into holomorphic functions. -/
def normalizationAnalyticFunctionCharacterInclusion (e : ScalarDeckParameter) (ξ : ℂ)
    (a : CoverCharacter) : normalizationAnalyticFunctionCharacterPresheaf e ξ a ⟶ P :=
  simultaneousEigenPresheafInclusion P (normalizationAnalyticFunctionCharacterDeck e) (cubicDeckWeight ξ a)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every holomorphic function on a deck-invariant preimage splits
uniquely into its twenty-seven deck characters. -/
theorem normalizationAnalyticFunctionCharacterAssembly_bijective (e : ScalarDeckParameter)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (U : (Opens Y)ᵒᵖ) :
    Function.Bijective (modulePresheafFamilyAssembly P
      (normalizationAnalyticFunctionCharacterPresheaf e ξ)
      (normalizationAnalyticFunctionCharacterInclusion e ξ) U) := by
  let A := P.obj U
  let E := normalizationComplexDeckCharacterEquiv e
  let D (g : CoverCharacter) : A →ₗ[ℂ] A := ((normalizationAnalyticFunctionCharacterDeck e g).app U).hom
  have hZero (b : A) : D 0 b = b := by
    have h : (E.symm 0).toMul = 1 := by rw [map_zero]; rfl
    change normalizationAnalyticFunctionDeckPullback (E.symm 0).toMul (unop U) b = b
    rw [h]
    apply Subtype.ext
    funext x
    exact congrArg b.val (Subtype.ext (one_smul _ x.val))
  have hAdd (g h : CoverCharacter) (b : A) : D (g + h) b = D g (D h b) := by
    let g' := (E.symm g).toMul
    let h' := (E.symm h).toMul
    have he : (E.symm (g + h)).toMul = h' * g' := by
      rw [map_add, mul_comm h' g']
      rfl
    change normalizationAnalyticFunctionDeckPullback (E.symm (g + h)).toMul (unop U) b =
      normalizationAnalyticFunctionDeckPullback g' (unop U)
        (normalizationAnalyticFunctionDeckPullback h' (unop U) b)
    rw [he]
    apply Subtype.ext
    funext x
    exact congrArg b.val (Subtype.ext (mul_smul h' g' x.val))
  change Function.Bijective (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype))
  have hAssembly : (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype) :
      (∀ a : CoverCharacter, cubicDeckEigenspace D ξ a) → A) = fun v => ∑ a, (v a).val := by
    funext v
    simp only [linearFamilyAssembly_apply, Submodule.subtype_apply]
  rw [hAssembly]
  exact cubicDeckEigenspaces_assembly_bijective D hZero hAdd hξ

end

end Uniruledness.AbelianCover
