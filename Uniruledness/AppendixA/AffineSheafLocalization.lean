import Uniruledness.AppendixA.AffineRankOne
import Uniruledness.AppendixA.AffinePicard
import Uniruledness.AppendixA.FrameFactorizations

/-!
# Principal-open trivializations of an affine sheaf

For a quasi-coherent module on a spectrum, the sections of a principal
open form the localized global section module.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable (A : CommRingCat.{u}) (M : (Spec A).Modules)

/-- The principal localization as an open immersion of spectra. -/
noncomputable abbrev principalOpenInclusion (r : A) : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))

instance principalOpenInclusion_isOpenImmersion (r : A) : IsOpenImmersion (principalOpenInclusion A r) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway r

set_option backward.isDefEq.respectTransparency false in
/-- The affine global section module of a principal-open restriction is the localized module. -/
noncomputable def affineSectionsPrincipalOpenEquiv [M.IsQuasicoherent] (r : A) :
    LocalizedModule.Away r ((moduleSpecΓFunctor (R := A)).obj M) ≃ₗ[Localization.Away r]
      ((moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away r))).obj
        (M.restrict (principalOpenInclusion A r))) := by
  let B := CommRingCat.of (Localization.Away r)
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.Away r))
  let f : Spec B ⟶ Spec A := principalOpenInclusion A r
  let _ : IsOpenImmersion (Spec.map φ) := inferInstanceAs (IsOpenImmersion (principalOpenInclusion A r))
  let N : (Spec B).Modules := M.restrict f
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen r
  let _ : Module (Localization.Away r) Γ(N, ⊤) := inferInstanceAs (Module B Γ(N, ⊤))
  let _ : Module A Γ(N, ⊤) := Module.compHom _ φ.hom
  let _ : IsScalarTower A (Localization.Away r) Γ(N, ⊤) :=
    IsScalarTower.of_compHom A (Localization.Away r) Γ(N, ⊤)
  have hU : f ''ᵁ (⊤ : (Spec B).Opens) = U := by
    rw [f.image_top_eq_opensRange]
    exact Scheme.Hom.opensRange_localizationAway r
  let e₀ : Γ(N, ⊤) ≅ Γ(M, f ''ᵁ ⊤) := M.restrictAppIso f ⊤
  let e₁ : Γ(M, f ''ᵁ ⊤) ≅ Γ(M, U) := M.presheaf.mapIso (eqToIso hU.symm).op
  let e : Γ(N, ⊤) ≃ₗ[A] Γ(M, U) := LinearEquiv.ofBijective
    { toFun := (e₀ ≪≫ e₁).hom
      map_add' := map_add (e₀ ≪≫ e₁).hom
      map_smul' := fun a x => by
        have ha := Scheme.Modules.restrictAppIso_smul_Spec φ a x
        change e₁.hom (e₀.hom (φ a • x)) = a • e₁.hom (e₀.hom x)
        rw [show e₀.hom (φ a • x) = a • e₀.hom x from ha]
        exact M.map_smul_Spec (eqToHom hU.symm).op a (e₀.hom x) }
    (ConcreteCategory.bijective_of_isIso (e₀ ≪≫ e₁).hom)
  let g := ((modulesSpecToSheaf.obj M).obj.map U.leTop.op).hom
  let _ : IsLocalizedModule.Away r g := (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance r
  let _ := IsLocalizedModule.of_linearEquiv (Submonoid.powers r) g e.symm
  let h := IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) _) (e.symm.toLinearMap ∘ₗ g)
  exact h.extendScalarsOfIsLocalization (Submonoid.powers r) (Localization.Away r)

/-- Principal-open frames on a cover give an invertible affine section module. -/
theorem affineSections_invertible_of_principalFrames [M.IsQuasicoherent] (s : Set A)
    (hs : Ideal.span s = ⊤)
    (frames : ∀ r : s, Nonempty (M.restrict (principalOpenInclusion A r.val) ≅
      structureModule (Spec (CommRingCat.of (Localization.Away r.val))))) :
    Module.Invertible A ((moduleSpecΓFunctor (R := A)).obj M) := by
  apply invertible_of_principalCover A _ s hs
  intro r
  let B := CommRingCat.of (Localization.Away r.val)
  let F := moduleSpecΓFunctor (R := B)
  let e := (F.mapIso (frames r).some).symm
  let e₀ := tilde.isoTop (ModuleCat.of B B) ≪≫ F.mapIso tildeSelf
  let _ : Module.Invertible B (F.obj (M.restrict (principalOpenInclusion A r.val))) :=
    Module.Invertible.congr (e₀ ≪≫ e).toLinearEquiv
  exact Module.Invertible.congr (affineSectionsPrincipalOpenEquiv A M r.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- Local rank-one frames on an affine scheme give an invertible module of global sections. -/
theorem affineSections_invertible_of_localFrames [M.IsQuasicoherent]
    (frames : ∀ x : Spec A, ∃ U : (Spec A).Opens, x ∈ U ∧
      Nonempty (M.restrict U.ι ≅ structureModule U.toScheme)) :
    Module.Invertible A ((moduleSpecΓFunctor (R := A)).obj M) := by
  let s : Set A := {r | Nonempty (M.restrict (principalOpenInclusion A r) ≅
    structureModule (Spec (CommRingCat.of (Localization.Away r))))}
  refine affineSections_invertible_of_principalFrames A M s ?_ (fun r => r.property)
  apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
  apply top_unique
  intro x _
  obtain ⟨U, hx, ⟨e⟩⟩ := frames x
  obtain ⟨_, ⟨r, rfl⟩, hrx, hrU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (U.isOpen.mem_nhds hx)
  let f := principalOpenInclusion A r
  have hf : Set.range f ⊆ Set.range U.ι := by
    have hf' : f.opensRange = PrimeSpectrum.basicOpen r := Scheme.Hom.opensRange_localizationAway r
    rw [← Scheme.Hom.coe_opensRange f, ← Scheme.Hom.coe_opensRange U.ι, hf', U.opensRange_ι]
    exact hrU
  let g := IsOpenImmersion.lift U.ι f hf
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hf
  let _ : IsOpenImmersion (g ≫ U.ι) := hg.symm ▸ inferInstanceAs (IsOpenImmersion f)
  let _ : IsOpenImmersion g := IsOpenImmersion.of_comp g U.ι
  have hr : r ∈ s := ⟨restrictionFactorization g U.ι f hg M ≪≫ restrictFrame g e⟩
  have hle : PrimeSpectrum.basicOpen r ≤ ⨆ i ∈ s, PrimeSpectrum.basicOpen i :=
    le_iSup_of_le r (le_iSup (fun _ : r ∈ s => PrimeSpectrum.basicOpen r) hr)
  exact hle hrx

end Uniruledness.AppendixA
