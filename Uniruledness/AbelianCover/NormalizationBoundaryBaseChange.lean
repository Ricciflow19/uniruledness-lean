import Uniruledness.AbelianCover.ExplicitToricNormalizationBoundary

/-!
# Compare split normalization charts directly over the ambient toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pullback calculated using the coordinates of an open affine chart
has the same structural map as the pullback computed over the ambient scheme. -/
theorem affineNormalizationChart_baseChange {X Y : Scheme.{u}} [IsIntegral X]
    {R S : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : Y ⟶ X) (g : R ⟶ S)
    (hU : IsAffineOpen (f ''ᵁ ⊤)) :
    let U := f ''ᵁ ⊤
    let q := Spec.map ((affineChartCoordinates f).inv ≫ g)
    ∃ e : pullback q ((p ∣_ U) ≫ hU.isoSpec.hom) ≅ pullback (Spec.map g ≫ f) p,
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  let U := f ''ᵁ ⊤
  let a := affineChartCoordinates f
  let b := Scheme.ΓSpecIso R
  let q := Spec.map (a.inv ≫ g)
  have hBase : Spec.map a.inv ≫ hU.fromSpec = f := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top (Spec R))
      (f.preimage_image_eq ⊤).ge
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
    have h' : Spec.map (f.appIso ⊤).hom ≫ hU.fromSpec = Spec.map b.inv ≫ f := by
      rw [Scheme.Hom.appIso_hom']
      exact h
    change Spec.map ((f.appIso ⊤).hom ≫ b.hom) ≫ hU.fromSpec = f
    rw [Spec.map_comp_assoc, h', ← Spec.map_comp_assoc, b.inv_hom_id, Spec.map_id, Category.id_comp]
  have hQ : (q ≫ hU.isoSpec.inv) ≫ U.ι = Spec.map g ≫ f := by
    rw [Category.assoc, ← IsAffineOpen.fromSpec]
    change Spec.map (a.inv ≫ g) ≫ hU.fromSpec = _
    rw [Spec.map_comp_assoc, hBase]
  let p' := p ∣_ U
  let p'' := p' ≫ hU.isoSpec.hom
  have hTop : IsPullback (pullback.fst q p'') (pullback.snd q p'') (q ≫ hU.isoSpec.inv) p' :=
    (IsPullback.of_hasPullback q p'').of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) hU.isoSpec.symm (by simp) (by simp) (by simp) (by simp [p'', Category.assoc])
  have hWhole := hTop.paste_vert (isPullback_morphismRestrict p U)
  rw [hQ] at hWhole
  exact ⟨hWhole.isoPullback, hWhole.isoPullback_hom_fst⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit normalization splits on the pullback over the toric
scheme to each affine boundary quotient. -/
theorem hBranchNormalization_boundarySplit_ambient (i : MaximalChart) (j : Fin 3)
    (hj : chartFacet i j = 0) {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Q := Spec (CommRingCat.of (hBranchBoundaryQuotient K j))
    let q := Spec.map (CommRingCat.ofHom (hBranchBoundaryRestriction K i j)) ≫ maximalChartInclusion K i
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ e : pullback q p ≅ (∐ fun _ : ULift.{u} CoverCharacter => Q),
      ∀ b : ULift.{u} CoverCharacter,
        Sigma.ι _ b ≫ e.inv ≫ pullback.fst q p = 𝟙 Q := by
  let X := toricScheme K
  let R := ChartRing K (chartFacets i)
  let A := hBranchUnramifiedRing K i
  let Q := hBranchBoundaryQuotient K j
  let f : Spec (CommRingCat.of A) ⟶ X := hBranchUnramifiedChart K i
  let p := toricKummerCoverMap K (hBranchRatio K)
  let g : A →+* Q := hBranchUnramifiedBoundaryMap K i j hj
  let g' : R →+* Q := hBranchBoundaryRestriction K i j
  let j₀ : Spec (CommRingCat.of R) ⟶ X := maximalChartInclusion K i
  let d := hBranchUnramifiedProduct K i
  let q := Spec.map (CommRingCat.ofHom g') ≫ j₀
  let r := Spec.map (CommRingCat.ofHom g) ≫ f
  let _ : IsOpenImmersion f := hBranchUnramifiedChart_isOpenImmersion K i
  let F : ULift.{u} CoverCharacter → Scheme.{u} := fun _ => Spec (CommRingCat.of Q)
  change ∃ e : pullback q p ≅ ∐ F, ∀ b, Sigma.ι F b ≫ e.inv ≫ pullback.fst q p = 𝟙 _
  have hg : IsUnit (g' d) := by
    change IsUnit (hBranchBoundaryRestriction K i j (hBranchUnramifiedProduct K i))
    rw [hBranchUnramifiedProduct_boundary K i j hj]
    exact isUnit_one
  have heq : g.comp (algebraMap R A) = g' :=
    RingHom.ext (IsLocalization.Away.lift_eq d hg)
  have hQ : r = q := by
    change Spec.map (CommRingCat.ofHom g) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ j₀ = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, heq]
  obtain ⟨w, hw⟩ :=
    affineNormalizationChart_baseChange f p (CommRingCat.ofHom g) (hBranchUnramifiedChart_isAffine K i)
  obtain ⟨e, he⟩ := hBranchNormalization_boundarySplit K i j hj hζ hω
  let v : pullback r p ≅ pullback q p := pullback.congrHom hQ rfl
  have hv : v.hom ≫ pullback.fst q p = pullback.fst r p := pullback.congrHom_hom_fst ..
  refine ⟨v.symm ≪≫ w.symm ≪≫ e, ?_⟩
  intro b
  change Sigma.ι F b ≫ e.inv ≫ w.hom ≫ v.hom ≫ pullback.fst q p = _
  rw [hv, hw]
  exact he b

end Uniruledness.AbelianCover
