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

/-- A morphism is split if it presents its domain as a coproduct of copies of its base. -/
def HasCoproductSplitting {Y Q : Scheme.{u}} (p : Y ⟶ Q) (I : Type u) : Prop :=
  ∃ e : Y ≅ ∐ fun _ : I => Q, ∀ i : I,
    Sigma.ι (fun _ : I => Q) i ≫ e.inv ≫ p = 𝟙 Q

set_option backward.isDefEq.respectTransparency false in
private theorem affineNormalizationChart_split {X Y : Scheme.{u}} [IsIntegral X]
    {R S : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : Y ⟶ X) (g : R ⟶ S)
    (hU : IsAffineOpen (f ''ᵁ ⊤)) (I : Type u)
    (h : HasCoproductSplitting
      (pullback.fst (Spec.map ((affineChartCoordinates f).inv ≫ g))
        ((p ∣_ (f ''ᵁ ⊤)) ≫ hU.isoSpec.hom)) I) :
    HasCoproductSplitting (pullback.fst (Spec.map g ≫ f) p) I := by
  obtain ⟨e, he⟩ := h
  obtain ⟨v, hv⟩ := affineNormalizationChart_baseChange f p g hU
  refine ⟨v.symm ≪≫ e, fun i => ?_⟩
  change Sigma.ι (fun _ : I => Spec S) i ≫ e.inv ≫
    v.hom ≫ pullback.fst (Spec.map g ≫ f) p = _
  rw [hv]
  exact he i

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

noncomputable def hBranchBoundarySpecMap (i : MaximalChart) (j : Fin 3) :
    Spec (CommRingCat.of (hBranchBoundaryQuotient K j)) ⟶ toricScheme K :=
  Spec.map (CommRingCat.ofHom (hBranchBoundaryRestriction K i j)) ≫ maximalChartInclusion K i

set_option maxHeartbeats 1500000 in
private theorem hBranchBoundarySpecMap_factor (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0) :
    Spec.map (CommRingCat.ofHom (hBranchUnramifiedBoundaryMap K i j hj)) ≫
      hBranchUnramifiedChart K i = hBranchBoundarySpecMap K i j := by
  let R := ChartRing K (chartFacets i)
  let A := hBranchUnramifiedRing K i
  let Q := hBranchBoundaryQuotient K j
  let d := hBranchUnramifiedProduct K i
  let g : A →+* Q := hBranchUnramifiedBoundaryMap K i j hj
  let g' : R →+* Q := hBranchBoundaryRestriction K i j
  have hu : IsUnit (g' d) := by
    change IsUnit (hBranchBoundaryRestriction K i j (hBranchUnramifiedProduct K i))
    rw [hBranchUnramifiedProduct_boundary K i j hj]
    exact isUnit_one
  have heq : g.comp (algebraMap R A) = g' :=
    RingHom.ext (IsLocalization.Away.lift_eq d hu)
  let j₀ : Spec (CommRingCat.of R) ⟶ toricScheme K := maximalChartInclusion K i
  let φ : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)
  let γ : CommRingCat.of A ⟶ CommRingCat.of Q := CommRingCat.ofHom g
  let ρ : CommRingCat.of R ⟶ CommRingCat.of Q := CommRingCat.ofHom g'
  have hCat : φ ≫ γ = ρ :=
    (CommRingCat.ofHom_comp (algebraMap R A) g).symm.trans (congrArg CommRingCat.ofHom heq)
  exact (Spec.map_comp_assoc φ γ j₀).symm.trans
    (congrArg (fun F : CommRingCat.of R ⟶ CommRingCat.of Q => Spec.map F ≫ j₀) hCat)

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit normalization splits over every affine boundary quotient,
with the pullback taken over the ambient toric scheme. -/
theorem hBranchNormalization_boundarySplit_ambient (i : MaximalChart) (j : Fin 3)
    (hj : chartFacet i j = 0) {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    HasCoproductSplitting (pullback.fst (hBranchBoundarySpecMap K i j)
      (toricKummerCoverMap K (hBranchRatio K))) (ULift.{u} CoverCharacter) := by
  let A := hBranchUnramifiedRing K i
  let Q := hBranchBoundaryQuotient K j
  let f : Spec (CommRingCat.of A) ⟶ toricScheme K := hBranchUnramifiedChart K i
  let p := toricKummerCoverMap K (hBranchRatio K)
  let g : CommRingCat.of A ⟶ CommRingCat.of Q := CommRingCat.ofHom (hBranchUnramifiedBoundaryMap K i j hj)
  let _ : IsOpenImmersion f := hBranchUnramifiedChart_isOpenImmersion K i
  have hOld : HasCoproductSplitting
      (pullback.fst (Spec.map ((affineChartCoordinates f).inv ≫ g))
        ((p ∣_ (f ''ᵁ ⊤)) ≫ (hBranchUnramifiedChart_isAffine K i).isoSpec.hom))
      (ULift.{u} CoverCharacter) := hBranchNormalization_boundarySplit K i j hj hζ hω
  have hNew := affineNormalizationChart_split f p g (hBranchUnramifiedChart_isAffine K i)
    (ULift.{u} CoverCharacter) hOld
  have hFactor : Spec.map g ≫ f = hBranchBoundarySpecMap K i j :=
    hBranchBoundarySpecMap_factor K i j hj
  rwa [hFactor] at hNew

end Uniruledness.AbelianCover
