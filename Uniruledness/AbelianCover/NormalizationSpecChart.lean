import Uniruledness.AbelianCover.NormalizationMixedChart
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# Use transverse coordinates presented directly on an affine spectrum
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
theorem affineChartCoordinates_fromSpec {X : Scheme.{u}} {A : CommRingCat.{u}}
    (f : Spec A ⟶ X) [IsOpenImmersion f]
    (hU : IsAffineOpen (f ''ᵁ (⊤ : (Spec A).Opens))) :
    Spec.map (affineChartCoordinates f).hom ≫ f = hU.fromSpec := by
  let E := affineChartCoordinates f
  have hApp : Spec.map (f.appIso ⊤).hom ≫ hU.fromSpec = (Spec A).isoSpec.inv ≫ f := by
    rw [Scheme.Hom.appIso_hom', IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top (Spec A)),
      IsAffineOpen.fromSpec_top]
  have hInv : Spec.map E.inv ≫ hU.fromSpec = f := by
    simp only [E, affineChartCoordinates, Iso.trans_inv, Iso.symm_inv, Spec.map_comp,
      Category.assoc, hApp, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]
  calc
    Spec.map E.hom ≫ f = Spec.map E.hom ≫ (Spec.map E.inv ≫ hU.fromSpec) :=
      (congrArg (fun g => Spec.map E.hom ≫ g) hInv).symm
    _ = hU.fromSpec := by
      rw [← Category.assoc, ← Spec.map_comp, E.inv_hom_id, Spec.map_id, Category.id_comp]

variable (k : Type u) [Field k]

private theorem cubeChartCoordinateMap_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A →ₐ[k] B) (r : Fin 3 → A) :
    cubeChartCoordinateMap k B (e ∘ r) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ cubeChartCoordinateMap k A r := by
  unfold cubeChartCoordinateMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (show MvPolynomial.aeval (e ∘ r) =
      e.comp (MvPolynomial.aeval r) from by
        apply MvPolynomial.algHom_ext
        intro i
        simp)

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization is smooth of relative dimension three on an
affine spectrum chart with transverse branch coordinates. -/
theorem branchNormalization_smoothOfRelativeDimension_on_specChart (p : X ⟶ Spec (CommRingCat.of k))
    (A : Type u) [CommRing A] [Algebra k A] (f : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (hp : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (s : Fin 4 → A) (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : A)) [Etale (cubeChartCoordinateMap k A r)] :
    SmoothOfRelativeDimension 3 ((fieldNormalizationMap X L ∣_ (f ''ᵁ ⊤)) ≫ (f ''ᵁ ⊤).ι ≫ p) := by
  let U := f ''ᵁ ⊤
  have hU : IsAffineOpen U := by
    rw [show U = f.opensRange from f.image_top_eq_opensRange]
    exact isAffineOpen_opensRange f
  let _ : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of A)) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let E := affineChartCoordinates f
  let e := E.commRingCatIsoToRingEquiv
  let _ : Algebra k Γ(X, U) := (e.toRingHom.comp (algebraMap k A)).toAlgebra
  let β : A ≃ₐ[k] Γ(X, U) := { __ := e, commutes' := fun _ => rfl }
  let s' := β ∘ s
  let r' := β ∘ r
  let v' := v.map β.toRingHom.toMonoidHom
  have hχ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s') ≃ₐ[X.functionField] L := χ
  have hv' : s' (π 3) = (v' : Γ(X, U)) := congrArg β hv
  have hRatio (i : Fin 3) :
      β (branchLocalRatio (s ∘ π) v i) = branchLocalRatio (s' ∘ π) v' i := by
    exact map_mul β _ _
  have hr' (i : Fin 3) (hi : i ∈ B) : r' i = branchLocalRatio (s' ∘ π) v' i :=
    (congrArg β (hr i hi)).trans (hRatio i)
  have hu' (i : Fin 3) (hi : i ∉ B) : IsUnit (branchLocalRatio (s' ∘ π) v' i) :=
    hRatio i ▸ (hUnit i hi).map β.toRingHom
  have h3' : IsUnit (3 : Γ(X, U)) := by
    have h : IsUnit (β (3 : A)) := h3.map β.toRingHom
    simpa only [map_ofNat] using h
  let _ : Etale (cubeChartCoordinateMap k Γ(X, U) r') := by
    change Etale (cubeChartCoordinateMap k Γ(X, U) (β.toAlgHom ∘ r))
    rw [cubeChartCoordinateMap_map k β.toAlgHom r]
    change Etale (Spec.map E.hom ≫ cubeChartCoordinateMap k A r)
    infer_instance
  have h := branchNormalization_mixedChart_smoothOfRelativeDimension k X L U hU s' hχ π v' hv' r' B hr' hu' h3'
  have hBase : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ p := by
    rw [← affineChartCoordinates_fromSpec f hU, Category.assoc, hp, ← Spec.map_comp]
    rfl
  rwa [hBase, hU.isoSpec_hom_fromSpec_assoc] at h

/-- The normalization is smooth on an affine spectrum with transverse branch coordinates. -/
theorem branchNormalization_smooth_on_specChart (p : X ⟶ Spec (CommRingCat.of k))
    (A : Type u) [CommRing A] [Algebra k A] (f : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (hp : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (s : Fin 4 → A) (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ B, IsUnit (branchLocalRatio (s ∘ π) v i))
    (h3 : IsUnit (3 : A)) [Etale (cubeChartCoordinateMap k A r)] :
    Smooth ((fieldNormalizationMap X L ∣_ (f ''ᵁ ⊤)) ≫ (f ''ᵁ ⊤).ι ≫ p) := by
  letI := branchNormalization_smoothOfRelativeDimension_on_specChart k X L p A f hp s χ π v hv r B hr hUnit h3
  exact SmoothOfRelativeDimension.smooth 3 _

end

end Uniruledness.AbelianCover
