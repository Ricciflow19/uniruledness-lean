import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# A field-valued point of Proj in a standard affine open
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

universe u

variable {A σ F : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : ℕ → σ) [GradedRing G] [Field F] (g : A →+* F)

/-- Regard an evaluation in a field as a map to the global sections of its spectrum. -/
def projectiveFieldSectionEvaluation : A →+* Γ(Spec (CommRingCat.of F), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp g

/-- Evaluate degree-zero fractions in the field when the denominator is a unit. -/
def projectiveFieldAwayEvaluation (t : A) (ht : IsUnit (g t)) : Away G t →+* F :=
  (Localization.awayLift g t ht).comp (algebraMap (Away G t) (Localization.Away t))

theorem projectiveFieldAwayEvaluation_mk (t : A) (ht : IsUnit (g t))
    {d : ℕ} (hT : t ∈ G d) (n : ℕ) (r : A) (hr : r ∈ G (n • d)) :
    projectiveFieldAwayEvaluation G g t ht (Away.mk G hT n r hr) = g r / (g t) ^ n := by
  have h : g t * (g t)⁻¹ = 1 := mul_inv_cancel₀ ht.ne_zero
  simp only [projectiveFieldAwayEvaluation, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  exact (Localization.awayLift_mk g t r (g t)⁻¹ h n).trans (by rw [inv_pow, div_eq_mul_inv])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The field evaluation defining a point of Proj is obtained on a standard
open by evaluating its degree-zero fractions. -/
theorem projectiveFieldPoint_eq_awayι
    (hI : (HomogeneousIdeal.irrelevant G).toIdeal.map (projectiveFieldSectionEvaluation g) = ⊤)
    (t : A) {d : ℕ} (hT : t ∈ G d) (hd : 0 < d) (ht : IsUnit (g t)) :
    Proj.fromOfGlobalSections G (projectiveFieldSectionEvaluation g) hI =
      Spec.map (CommRingCat.ofHom (projectiveFieldAwayEvaluation G g t ht)) ≫
        Proj.awayι G t hT hd := by
  let X := Spec (CommRingCat.of F)
  let f := projectiveFieldSectionEvaluation g
  let x := f t
  let U := X.basicOpen x
  let V : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen x
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  have hx : e.hom x = g t := ConcreteCategory.congr_hom e.inv_hom_id (g t)
  have hu : IsUnit x := ht.map e.inv.hom
  have hTop : U = ⊤ := Scheme.basicOpen_of_isUnit _ hu
  let a := (Scheme.topIso X).inv ≫ (X.isoOfEq hTop).inv
  have ha : a ≫ U.ι = 𝟙 X := by
    simp only [a, Category.assoc, Scheme.isoOfEq_inv_ι, ← Scheme.topIso_hom, Iso.inv_hom_id]
  let E := Proj.basicOpenIsoSpec G t hT hd
  let b := Proj.toBasicOpenOfGlobalSections G f (rfl : f t = x) hd hT
  have hB : U.ι ≫ Proj.fromOfGlobalSections G f hI = b ≫ (Proj.basicOpen G t).ι := by
    have hR := Proj.fromOfGlobalSections_resLE G f hI hd hT
    have h' := congrArg (fun k : U.toScheme ⟶ (Proj.basicOpen G t).toScheme =>
      k ≫ (Proj.basicOpen G t).ι) hR
    rw [Scheme.Hom.resLE_comp_ι] at h'
    exact h'
  have hUnit : IsUnit (e.hom x) := hx.symm ▸ ht
  let φ := Localization.awayLift e.hom.hom x hUnit
  let ψ := Localization.awayMap f t
  let τ := Localization.awayLift g t ht
  have hMap : φ.comp ψ = τ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro r
    change φ (ψ (algebraMap A (Localization.Away t) r)) = τ (algebraMap A (Localization.Away t) r)
    unfold ψ Localization.awayMap IsLocalization.Away.map
    rw [IsLocalization.map_eq, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact ConcreteCategory.congr_hom e.inv_hom_id (g r)
  let l := (X.isoOfEq (X.toSpecΓ_preimage_basicOpen x)).inv ≫ X.toSpecΓ ∣_ V ≫
    (basicOpenIsoSpecAway x).hom
  let k := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))
  have hL : l ≫ k = U.ι ≫ X.toSpecΓ := by
    let m := (X.isoOfEq (X.toSpecΓ_preimage_basicOpen x)).inv
    have hK : (basicOpenIsoSpecAway x).hom ≫ k = V.ι :=
      basicOpenIsoSpecAway_hom_SpecMap x
    have hV : (X.toSpecΓ ∣_ V) ≫ V.ι = (X.toSpecΓ ⁻¹ᵁ V).ι ≫ X.toSpecΓ :=
      morphismRestrict_ι X.toSpecΓ V
    have hU : m ≫ (X.toSpecΓ ⁻¹ᵁ V).ι = U.ι := Scheme.isoOfEq_inv_ι X _
    calc
      _ = m ≫ (X.toSpecΓ ∣_ V) ≫ ((basicOpenIsoSpecAway x).hom ≫ k) := by
        simp only [l, m, Category.assoc]
      _ = m ≫ ((X.toSpecΓ ⁻¹ᵁ V).ι ≫ X.toSpecΓ) := by rw [hK, ← hV] <;> rfl
      _ = _ := by rw [← Category.assoc, hU]
  have hl : a ≫ l = Spec.map (CommRingCat.ofHom φ) := by
    letI : IsOpenImmersion k := IsOpenImmersion.of_isLocalization x
    apply (cancel_mono k).mp
    rw [Category.assoc a, hL, ← Category.assoc a, ha, Category.id_comp]
    change X.toSpecΓ = Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))
    rw [← Spec.map_comp]
    have hφ : φ.comp (algebraMap Γ(X, ⊤) (Localization.Away x)) = e.hom.hom :=
      IsLocalization.Away.lift_comp x hUnit
    rw [← CommRingCat.ofHom_comp, hφ]
    exact Scheme.isoSpec_Spec_hom _
  have hb : b = l ≫ Spec.map (CommRingCat.ofHom
      (ψ.comp (algebraMap (Away G t) (Localization.Away t)))) ≫ E.inv := by
    simp only [b, l, Proj.toBasicOpenOfGlobalSections, Category.assoc] <;> rfl
  calc
    _ = a ≫ b ≫ (Proj.basicOpen G t).ι := by
      rw [← hB, ← Category.assoc, ha, Category.id_comp]
    _ = (a ≫ l) ≫ Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap (Away G t) (Localization.Away t)))) ≫
        E.inv ≫ (Proj.basicOpen G t).ι := by
      simp only [hb, Category.assoc]
    _ = _ := by
      rw [hl, Proj.basicOpenIsoSpec_inv_ι, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
        ← RingHom.comp_assoc, hMap]
      rfl

end

end Uniruledness.AppendixA
