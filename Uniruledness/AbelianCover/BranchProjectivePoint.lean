import Uniruledness.AbelianCover.BranchProjectiveIncidenceScheme
import Uniruledness.AbelianCover.ProjectivePointRatios

/-!
# Projective points from homogeneous coordinate tuples
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R

variable {F : Type u} [Field F] [Algebra R F]

private def branchPointEvaluation (w : Fin 4 → F) :
    MvPolynomial (Fin 4) R →+* Γ(Spec (CommRingCat.of F), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap R F) w)

private theorem branchPointEvaluation_X (w : Fin 4 → F) (i : Fin 4) :
    branchPointEvaluation R w (MvPolynomial.X i) = (Scheme.ΓSpecIso (CommRingCat.of F)).inv (w i) := by
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).inv (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem branchPointEvaluation_irrelevant (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    (HomogeneousIdeal.irrelevant (G R)).toIdeal.map (branchPointEvaluation R w) = ⊤ := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ HomogeneousIdeal.irrelevant (G R) := by
    have hOne : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ G R 1 := MvPolynomial.isHomogeneous_X _ _
    simp [-ZeroMemClass.coe_eq_zero, DirectSum.decompose_of_mem_ne (G R) hOne (by decide : 1 ≠ 0)]
  have hUnit : IsUnit (branchPointEvaluation R w (MvPolynomial.X i)) := by
    rw [branchPointEvaluation_X]
    exact (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hX) hUnit

/-- The point of projective space given by a nonzero homogeneous coordinate
vector over the extension field. -/
def branchProjectivePoint (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    Spec (CommRingCat.of F) ⟶ branchProjectiveSpace R :=
  Proj.fromOfGlobalSections (G R) (branchPointEvaluation R w) (branchPointEvaluation_irrelevant R w hi)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_preimage_coordinateOpen (w : Fin 4 → F)
    {i j : Fin 4} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    branchProjectivePoint R w hi ⁻¹ᵁ Proj.basicOpen (G R) (MvPolynomial.X j) = ⊤ := by
  rw [branchProjectivePoint, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (by decide : 0 < 1) (MvPolynomial.isHomogeneous_X _ _), branchPointEvaluation_X]
  exact Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr hj).map
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_comp_structureMap (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    branchProjectivePoint R w hi ≫ branchProjectiveStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  unfold branchProjectivePoint branchProjectiveStructureMap
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc]
  change (Spec (CommRingCat.of F)).isoSpec.hom ≫ _ = _
  rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  change e.hom (e.inv (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.C r))) = algebraMap R F r
  rw [MvPolynomial.eval₂Hom_C]
  exact ConcreteCategory.congr_hom e.inv_hom_id _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every standard open with nonzero denominator, the same projective
point is represented by evaluating the degree-zero fractions. -/
theorem branchProjectivePoint_eq_awayι (w : Fin 4 → F)
    {i : Fin 4} (hi : w i ≠ 0) (j : Fin 4) (hj : w j ≠ 0) :
    branchProjectivePoint R w hi =
      Spec.map (CommRingCat.ofHom (branchProjectivePointAwayEval R w j hj)) ≫
        Proj.awayι (G R) (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1) := by
  let X := Spec (CommRingCat.of F)
  let A := MvPolynomial (Fin 4) R
  let t : A := MvPolynomial.X j
  let hT : t ∈ G R 1 := MvPolynomial.isHomogeneous_X _ _
  let f := branchPointEvaluation R w
  let x := f t
  let U := X.basicOpen x
  let V : (Spec Γ(X, ⊤)).Opens := PrimeSpectrum.basicOpen x
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  have hx : e.hom x = w j := by
    have h := congrArg e.hom (branchPointEvaluation_X R w j)
    exact h.trans (ConcreteCategory.congr_hom e.inv_hom_id (w j))
  have hu : IsUnit x := by
    change IsUnit (branchPointEvaluation R w (MvPolynomial.X j))
    rw [branchPointEvaluation_X]
    exact (isUnit_iff_ne_zero.mpr hj).map e.inv.hom
  have hTop : U = ⊤ := Scheme.basicOpen_of_isUnit _ hu
  let a := (Scheme.topIso X).inv ≫ (X.isoOfEq hTop).inv
  have ha : a ≫ U.ι = 𝟙 X := by
    simp only [a, Category.assoc, Scheme.isoOfEq_inv_ι, ← Scheme.topIso_hom, Iso.inv_hom_id]
  let E := Proj.basicOpenIsoSpec (G R) t hT (by decide : 0 < 1)
  let b := Proj.toBasicOpenOfGlobalSections (G R) f (rfl : f t = x) (by decide : 0 < 1) hT
  have hB : U.ι ≫ branchProjectivePoint R w hi = b ≫ (Proj.basicOpen (G R) t).ι := by
    have hR := Proj.fromOfGlobalSections_resLE (G R) f (branchPointEvaluation_irrelevant R w hi)
      (by decide : 0 < 1) hT
    have h' := congrArg (fun k : U.toScheme ⟶ (Proj.basicOpen (G R) t).toScheme =>
      k ≫ (Proj.basicOpen (G R) t).ι) hR
    rw [Scheme.Hom.resLE_comp_ι] at h'
    exact h'
  have hUnit : IsUnit (e.hom x) := isUnit_iff_ne_zero.mpr (hx.symm ▸ hj)
  let φ := Localization.awayLift e.hom.hom x hUnit
  let ψ := Localization.awayMap f t
  let g := MvPolynomial.eval₂Hom (algebraMap R F) w
  have hg : IsUnit (g t) := by
    change IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X j))
    rw [MvPolynomial.eval₂Hom_X']
    exact isUnit_iff_ne_zero.mpr hj
  let τ := Localization.awayLift g t hg
  have hMap : φ.comp ψ = τ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro r
    change φ (ψ (algebraMap A (Localization.Away t) r)) = τ (algebraMap A (Localization.Away t) r)
    unfold ψ Localization.awayMap IsLocalization.Away.map
    rw [IsLocalization.map_eq, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact ConcreteCategory.congr_hom e.inv_hom_id (g r)
  let d := (X.isoOfEq (X.toSpecΓ_preimage_basicOpen x)).inv ≫ X.toSpecΓ ∣_ V ≫
    (basicOpenIsoSpecAway x).hom
  let k := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))
  have hD : d ≫ k = U.ι ≫ X.toSpecΓ := by
    let l := (X.isoOfEq (X.toSpecΓ_preimage_basicOpen x)).inv
    have hK : (basicOpenIsoSpecAway x).hom ≫ k = V.ι :=
      basicOpenIsoSpecAway_hom_SpecMap x
    have hV : (X.toSpecΓ ∣_ V) ≫ V.ι = (X.toSpecΓ ⁻¹ᵁ V).ι ≫ X.toSpecΓ :=
      morphismRestrict_ι X.toSpecΓ V
    have hU : l ≫ (X.toSpecΓ ⁻¹ᵁ V).ι = U.ι := Scheme.isoOfEq_inv_ι X _
    calc
      _ = l ≫ (X.toSpecΓ ∣_ V) ≫ ((basicOpenIsoSpecAway x).hom ≫ k) := by
        simp only [d, l, Category.assoc]
      _ = l ≫ ((X.toSpecΓ ⁻¹ᵁ V).ι ≫ X.toSpecΓ) := by rw [hK, ← hV] <;> rfl
      _ = _ := by rw [← Category.assoc, hU]
  have hd : a ≫ d = Spec.map (CommRingCat.ofHom φ) := by
    letI : IsOpenImmersion k := IsOpenImmersion.of_isLocalization x
    apply (cancel_mono k).mp
    rw [Category.assoc a, hD, ← Category.assoc a, ha, Category.id_comp]
    change X.toSpecΓ = Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (Localization.Away x)))
    rw [← Spec.map_comp]
    have hφ : φ.comp (algebraMap Γ(X, ⊤) (Localization.Away x)) = e.hom.hom :=
      IsLocalization.Away.lift_comp x hUnit
    rw [← CommRingCat.ofHom_comp, hφ]
    exact Scheme.isoSpec_Spec_hom _
  have hb : b = d ≫ Spec.map (CommRingCat.ofHom
      (ψ.comp (algebraMap (HomogeneousLocalization.Away (G R) t) (Localization.Away t)))) ≫ E.inv := by
    simp only [b, d, Proj.toBasicOpenOfGlobalSections, Category.assoc] <;> rfl
  calc
    _ = a ≫ b ≫ (Proj.basicOpen (G R) t).ι := by
      rw [← hB, ← Category.assoc, ha, Category.id_comp]
    _ = (a ≫ d) ≫ Spec.map (CommRingCat.ofHom
          (ψ.comp (algebraMap (HomogeneousLocalization.Away (G R) t) (Localization.Away t)))) ≫
        E.inv ≫ (Proj.basicOpen (G R) t).ι := by
      simp only [hb, Category.assoc]
    _ = _ := by
      rw [hd, Proj.basicOpenIsoSpec_inv_ι,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hMap]
      rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fourth affine chart reads the projective point by dividing its
first three homogeneous coordinates by the fourth. -/
theorem branchProjectivePoint_eq_fourthAffine (w : Fin 4 → F)
    {i : Fin 4} (hi : w i ≠ 0) (h₃ : w 3 ≠ 0) :
    branchProjectivePoint R w hi =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun j : Fin 3 => w j.castSucc / w 3)).toRingHom) ≫
        branchProjectiveFourthAffineInclusion R := by
  let E := projectiveFourthChartRingEquiv R
  let f := branchProjectivePointAwayEval R w 3 h₃
  let e : MvPolynomial (Fin 3) R →ₐ[R] F :=
    MvPolynomial.aeval (fun j : Fin 3 => w j.castSucc / w 3)
  have hEval : f.comp E.toRingHom = e.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f (projectiveFourthChartRingEquiv R (MvPolynomial.C r)) = e (MvPolynomial.C r)
      rw [projectiveFourthChartRingEquiv_C]
      have h := branchProjectivePointAwayEval_mk R w 3 h₃ 0 (MvPolynomial.C r) (MvPolynomial.isHomogeneous_C _ _)
      rw [MvPolynomial.eval₂Hom_C, pow_zero, div_one] at h
      exact h.trans (MvPolynomial.aeval_C _ _).symm
    · intro j
      change f (projectiveFourthChartRingEquiv R (MvPolynomial.X j)) = e (MvPolynomial.X j)
      rw [projectiveFourthChartRingEquiv_X]
      exact (branchProjectivePointAwayEval_coordinate R w 3 h₃ j.castSucc).trans
        (MvPolynomial.aeval_X (fun j : Fin 3 => w j.castSucc / w 3) j).symm
  have hComp : e.toRingHom.comp E.symm.toRingHom = f := by
    apply RingHom.ext
    intro x
    have h := DFunLike.congr_fun hEval (E.symm x)
    change f (E (E.symm x)) = e (E.symm x) at h
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  have hIncl : branchProjectiveFourthAffineInclusion R =
      Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫
        Proj.awayι (G R) (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1) := by
    unfold branchProjectiveFourthAffineInclusion projectiveFourthChartIso
    simp only [Iso.trans_inv, Category.assoc, Proj.basicOpenIsoSpec_inv_ι] <;> rfl
  rw [branchProjectivePoint_eq_awayι R w hi 3 h₃, hIncl, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  change _ = Spec.map (CommRingCat.ofHom (e.toRingHom.comp E.symm.toRingHom)) ≫ _
  rw [hComp]

end

end Uniruledness.AbelianCover
