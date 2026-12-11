import Uniruledness.AbelianCover.BranchProjectivePoint

/-!
# Coordinate relabeling of a projective field point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Uniruledness.AppendixA

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]
variable {F : Type u} [Field F] [Algebra R F]

private abbrev P := MvPolynomial (Fin 4) R
private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R

private def fractionEvaluation (w : Fin 4 → F) (s : P R)
    (hs : IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w s)) :
    Away (G R) s →+* F :=
  (Localization.awayLift (MvPolynomial.eval₂Hom (algebraMap R F) w) s hs).comp
    (algebraMap (Away (G R) s) (Localization.Away s))

private theorem fractionEvaluation_mk (w : Fin 4 → F) {s : P R}
    (hs : IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w s)) {i : ℕ} (hi : s ∈ G R i)
    (n : ℕ) (p : P R) (hp : p ∈ G R (n • i)) :
    fractionEvaluation R w s hs (Away.mk (G R) hi n p hp) =
      MvPolynomial.eval₂Hom (algebraMap R F) w p /
        (MvPolynomial.eval₂Hom (algebraMap R F) w s) ^ n := by
  let f := MvPolynomial.eval₂Hom (algebraMap R F) w
  have h : f s * (f s)⁻¹ = 1 := mul_inv_cancel₀ hs.ne_zero
  simp only [fractionEvaluation, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  exact (Localization.awayLift_mk f s p (f s)⁻¹ h n).trans (by rw [inv_pow, div_eq_mul_inv])

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fractionEvaluation_comp_map (w : Fin 4 → F) (π : Equiv.Perm (Fin 4))
    (s t : P R) (ht : branchProjectiveRelabelGradedMap R π s = t)
    {i : ℕ} (hi : s ∈ G R i) (hI : 0 < i)
    (hs : IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) (w ∘ π) s))
    (hu : IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w t)) :
    Spec.map (CommRingCat.ofHom (fractionEvaluation R w t hu)) ≫
      Proj.awayι (G R) t (ht ▸ (branchProjectiveRelabelGradedMap R π).map_mem hi) hI ≫
      (branchProjectiveRelabelIso R π).hom =
    Spec.map (CommRingCat.ofHom (fractionEvaluation R (w ∘ π) s hs)) ≫
      Proj.awayι (G R) s hi hI := by
  subst t
  let f := branchProjectiveRelabelGradedMap R π
  let hf := gradedSurjection_irrelevant_le f (MvPolynomial.renameEquiv R π).surjective
  change Spec.map (CommRingCat.ofHom (fractionEvaluation R w (f s) hu)) ≫
      Proj.awayι (G R) (f s) (f.map_mem hi) hI ≫ Proj.map f hf = _
  have hEval : (fractionEvaluation R w (f s) hu).comp (Away.map f s) =
      fractionEvaluation R (w ∘ π) s hs := by
    apply RingHom.ext
    intro x
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (G R) hi x
    rw [RingHom.comp_apply, Away.map_mk, fractionEvaluation_mk, fractionEvaluation_mk]
    have hRename (q : P R) : MvPolynomial.eval₂Hom (algebraMap R F) w (f q) =
        MvPolynomial.eval₂Hom (algebraMap R F) (w ∘ π) q :=
      MvPolynomial.eval₂Hom_rename _ _ _ _
    rw [hRename, hRename]
  rw [Proj.awayι_comp_map f hf hI s hi, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hEval]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Affine evaluation in any ordered standard chart divides by that chart's
chosen homogeneous coordinate. -/
theorem branchProjectivePoint_eq_coordinateAffine (w : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) {i : Fin 4} (hi : w i ≠ 0) (hπ : w (π 3) ≠ 0) :
    branchProjectivePoint R w hi =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (fun j : Fin 3 => w (π j.castSucc) / w (π 3))).toRingHom) ≫
        branchProjectiveCoordinateAffineInclusion R π := by
  let s : P R := MvPolynomial.X (π 3)
  let t : P R := MvPolynomial.X 3
  let v := w ∘ π
  have hv : v 3 ≠ 0 := hπ
  have hRename : branchProjectiveRelabelGradedMap R π.symm s = t := by
    change MvPolynomial.rename π.symm (MvPolynomial.X (π 3)) = MvPolynomial.X 3
    rw [MvPolynomial.rename_X, Equiv.symm_apply_apply]
  have h :=
    fractionEvaluation_comp_map R v π.symm s t hRename
      (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1)
      (by rw [MvPolynomial.eval₂Hom_X']; exact isUnit_iff_ne_zero.mpr (by simpa [v, Function.comp_def] using hπ))
      (by rw [MvPolynomial.eval₂Hom_X']; exact isUnit_iff_ne_zero.mpr hv)
  have hvw : v ∘ π.symm = w := by
    funext j
    simp [v, Function.comp_def]
  change branchProjectivePoint R w hi =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (fun j : Fin 3 => v j.castSucc / v 3)).toRingHom) ≫
      branchProjectiveFourthAffineInclusion R ≫ (branchProjectiveRelabelIso R π.symm).hom
  rw [← Category.assoc, ← branchProjectivePoint_eq_fourthAffine R v hv hv]
  rw [branchProjectivePoint_eq_awayι R w hi (π 3) hπ, branchProjectivePoint_eq_awayι R v hv 3 hv]
  simpa only [Category.assoc, hvw, s, t, fractionEvaluation, branchProjectivePointAwayEval] using h.symm

end

end Uniruledness.AbelianCover
