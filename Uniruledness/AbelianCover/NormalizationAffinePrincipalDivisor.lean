import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Uniruledness.AbelianCover.NormalizationAffineOpenSections

/-!
# Zeros of principal ideals on the ordinary complex normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance principalSectionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance principalSectionBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev K := Spec (CommRingCat.of ℂ)

variable (D : Z.IdealSheafData) {U : Z.Opens} (hU : IsAffineOpen U)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A local generator of an affine ideal vanishes exactly on the
complex points of the ideal's algebraic support. -/
theorem normalizationAffinePrincipalSection_vanishes_iff
    (r : Γ(Z, U)) (hr : D.ideal ⟨U, hU⟩ = Ideal.span {r})
    (q : normalizationComplexPoints) (hq : normalizationComplexPointSupport q ∈ U) :
    normalizationAffineSectionValue hU r q = 0 ↔
      normalizationComplexPointSupport q ∈ D.support := by
  let e := normalizationAffineOpenEvaluation hU q hq
  have hPt : hU.fromSpec (affineFieldPoint e) = normalizationComplexPointSupport q := by
    have h := congrArg (fun u : K ⟶ Z => u (IsLocalRing.closedPoint ℂ))
      (normalizationAffineOpenEvaluation_spec hU q hq)
    change hU.fromSpec (Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ)) =
      normalizationComplexPointSupport q at h
    have ha : Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ) = affineFieldPoint e := by
      have hc : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
      rw [hc]
      rfl
    rwa [ha] at h
  have hLocus : normalizationComplexPointSupport q ∈ D.support ↔
      affineFieldPoint e ∈ PrimeSpectrum.zeroLocus (D.ideal ⟨U, hU⟩ : Set Γ(Z, U)) := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (I := D) (U := ⟨U, hU⟩) hq]
    have h := hU.fromSpec_preimage_zeroLocus (D.ideal ⟨U, hU⟩ : Set Γ(Z, U))
    rw [← h]
    change normalizationComplexPointSupport q ∈ Z.zeroLocus (U := U) (D.ideal ⟨U, hU⟩ : Set Γ(Z, U)) ↔
      hU.fromSpec (affineFieldPoint e) ∈ Z.zeroLocus (U := U) (D.ideal ⟨U, hU⟩ : Set Γ(Z, U))
    rw [hPt]
  rw [hLocus, normalizationAffineSectionValue, dite_eq_left hq, hr,
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  exact RingHom.mem_ker.symm

end

end Uniruledness.AbelianCover
