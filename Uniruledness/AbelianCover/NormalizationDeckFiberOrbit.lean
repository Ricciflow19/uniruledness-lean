import Uniruledness.AbelianCover.NormalizationComplexDeckCovering

/-!
# Deck orbits over the branch complement
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev G := NormalizationComplexDeckGroup
private abbrev F (p : toricComplexPoints) :=
  {q : normalizationComplexPoints // normalizationComplexProjection q = p}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The deck transformations give every point in an unramified fiber exactly once. -/
def normalizationComplexDeckFiberEquiv (q : normalizationComplexPoints)
    (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement) :
    G ≃ F (normalizationComplexProjection q) := by
  let f (g : G) : F (normalizationComplexProjection q) :=
    ⟨g • q, normalizationComplexDeck_proj g q⟩
  let qu : NormalizationUnramifiedComplexPoints := ⟨q, hq⟩
  have hInj : Function.Injective f := by
    intro g k h
    have hAt : g • q = k • q := congrArg (fun r : F (normalizationComplexProjection q) => r.val) h
    have hFix : (k⁻¹ * g) • q = q := by rw [mul_smul, hAt, ← mul_smul, inv_mul_cancel, one_smul]
    have hOne : k⁻¹ * g = 1 := normalizationComplexDeck_eq_one_of_smul_eq_self _ q hq hFix
    exact (inv_mul_eq_one.mp hOne).symm
  have hSurj : Function.Surjective f := by
    intro r
    have hr : normalizationComplexProjection r.val ∈ toricComplexBranchComplement := by
      rw [r.property]
      exact hq
    let ru : NormalizationUnramifiedComplexPoints := ⟨r.val, hr⟩
    have hEq : normalizationUnramifiedComplexProjection ru = normalizationUnramifiedComplexProjection qu :=
      Subtype.ext r.property
    obtain ⟨g, hg⟩ := normalizationUnramifiedComplexProjection_isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hEq
    exact ⟨g, Subtype.ext (congrArg (fun r : NormalizationUnramifiedComplexPoints => r.val) hg)⟩
  exact Equiv.ofBijective f ⟨hInj, hSurj⟩

end

end Uniruledness.AbelianCover
