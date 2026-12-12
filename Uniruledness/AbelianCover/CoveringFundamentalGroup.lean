import Mathlib.Topology.Homotopy.Lifting

/-!
# Injectivity on fundamental groups for an ordinary covering
-/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homotopy between projected paths lifts to a homotopy between
the original paths when their endpoints agree. -/
theorem coveringMap_pathQuotient_map_injective (cov : IsCoveringMap p) (a b : E) :
    Function.Injective (fun γ : Path.Homotopic.Quotient a b => γ.map ⟨p, cov.continuous⟩) := by
  intro γ δ h
  obtain ⟨r⟩ := γ
  obtain ⟨s⟩ := δ
  let R := r.map cov.continuous
  let S := s.map cov.continuous
  change Path.Homotopic.Quotient.mk R = Path.Homotopic.Quotient.mk S at h
  have hR : r.toContinuousMap = cov.liftPath R a R.source :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, r.source⟩
  have hS : s.toContinuousMap = cov.liftPath S a S.source :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, s.source⟩
  change Path.Homotopic.Quotient.mk r = Path.Homotopic.Quotient.mk s
  apply Path.Homotopic.Quotient.eq.mpr
  change r.toContinuousMap.HomotopicRel s.toContinuousMap {0, 1}
  rw [hR, hS]
  exact cov.homotopicRel_liftPath (Path.Homotopic.Quotient.eq.mp h) a R.source S.source

theorem coveringMap_fundamentalGroup_map_injective (cov : IsCoveringMap p) (a : E) :
    Function.Injective (FundamentalGroup.map ⟨p, cov.continuous⟩ a) := by
  intro γ δ h
  have he : (FundamentalGroup.toPath γ).map ⟨p, cov.continuous⟩ =
      (FundamentalGroup.toPath δ).map ⟨p, cov.continuous⟩ := congrArg FundamentalGroup.toPath h
  exact congrArg FundamentalGroup.fromPath (coveringMap_pathQuotient_map_injective cov a a he)

end

end Uniruledness.AbelianCover
