import Uniruledness.AbelianCover.NormalizationComplexFundamentalGroupQuotient
import Uniruledness.AbelianCover.NormalizationTransverseTripleMeridian
import Uniruledness.AbelianCover.ToricBranchGlobalMeridians
import Uniruledness.AbelianCover.ToricBranchLineSmallCircleComparison

/-!
# Triple powers of the rectangular meridians die in the normalization
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient

noncomputable section

private abbrev D := ToricUnramifiedComplexPoints
private abbrev Y := NormalizationUnramifiedComplexPoints
private abbrev π := normalizationUnramifiedComplexProjection
private abbrev cov := normalizationUnramifiedComplexProjection_isCoveringMap
private abbrev a := toricBranchGlobalMeridianBasepoint
private abbrev f := toricBranchLinePuncturedMap

/-- The global rectangular meridians transported along a path from a
specified unramified basepoint. -/
def transportedToricBranchMeridianClass {o : D} (r : Path o a) (j : Fin 4) :
    FundamentalGroup D o :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm (toricBranchGlobalMeridianClass j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transporting the basepoint concatenates the new path with the
reference path to the rectangular cell. -/
theorem transportedToricBranchMeridianClass_fromPath {o : D} (r : Path o a) (j : Fin 4) :
    let R := r.trans ((toricBranchLineMeridianReference j).map f.continuous)
    transportedToricBranchMeridianClass r j = FundamentalGroup.fromPath (mk
      ((R.trans ((toricBranchLineRectangleCellLoop j).map f.continuous)).trans R.symm)) := by
  dsimp only [transportedToricBranchMeridianClass]
  change FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
    (FundamentalGroup.fromPath (mk ((toricBranchLineMeridian j).map f.continuous))) = _
  rw [fundamentalGroup_conjugate_fromPath]
  apply congrArg FundamentalGroup.fromPath
  simp only [toricBranchLineMeridian, Path.map_trans, ← Path.map_symm, mk_trans, mk_symm,
    pathQuotient_symm_of_trans, trans_assoc]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationFundamentalGroup_kernelElement_of_contractible_lift (q : Y)
    (γ : Path (π q) (π q)) (P : Path q q) (hP : P.map cov.continuous = γ)
    (hNull : (P.map (continuous_subtype_val : Continuous (Subtype.val : Y → normalizationComplexPoints))).Homotopic
      (Path.refl q.val)) :
    ∃ u : (normalizationUnramifiedComplexMonodromyHom (π q) ⟨q, rfl⟩).ker,
      u.val = FundamentalGroup.fromPath (mk γ) ∧ normalizationFundamentalGroup_from_monodromyKernel q u = 1 := by
  let e := normalizationUnramifiedFundamentalGroupEquivMonodromyKernel q
  let u := FundamentalGroup.fromPath (mk P)
  refine ⟨e u, ?_, ?_⟩
  · change FundamentalGroup.fromPath (mk (P.map cov.continuous)) = _
    rw [hP]
  · change (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Y, normalizationComplexPoints)) q) (e.symm (e u)) = 1
    rw [e.symm_apply_apply]
    change FundamentalGroup.fromPath (mk (P.map continuous_subtype_val)) =
      FundamentalGroup.fromPath (mk (Path.refl q.val))
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hNull)

private theorem fundamentalGroup_triple_fromPath {X : Type*} [TopologicalSpace X]
    {o : X} (C : Path o o) :
    (FundamentalGroup.fromPath (mk C)) ^ 3 = FundamentalGroup.fromPath (mk ((C.trans C).trans C)) := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
  simp only [FundamentalGroup.mul_def, mk_trans, trans_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 43000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each triple rectangular meridian is in the monodromy kernel and
maps to the identity in the actual normalization's fundamental group. -/
theorem normalizationFundamentalGroup_kills_rectangular_triple_meridian
    (q : Y) (r : Path (π q) a) (b : Fin 4) :
    ∃ u : (normalizationUnramifiedComplexMonodromyHom (π q) ⟨q, rfl⟩).ker,
      u.val = transportedToricBranchMeridianClass r (Fin.rev b) ^ 3 ∧
        normalizationFundamentalGroup_from_monodromyKernel q u = 1 := by
  obtain ⟨s, hs, hSmall, hEighth, x, hx, L, hL, hNull⟩ :=
    normalizationTransverseTripleMeridian_has_contractible_lift b
  let R := toricBranchLineSmallCircleReference b s hs hSmall
  let C := toricBranchLineSmallCircle b s hs hSmall
  let A := r.trans (R.map f.continuous)
  let γ := C.map f.continuous
  obtain ⟨P, hP, hPNull⟩ := normalizationUnramified_contractible_lift_along_reference
    A ((γ.trans γ).trans γ) hx (rfl : π q = π q) L hL hNull
  have hProj : P.map cov.continuous = (A.trans ((γ.trans γ).trans γ)).trans A.symm := by
    simpa only [Path.cast_rfl_rfl] using hP
  obtain ⟨v, hv, hvNull⟩ := normalizationFundamentalGroup_kernelElement_of_contractible_lift
    q _ P hProj hPNull
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath A.symm
  let z := e (FundamentalGroup.fromPath (mk γ))
  have hV : v.val = z ^ 3 := by
    rw [hv]
    change _ = (e (FundamentalGroup.fromPath (mk γ))) ^ 3
    rw [← map_pow, fundamentalGroup_triple_fromPath]
    exact (fundamentalGroup_conjugate_fromPath A ((γ.trans γ).trans γ)).symm
  obtain ⟨n, hn⟩ := toricBranchLineMeridianClass_is_zpow_smallCircle b s hs hSmall hEighth
  let m := (FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm).toMonoidHom.comp
    (FundamentalGroup.map f toricBranchLineMeridianBasepoint)
  have hZ : m (FundamentalGroup.fromPath (mk ((R.trans C).trans R.symm))) = z := by
    change FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
      (FundamentalGroup.fromPath (mk (((R.trans C).trans R.symm).map f.continuous))) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath A.symm (FundamentalGroup.fromPath (mk γ))
    rw [fundamentalGroup_conjugate_fromPath, fundamentalGroup_conjugate_fromPath]
    apply congrArg FundamentalGroup.fromPath
    simp only [A, γ, Path.map_trans, ← Path.map_symm, mk_trans, mk_symm,
      pathQuotient_symm_of_trans, trans_assoc]
  have hM := congrArg m hn
  rw [map_zpow, hZ] at hM
  change transportedToricBranchMeridianClass r (Fin.rev b) = z ^ n at hM
  refine ⟨v ^ n, ?_, ?_⟩
  · change v.val ^ n = transportedToricBranchMeridianClass r (Fin.rev b) ^ 3
    rw [hV, hM, ← zpow_natCast z 3, ← zpow_mul, ← zpow_natCast (z ^ n) 3, ← zpow_mul]
    exact congrArg (fun k : ℤ => z ^ k) (mul_comm ((3 : ℕ) : ℤ) n)
  · rw [map_zpow, hvNull, one_zpow]

end

end Uniruledness.AbelianCover
