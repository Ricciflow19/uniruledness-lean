import Uniruledness.AbelianCover.PuncturedBidiskMeridianTransport
import Uniruledness.AbelianCover.ToricBranchLowerReferencePaths
import Uniruledness.AbelianCover.ToricBranchMovingCircleBidisk

/-!
# Comparing a labeled meridian on the two sides of a crossing
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

private abbrev X := ToricBranchArrangementRealComplement
private abbrev g := toricBranchArrangementRealComplementMap

private def realSliceCoordinates (z : X) : ℂ × ℂ := ((z.val.1 : ℂ), z.val.2)

private theorem movingCircleBase_below (i k : Fin 4) (p : ToricBranchMeridianParameters i)
    {ρ : ℝ} (hp : ToricMovingCircleInBidisk i k p ρ) :
    (toricBranchMovingMeridianCircle i (p, 0)).val.2.im < 0 := by
  have h := (toricMovingCircleBidiskPoint_base_im i k p hp).1
  change (toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, 0))).im = _ at h
  simp only [toricBranchMovingMeridianBranchValue, Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  rw [h]
  exact neg_neg_of_pos p.property.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 42000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When one labeled meridian is represented in the same crossing
bidisk on either side of a real collision, the two based classes agree
after transport along a reference path below the punctures. -/
theorem toricBranchMovingMeridian_across_crossing (i k : Fin 4) (hik : i ≠ k)
    (p q : ToricBranchMeridianParameters i) {ρ : ℝ}
    (hp : ToricMovingCircleInBidisk i k p ρ) (hq : ToricMovingCircleInBidisk i k q ρ)
    (f : C(puncturedComplexDisk ρ × puncturedComplexDisk ρ, toricComplexBranchComplement))
    (hf : ∀ v, (f v).val = toricComplexVertexMap 2
      ![((toricBranchAffineCrossingChart i k hik).symm (v.1.val, v.2.val)).1, 1,
        ((toricBranchAffineCrossingChart i k hik).symm (v.1.val, v.2.val)).2])
    (B : Path (toricBranchMovingMeridianSection p.val.1) (toricBranchMovingMeridianSection q.val.1))
    (hB : ∀ t, (B t).val.2.im < 0) :
    (((B.map g.continuous).trans ((toricBranchMovingMeridian i q).map g.continuous)).trans
      (B.map g.continuous).symm).Homotopic ((toricBranchMovingMeridian i p).map g.continuous) := by
  let P := toricMovingCircleBidiskPath i k p hp
  let Q := toricMovingCircleBidiskPath i k q hq
  let x := toricMovingCircleBidiskPoint i k p hp 0
  let y := toricMovingCircleBidiskPoint i k q hq 0
  let a := toricBranchMovingMeridianCircle i (p, 0)
  let b := toricBranchMovingMeridianCircle i (q, 0)
  obtain ⟨s₀, hs₀⟩ := toricMovingCircleBidiskPath_inactive_halfPlane i k hik p hp
  obtain ⟨s₁, hs₁⟩ := toricMovingCircleBidiskPath_inactive_halfPlane i k hik q hq
  have hx : x.2.val.im < 0 := by
    change (toricMovingCircleBidiskPoint i k p hp 0).2.val.im < 0
    rw [(toricMovingCircleBidiskPoint_base_im i k p hp).2]
    exact neg_neg_of_pos p.property.1
  have hy : y.2.val.im < 0 := by
    change (toricMovingCircleBidiskPoint i k q hq 0).2.val.im < 0
    rw [(toricMovingCircleBidiskPoint_base_im i k q hq).2]
    exact neg_neg_of_pos q.property.1
  obtain ⟨R, hR, hTransport⟩ := puncturedBidisk_meridian_transport P Q
    (div_pos p.property.1 q.property.1)
    (toricMovingCircleBidiskPath_active_positive_smul i k p q hp hq)
    hs₀ hs₁ hx hy
  let ha := movingCircleBase_below i k p hp
  let hb := movingCircleBase_below i k q hq
  let T : Path a b := toricBranchLowerStraightPath ha hb
  let e := toricBranchAffineCrossingChart i k hik
  have haE : e.symm (x.1.val, x.2.val) = realSliceCoordinates a :=
    toricMovingCircleBidiskPoint_inverse_coordinates i k hik p hp 0
  have hbE : e.symm (y.1.val, y.2.val) = realSliceCoordinates b :=
    toricMovingCircleBidiskPoint_inverse_coordinates i k hik q hq 0
  have hModel (t : I) : f (R t) = g (T t) := by
    have hCoord : e.symm ((R t).1.val, (R t).2.val) = realSliceCoordinates (T t) := by
      rw [show ((R t).1.val, (R t).2.val) = (1 - (t : ℝ)) • (x.1.val, x.2.val) +
        (t : ℝ) • (y.1.val, y.2.val) from Prod.ext (hR t).1 (hR t).2]
      rw [toricBranchAffineCrossingChart_symm_combination i k hik _ _ (sub_add_cancel 1 (t : ℝ)), haE, hbE]
      unfold realSliceCoordinates
      rw [toricBranchLowerStraightPath_coordinates ha hb t]
      apply Prod.ext
      · simp only [Prod.add_fst, Prod.smul_fst, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, smul_eq_mul]
      · rfl
    apply Subtype.ext
    rw [hf]
    change toricComplexVertexMap 2
      ![(e.symm ((R t).1.val, (R t).2.val)).1, 1, (e.symm ((R t).1.val, (R t).2.val)).2] = _
    rw [hCoord] <;> rfl
  let Rp := toricBranchMovingMeridianReferencePath i p
  let Rq := toricBranchMovingMeridianReferencePath i q
  let Cp := toricBranchMovingMeridianCirclePath i p
  let Cq := toricBranchMovingMeridianCirclePath i q
  have hRef : (B.trans Rq).Homotopic (Rp.trans T) := by
    apply toricBranchLowerReferencePaths_homotopic
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hB _
      · exact toricBranchMovingMeridianReference_stays_below i q _
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · exact toricBranchMovingMeridianReference_stays_below i p _
      · exact toricBranchLowerStraightPath_stays_below ha hb _
  have hA : g a = f x := (toricMovingCircleBidiskPoint_map i k hik p hp f hf 0).symm
  have hSmall : (((T.map g.continuous).trans (Cq.map g.continuous)).trans
      (T.map g.continuous).symm).Homotopic (Cp.map g.continuous) := by
    have h := (hTransport.map f).pathCast hA hA
    have hLeft : ((((R.trans Q).trans R.symm).map f.continuous).cast hA hA) =
        ((T.map g.continuous).trans (Cq.map g.continuous)).trans (T.map g.continuous).symm := by
      apply DFunLike.ext
      intro t
      change f (((R.trans Q).trans R.symm) t) = _
      simp only [Path.trans_apply]
      split_ifs
      · exact hModel _
      · exact toricMovingCircleBidiskPoint_map i k hik q hq f hf _
      · exact hModel (σ _)
    have hRight : (P.map f.continuous).cast hA hA = Cp.map g.continuous := by
      apply DFunLike.ext
      intro t
      exact toricMovingCircleBidiskPoint_map i k hik p hp f hf t
    rwa [hLeft, hRight] at h
  have h := referencePath_conjugated_loop_homotopic (B.map g.continuous) (Rp.map g.continuous)
    (Rq.map g.continuous) (T.map g.continuous) (Cp.map g.continuous) (Cq.map g.continuous)
    (by simpa only [Path.map_trans] using hRef.map g) hSmall
  simpa only [toricBranchMovingMeridian, Rp, Rq, Cp, Cq, Path.map_trans, Path.map_symm] using h

end

end Uniruledness.AbelianCover
