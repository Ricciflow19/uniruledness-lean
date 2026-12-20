import Uniruledness.AbelianCover.FramedRoundDualSphereTube
import Uniruledness.AbelianCover.CircleSurgeryCapProductChart
import Uniruledness.AbelianCover.TransverseDualSphereBeltCrossing

/-! The actual non-spin dual normal tube has a smooth attaching
sphere transverse to the actual marked belt in real dimension six. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1
private abbrev Core := sphere (0 : Euc 3) 1

local instance framedTransverseCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance framedTransverseBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M Y ι I : Type} [Finite ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
  [ChartedSpace (Euc 6) M] [IsManifold H ∞ M]
  [ChartedSpace (Euc 6) Y] [IsManifold H ∞ Y]
  {A : ι → FramedInteriorCircleTube H M 5} {a b : ℝ}
  {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 14000000 in
/-- There is a smooth framed two-sphere tube whose zero section
meets the distinguished actual belt once and transversely. -/
theorem exists_framed_transverse_dualSphere
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hOdd : HasUnframedTangentSphere (V := Euc 6) (W := M) I)
    (hDim : finrank ℝ (Euc 6) = Fintype.card I)
    (hI : 3 ≤ Fintype.card I) (u : sphere (0 : EuclideanSpace ℝ I) 1)
    (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc 5) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (i : ι) (q : Belt) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ (R : ℝ) (T : OpenPartialHomeomorph (Core × Euc 4) Y) (w : Core),
      0 < R ∧ T.source = univ ×ˢ ball (0 : Euc 4) R ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Euc 4)) H ∞ T T.source ∧
      ContMDiffOn H ((𝓡 2).prod 𝓘(ℝ, Euc 4)) ∞ T.symm T.target ∧
      ContMDiff (𝓡 2) H ∞ (fun z => T (z, 0)) ∧ IsClosedEmbedding (fun z => T (z, 0)) ∧
      ContMDiff (𝓡 4) H ∞ (S.beltSphere (ha.trans hab) i) ∧
      IsClosedEmbedding (S.beltSphere (ha.trans hab) i) ∧
      T (w, 0) = S.beltSphere (ha.trans hab) i q ∧
      (∀ j z v, T (z, 0) = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = w ∧ v = q) ∧
      IsTransverseIntersectionAt (D := Euc 2) (D' := Euc 4) (F := Euc 6)
        (fun z => T (z, 0)) (S.beltSphere (ha.trans hab) i) w q := by
  obtain ⟨R, T, p, hR, hSrc, hT, hTi, hZero, hLocal, hUnique⟩ :=
    S.exists_framed_round_dual_sphere_tube hOdd hDim hI u (by decide : 3 ≤ 4)
      ha hab hRad hDisj hRadius hBelow hOff i q har hrb
  obtain ⟨C, hCS, hCMark, hC, hCi⟩ :=
    S.exists_cap_product_openParametrization (ha.trans hab) i q
  let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
  let w := E ((0 : ℂ) : OnePoint ℂ)
  let j (z : Core) := T (z, 0)
  let e := S.beltSphere (ha.trans hab) i
  have hJSource (z : Core) : (z, (0 : Euc 4)) ∈ T.source := by
    rw [hSrc]
    exact ⟨mem_univ _, mem_ball_self hR⟩
  have hJ : ContMDiff (𝓡 2) H ∞ j :=
    hT.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) hJSource
  have hJEmb : IsClosedEmbedding j :=
    hJ.continuous.isClosedEmbedding (fun x y he => congrArg Prod.fst
      (T.injOn (hJSource x) (hJSource y) he))
  have hESource (z : Belt) : ((0 : ℂ), z) ∈ C.source := by
    rw [hCS]
    change ‖(0 : ℂ)‖ < b
    simpa using ha.trans hab
  have hEMark (z : Belt) : C (0, z) = e z :=
    hCMark ⟨(0, z), by simpa using ha.trans hab⟩
  have hE : ContMDiff (𝓡 4) H ∞ e := by
    have h := hC.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hESource
    exact h.congr (fun z => (hEMark z).symm)
  have hEEmb : IsClosedEmbedding e :=
    hE.continuous.isClosedEmbedding (fun x y he => congrArg Prod.snd
      (C.injOn (hESource x) (hESource y) ((hEMark x).trans (he.trans (hEMark y).symm))))
  have hR' : 0 < r / (5 / 2 : ℝ) := div_pos (ha.trans har) (by norm_num)
  have hLocal' : (fun z : ℂ => j (E (z : OnePoint ℂ))) =ᶠ[𝓝 0]
      (fun z => C ((r / (5 / 2) : ℝ) • z, q)) := by
    have hBall : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 5 / 4 :=
      (isOpen_ball.eventually_mem (mem_ball_self (by norm_num : (0 : ℝ) < 5 / 4))).mono
        fun z hz => mem_ball_zero_iff.mp hz
    filter_upwards [hBall] with z hz
    change T (E (z : OnePoint ℂ), 0) = _
    rw [hLocal z hz]
    exact (hCMark _).symm
  have hTrans := transverse_dualSphere_belt_crossing C hC hCi
    (circleSurgeryCapModelCoordinates 4) q (hESource q) j p hR'.ne' hLocal'
  have hEq : (fun z : Belt => C (0, z)) = e := funext hEMark
  rw [hEq] at hTrans
  exact ⟨R, T, w, hR, hSrc, hT, hTi, hJ, hJEmb, hE, hEEmb, hZero, hUnique, hTrans⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
