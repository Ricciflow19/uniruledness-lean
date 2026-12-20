import Uniruledness.AbelianCover.FramedTransverseDualSphere
import Uniruledness.AbelianCover.MarkedCircleNativeBeltFlow
import Uniruledness.AbelianCover.NativeCircleDualSphereCancellation
import Uniruledness.AbelianCover.NativeTwoSphereTracePSC

/-! On a simply connected non-spin six-manifold, positive scalar
curvature descends across a single framed circle surgery by performing
a framed surgery on its transverse dual two-sphere. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev NormalSphere := sphere (0 : Euc 4) 1

local instance circlePSCDescentCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance circlePSCDescentBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M Y I : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
  [ChartedSpace (Euc 6) M] [IsManifold H ∞ M]
  [ChartedSpace (Euc 6) Y] [IsManifold H ∞ Y]

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 950000 in
/-- A single actual framed circle surgery on a simply connected
source with an odd tangent sphere admits a canceling framed
two-sphere surgery. PSC on the outgoing marked manifold therefore
pulls back to the original source. -/
theorem FramedCircleFamilySurgeryCover.psc_descent_of_unframed_tangent_sphere
    (T : FramedInteriorCircleTube H M 5) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc 5) b))
    (hOff : EqOn ρ (fun _ => b) T.tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover (fun _ : Unit => T) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hρ)) Y)
    (hOdd : HasUnframedTangentSphere (V := Euc 6) (W := M) I)
    (hDim : finrank ℝ (Euc 6) = Fintype.card I)
    (hI : 3 ≤ Fintype.card I) (u : sphere (0 : EuclideanSpace ℝ I) 1)
    (hY : HasEuclideanSixPSC Y) : HasEuclideanSixPSC M := by
  let q : Belt := ⟨EuclideanSpace.single (0 : Fin 5) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let q₀ : NormalSphere := ⟨EuclideanSpace.single (0 : Fin 4) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hDisj : Pairwise (fun i j : Unit => Disjoint T.tube.target T.tube.target) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  let t := (a + b) / 2
  have hat : a < t := by dsimp [t]; linarith
  have htb : t < b := by dsimp [t]; linarith
  obtain ⟨R, D, w, hR, hSrc, hD, hDi, hJ, hJEmb, hE, hEEmb, hZero, hUnique, hTrans⟩ :=
    S.exists_framed_transverse_dualSphere hOdd hDim hI u ha hab
      (fun _ => hb) hDisj (fun _ => hRadius) (fun _ => hBelow) (fun _ => hOff) () q hat htb
  let s := R / 2
  let r := s / 2
  have hs : 0 < s := half_pos hR
  have hr : 0 < r := half_pos hs
  have hrs : r < s := by dsimp [r]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨κ, hκ, hκRadius, hκBelow, _⟩ := exists_framedTube_radial_cutoff_constant_outside D hSrc hsR
  let := twoSphereSurgeryCapEuclideanChartedSpace s
  let := twoSphereSurgeryCap_isManifold s
  obtain ⟨e, hES, hET, _, _, hPolar, he, hei, hCompact, hHaus, _⟩ :=
    exists_framedTwoSphereSurgery_of_prescribed_cutoff D hSrc hD hDi w q₀ hr hrs hsR κ hκ
      hκRadius (hκBelow s le_rfl)
  let Z := OpenOverlapGlue e
  let := openOverlapChartedSpace (E := Euc 6) e
  let := openOverlapGlue_isManifold e he hei
  let : CompactSpace Z := hCompact
  let : T2Space Z := hHaus
  have hTrace₂ := exists_framedTwoSphereSurgery_native_trace_flow D hSrc hD hDi w q₀
    (by norm_num : (0 : ℝ) < 1) hr hrs hsR κ hκ hκRadius (hκBelow s le_rfl)
      e hES hET hPolar he hei
  have hTrace₁ := S.exists_marked_native_belt_flow T ha hab hb ρ hρ hRadius hBelow q
    (by norm_num : (0 : ℝ) < 1)
  have hZ := hTrace₂.psc (by norm_num : (0 : ℝ) < 1) hr (fun z => D (z, 0)) hY
  have hSingle (z : Core) : D (z, 0) ∈ range (S.beltSphere (ha.trans hab) ()) → z = w := by
    rintro ⟨v, heq⟩
    exact (hUnique () z v heq.symm).2.1
  obtain ⟨E⟩ := exists_native_circle_dualSphere_cancellation (by norm_num : (0 : ℝ) < 1)
    ha (by norm_num : (0 : ℝ) < 1) hr (S.beltSphere (ha.trans hab) ()) (fun z => D (z, 0))
    hTrace₁ hTrace₂ hE hJ hEEmb hJEmb q w hZero.symm hSingle (hTrans.symm hJ hE)
  exact hZ.of_diffeomorph E

end

end Uniruledness.AbelianCover
