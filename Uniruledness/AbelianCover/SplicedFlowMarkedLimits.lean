import Uniruledness.AbelianCover.SplicedFlowCollarTransport
import Uniruledness.AbelianCover.OpenChartOrbitLimits

/-! Native limiting sets transported through a regular splice,
and their test for connecting trajectories at the marked level. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M W : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [TopologicalSpace W] [T2Space W] [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W]

set_option maxHeartbeats 9000000 in
/-- Agreement of orbit limits at a retained level transfers to the
marked level along the specified product tracks of the splice. -/
theorem tendsto_splicedFlow_iff_native_at_marked_level
    (f : M → ℝ) (F : W → ℝ)
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hF : ContMDiff (J (I → ℝ)) R ∞ F)
    (A : CompactGradientLikeFlow (D := I → ℝ) f) (H : CompactGradientLikeFlow (D := I → ℝ) F)
    (P : OpenPartialHomeomorph M W)
    (hP : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P P.source)
    (hPi : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P.symm P.target)
    {l a u t : ℝ} (ha : a ∈ Ioo l u) (ht : t ∈ Ioo l u)
    (hS : f ⁻¹' Ioo l u ⊆ P.source) (hT : F ⁻¹' Ioo l u ⊆ P.target)
    (hPf : ∀ x ∈ P.source, F (P x) = f x)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (F ⁻¹' Icc l u))
    (hPosA : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    (hPosH : ∀ y, F y ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R F y (H.field y))
    {d : ℕ} (A₀ : RegularLevelAtlas (I := I) f a d)
    (x : {x // f x = a}) (p : M)
    (L : Filter ℝ) (hShift : ∀ s : ℝ, Tendsto (fun r => s + r) L L)
    (hTail : ∀ y, f y = t →
      ((Tendsto (fun s => H.flow (P y, s)) L (𝓝 (P p))) ↔ Tendsto (fun s => A.flow (y, s)) L (𝓝 p))) :
    let V := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field
    let sV (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (V z)
    let sH (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (H.field z)
    ∀ (_hLift : ∀ z, F z ∈ Ioo l u → (sH z)⁻¹ • H.field z = (sV z)⁻¹ • V z),
      (Tendsto (fun r => H.flow (P x.val, r)) L (𝓝 (P p))) ↔
        Tendsto (fun r => A.flow (x.val, r)) L (𝓝 p) := by
  intro V sV sH hLift
  let : Nonempty {x // f x = a} := ⟨x⟩
  obtain ⟨s, r, hs, hr⟩ := exists_splicedFlow_collar_transport f F hf hF A H P hP hPi ha hS hT hPf
    hK hL hPosA hPosH A₀ hLift x ht
  have hShiftH := tendsto_orbit_iff_shifted H.flow H.flow_zero H.flow_add L hShift (P x.val) (P p) r
  rw [hr] at hShiftH
  exact hShiftH.symm.trans ((hTail _ hs).trans
    (tendsto_orbit_iff_shifted A.flow A.flow_zero A.flow_add L hShift x.val p s))

set_option maxHeartbeats 5500000 in
omit [DecidableEq I] [T2Space W] in
/-- Every orbit connecting two critical heights on opposite sides
of a level meets that level with the same limiting endpoints. -/
theorem exists_markedLevel_point_of_connecting_orbit
    {F : W → ℝ} (hF : Continuous F) (H : CompactGradientLikeFlow (D := I → ℝ) F)
    {p q x : W} {a : ℝ} (hp : F p < a) (hq : a < F q)
    (hBot : Tendsto (fun r => H.flow (x, r)) atBot (𝓝 p))
    (hTop : Tendsto (fun r => H.flow (x, r)) atTop (𝓝 q)) :
    ∃ s : ℝ, F (H.flow (x, s)) = a ∧
      Tendsto (fun r => H.flow (H.flow (x, s), r)) atBot (𝓝 p) ∧
      Tendsto (fun r => H.flow (H.flow (x, s), r)) atTop (𝓝 q) := by
  have hB := (hF.continuousAt.tendsto.comp hBot).eventually (Iio_mem_nhds hp)
  have hT := (hF.continuousAt.tendsto.comp hTop).eventually (Ioi_mem_nhds hq)
  obtain ⟨s, hs⟩ := eventually_atBot.mp hB
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hT
  let u := max s u₀
  have hCont : Continuous (fun r => F (H.flow (x, r))) :=
    hF.comp (H.smooth_flow.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (le_max_left s u₀) hCont.continuousOn
    ⟨(hs s le_rfl).le, (hu₀ u (le_max_right _ _)).le⟩
  exact ⟨r, hr, tendsto_atBot_orbit_of_time_shift H.flow H.flow_add hBot r,
    tendsto_atTop_orbit_of_time_shift H.flow H.flow_add hTop r⟩

end

end Uniruledness.AbelianCover
