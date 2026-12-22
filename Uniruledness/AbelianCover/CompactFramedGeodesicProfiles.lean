import Uniruledness.AbelianCover.CompactFramedGeodesicData
import Uniruledness.AbelianCover.CompactGeodesicSurgeryProfiles
import Uniruledness.AbelianCover.CompactSurgeryRoundCylinders
import Uniruledness.AbelianCover.FramedGeodesicProfile
import Uniruledness.AbelianCover.FramedTubeChartMetricChange
import Uniruledness.AbelianCover.SurgeryRoundCollarNaturality

/-! Construct a native framed surgery profile using compact geodesic charts. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev NativeMetric :=
  ContMDiffRiemannianMetric 𝓘(ℝ, I → ℝ) ∞ (I → ℝ) (TangentSpace (M := M) 𝓘(ℝ, I → ℝ))

set_option maxHeartbeats 1900000 in
/-- The compact chart phases give the same slice metric wherever two
charts describe the same point of the framed tube. -/
theorem CompactFramedGeodesicData.slice_change {Λ : Type*}
    (G : NativeMetric (I := I) (M := M)) (tube : OpenPartialHomeomorph (Sphere E × V) M) {R : ℝ}
    (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (A : CompactFramedGeodesicData (m := m) (n := n) G tube R Λ)
    (i j : Λ) (y : Sphere E × Sphere V) (t : ℝ) (ht : 0 ≤ t) (ht' : t < A.radius) :
    let Ci := surgerySphereSliceChart (m := m) (n := n) (A.basePole i) (A.normalPole i)
    let Cj := surgerySphereSliceChart (m := m) (n := n) (A.basePole j) (A.normalPole j)
    let f := surgeryCylinderSphereChart (k := n) (A.normalPole j) ∘ (surgeryCylinderSphereChart (k := n) (A.normalPole i)).symm
    let h := surgeryCylinderSphereChart (k := m) (A.basePole j) ∘ (surgeryCylinderSphereChart (k := m) (A.basePole i)).symm
    y ∈ Ci.source → y ∈ Cj.source → Ci y ∈ A.core i → Cj y ∈ A.core j →
    coordinateMetricPullback (coordinateGeodesicSlicePullbackMetric
      (riemannianPreferredChartMatrix G (A.ambientCenter j)) (A.phase j) t) (coordinateProductMap f h) (Ci y) =
      coordinateGeodesicSlicePullbackMetric (riemannianPreferredChartMatrix G (A.ambientCenter i)) (A.phase i) t (Ci y) := by
  intro Ci Cj f h hi hj hiK hjK
  let z := Ci y
  let z' := Cj y
  let Xi (w : Slice m n) := tube ((Ci.symm w).1, t • ((Ci.symm w).2 : V))
  let Xj (w : Slice m n) := tube ((Cj.symm w).1, t • ((Cj.symm w).2 : V))
  have htr : t ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos], ht'⟩
  obtain ⟨hD, hx, hPsi⟩ := A.position i z hiK t htr
  obtain ⟨hD', hx', hPsi'⟩ := A.position j z' hjK t htr
  have hxi : Xi z = tube (y.1, t • (y.2 : V)) := by
    change tube ((Ci.symm (Ci y)).1, t • ((Ci.symm (Ci y)).2 : V)) = _
    rw [Ci.left_inv hi]
  have hxj : Xj z' = tube (y.1, t • (y.2 : V)) := by
    change tube ((Cj.symm (Cj y)).1, t • ((Cj.symm (Cj y)).2 : V)) = _
    rw [Cj.left_inv hj]
  have hCont : Continuous (fun v : Slice m n => (t, v)) := continuous_const.prodMk continuous_id
  have hiPsi : (chartAt (I → ℝ) (A.ambientCenter i) ∘ Xi) =ᶠ[𝓝 z] fun w => (A.phase i (t, w)).1 :=
    (hCont.continuousAt (x := z)).eventually hPsi
  have hjPsi : (chartAt (I → ℝ) (A.ambientCenter j) ∘ Xj) =ᶠ[𝓝 z'] fun w => (A.phase j (t, w)).1 :=
    (hCont.continuousAt (x := z')).eventually hPsi'
  exact (coordinateGeodesicSlicePullbackMetric_framedTube_overlap G tube ht (ht'.trans_le A.radius_le) hSrc
    (A.basePole i) (A.basePole j) (A.normalPole i) (A.normalPole j) (A.ambientCenter i) (A.ambientCenter j)
    y hi hj (hxi ▸ hx) (hxj ▸ hx') (A.phase i) (A.phase j) (hD.differentiableAt (by simp))
    (hD'.differentiableAt (by simp)) hiPsi.symm hjPsi.symm).symm

set_option maxHeartbeats 5100000 in
/-- The compact geodesic estimates and the base straightening construct
a common profile at any prescribed upper bound on its normal scale.
Compatibility on overlaps follows from the actual native tube maps. -/
theorem CompactFramedGeodesicData.exists_framedGeodesicProfile {Λ : Type*} [Finite Λ]
    (G : NativeMetric (I := I) (M := M))
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (I → ℝ) x x))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {R c₀ : ℝ}
    (hSrc : tube.source = univ ×ˢ ball (0 : V) R)
    (A : CompactFramedGeodesicData (m := m) (n := n) G tube R Λ)
    (hn : 1 < n) (hDim : Fintype.card (PUnit.{1} ⊕ (Fin n ⊕ Fin m)) = Fintype.card I)
    (hc₀ : 0 < c₀) : Nonempty (FramedGeodesicProfile (m := m) (n := n) G tube R c₀ Λ) := by
  let C (i : Λ) := surgerySphereSliceChart (m := m) (n := n) (A.basePole i) (A.normalPole i)
  let g (i : Λ) := riemannianPreferredChartMatrix G (A.ambientCenter i)
  let X (i : Λ) (r : ℝ) (z : Slice m n) := tube (((C i).symm z).1, r • (((C i).symm z).2 : V))
  let k (i : Λ) := chartAt (I → ℝ) (A.ambientCenter i)
  have hz0 : (0 : ℝ) ∈ Ioo (-A.radius) A.radius := ⟨by linarith [A.radius_pos], A.radius_pos⟩
  have hZero (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) :
      X i 0 z ∈ (k i).source ∧ k i (X i 0 z) = (A.phase i (0, z)).1 := by
    have h := A.position i z hz 0 hz0
    exact ⟨h.2.1, h.2.2.self_of_nhds⟩
  have hTarget (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) :
      (A.phase i (0, z)).1 ∈ (k i).target := by
    rw [← (hZero i z hz).2]
    exact (k i).map_source (hZero i z hz).1
  let : IsManifold 𝓘(ℝ, I → ℝ) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, I → ℝ) ∞ M)
  have hSm (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) : ∀ᶠ x in 𝓝 (A.phase i (0, z)).1,
      ∀ a b, ContDiffAt ℝ ∞ (fun y => g i y a b) x :=
    ((k i).open_target.eventually_mem (hTarget i z hz)).mono fun x hx a b =>
      riemannianMetricCoordinateMatrix_contDiffAt G (A.ambientCenter i) (ContinuousLinearEquiv.refl ℝ (I → ℝ)) x hx a b
  have hPD (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) : ∀ᶠ x in 𝓝 (A.phase i (0, z)).1, (g i x).PosDef :=
    ((k i).open_target.eventually_mem (hTarget i z hz)).mono fun x hx =>
      riemannianMetricCoordinateMatrix_posDef G (A.ambientCenter i) (ContinuousLinearEquiv.refl ℝ (I → ℝ)) x hx
  have hSc (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) :
      0 < coordinateScalarCurvature (g i) (coordinateChristoffel (g i)) (A.phase i (0, z)).1 := by
    rw [← (hZero i z hz).2]
    exact (riemannianMetricCoordinateMatrix_positive_chart_independent G (X i 0 z) (A.ambientCenter i) (X i 0 z)
      (mem_chart_source _ _) (hZero i z hz).1 (hG (X i 0 z))).2.2
  have hn' : 1 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  obtain ⟨R₁, hR₁, hExtend⟩ := coordinateSurgery_family_exists_roundCylinder_extension
    A.baseMetric A.core A.compact hn' A.base_symm A.base_pos A.base_smooth hc₀
  obtain ⟨S, ρ, T₀, r, τ₀, hρ, hρS, hT₀, _, _, hFlat, hRadial, hRadius, _, _, _, hCollars⟩ :=
    coordinateGeodesicSurgery_family_exists_common_profiles g A.phase A.baseMetric A.core A.compact hn' hDim
      A.smooth_germ hSm hPD hSc A.gauss A.angular_zero A.mixed_zero A.angular_round A.base_limit
      A.base_symm A.base_pos A.base_smooth (lt_min hR₁ A.radius_pos)
  have hS := hρ.trans hρS
  have h2S : ρ < 2 * S := by linarith
  have hρNear : ρ < min R₁ A.radius := by simpa only [hFlat ρ le_rfl] using (hRadius ρ h2S).2
  let Gs (i : Λ) := coordinateGeodesicSlicePullbackMetric (g i) (A.phase i)
  let H₀ (i : Λ) := coordinateSurgeryCollarMetric (Gs i)
    (productCoordinateMetric (fun x => ρ ^ 2 • Round n x) (A.baseMetric i)) ρ r τ₀
  obtain ⟨hScale, T₁, τ₁, hT₁, _, _, _, _, hSplice⟩ := hExtend ρ S T₀ hρ
    (hρNear.trans_le (min_le_left _ _)) hS hT₀ H₀
    (fun i z hz => (hCollars i z hz).1) (fun i z hz => (hCollars i z hz).2.2)
  let T := T₀ + 2 + T₁
  let rS := r S
  let B (i : Λ) (t : ℝ) := productCoordinateMetric (fun x => ρ ^ 2 • Round n x)
    (fun y => (1 - τ₁ t) • A.baseMetric i y + τ₁ t • Round m y)
  let H (i : Λ) := coordinateSurgeryCollarWithBase (H₀ i) (B i) T₀
  have hrS : 0 < rS := (hRadius S (by linarith)).1
  have hrSR : rS + S / 2 < R := by
    have hh := (hRadius (S + S / 2) (by linarith)).2.trans_le ((min_le_right _ _).trans A.radius_le)
    rw [hRadial _ (by linarith)] at hh
    change rS + (S + S / 2 - S) < R at hh
    linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hCompatible : ∀ i j (y : Sphere E × Sphere V),
      let Ci := C i
      let Cj := C j
      let P := coordinateProductMap
        (surgeryCylinderSphereChart (k := n) (A.normalPole j) ∘ (surgeryCylinderSphereChart (k := n) (A.normalPole i)).symm)
        (surgeryCylinderSphereChart (k := m) (A.basePole j) ∘ (surgeryCylinderSphereChart (k := m) (A.basePole i)).symm)
      y ∈ Ci.source → y ∈ Cj.source → Ci y ∈ A.core i → Cj y ∈ A.core j → ∀ s < 2 * S,
        H i (collarCoordinatePoint s (Ci y)) =
          coordinateMetricPullback (H j) (coordinateCollarSliceMap P) (collarCoordinatePoint s (Ci y)) := by
    intro i j y Ci Cj P hi hj hiK hjK s hs
    let a := A.normalPole i
    let a' := A.normalPole j
    let b := A.basePole i
    let b' := A.basePole j
    let f := surgeryCylinderSphereChart (k := n) a' ∘ (surgeryCylinderSphereChart (k := n) a).symm
    let h := surgeryCylinderSphereChart (k := m) b' ∘ (surgeryCylinderSphereChart (k := m) b).symm
    let z := Ci y
    have hi' := (surgerySphereSliceChart_source b a y).mp hi
    have hj' := (surgerySphereSliceChart_source b' a' y).mp hj
    have hF : DifferentiableAt ℝ f (firstCoordinateProjection z) :=
      (surgeryCylinderSphereChart_transition_contDiffAt a a' y.2 hi'.2 hj'.2).differentiableAt (by simp)
    have hH : DifferentiableAt ℝ h (secondCoordinateProjection z) :=
      (surgeryCylinderSphereChart_transition_contDiffAt b b' y.1 hi'.1 hj'.1).differentiableAt (by simp)
    have hA : coordinateMetricPullback (Round n) f (firstCoordinateProjection z) = Round n (firstCoordinateProjection z) := by
      apply surgeryCylinderSphereChart_round_pullback a a' _ ((surgeryCylinderSphereChart (k := n) a).map_source hi'.2)
      exact ((surgeryCylinderSphereChart (k := n) a).left_inv hi'.2).symm ▸ hj'.2
    have hB : coordinateMetricPullback (Round m) h (secondCoordinateProjection z) = Round m (secondCoordinateProjection z) := by
      apply surgeryCylinderSphereChart_round_pullback b b' _ ((surgeryCylinderSphereChart (k := m) b).map_source hi'.1)
      exact ((surgeryCylinderSphereChart (k := m) b).left_inv hi'.1).symm ▸ hj'.1
    have hSlice (t : ℝ) (ht : t = r s ∨ t = ρ) :
        coordinateMetricPullback (Gs j t) (coordinateProductMap f h) z = Gs i t z := by
      have ht' : 0 < t ∧ t < A.radius := by
        rcases ht with rfl | rfl
        · exact ⟨(hRadius s hs).1, (hRadius s hs).2.trans_le (min_le_right _ _)⟩
        · exact ⟨hρ, hρNear.trans_le (min_le_right _ _)⟩
      exact A.slice_change G tube hSrc i j y t ht'.1.le ht'.2 hi hj hiK hjK
    change H i (collarCoordinatePoint s z) = coordinateMetricPullback (H j) (coordinateCollarSliceMap P) (collarCoordinatePoint s z)
    exact (coordinateSurgery_roundCollar_pullback (Gs j) (Gs i) (Round n) (Round n)
      (A.baseMetric j) (A.baseMetric i) (Round m) (Round m) f h z s ρ T₀ r τ₀ τ₁ hF hH hA
      (A.base_change i j y hi hj hiK hjK) hB hSlice).symm
  have hOuter : ∀ i z, z ∈ A.core i → ∀ s ∈ Ioo S (2 * S),
      let δ := rS - S
      DifferentiableAt ℝ (A.phase i) (s + δ, z) ∧
      X i (s + δ) z ∈ (k i).source ∧
      (∀ᶠ w in 𝓝 (s + δ, z), k i (X i w.1 w.2) = (A.phase i w).1) ∧
      H i =ᶠ[𝓝 (collarCoordinatePoint s z)] coordinateMetricPullback
        (coordinateGeodesicCollarPullbackMetric (g i) (A.phase i)) (coordinateCollarRadialShift δ) := by
    intro i z hz s hs δ
    have hT : r s = s + δ := by rw [hRadial s hs.1.le]; dsimp [δ, rS]; ring
    have hT' : s + δ ∈ Ioo (-A.radius) A.radius := by
      rw [← hT]
      exact ⟨by linarith [A.radius_pos, (hRadius s hs.2).1], (hRadius s hs.2).2.trans_le (min_le_right _ _)⟩
    obtain ⟨hDiff, hSrc', hPsi⟩ := A.position i z hz (s + δ) hT'
    exact ⟨hDiff.differentiableAt (by simp), hSrc', hPsi,
      ((hSplice i z hz).2.1 s hs).trans ((hCollars i z hz).2.1 s hs)⟩
  have hInner (i : Λ) (z : Slice m n) (hz : z ∈ A.core i) (s : ℝ) (hs : s < -T) :
      H i (collarCoordinatePoint s z) =
        collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • Round n x) (Round m))
          (collarCoordinatePoint s z) := ((hSplice i z hz).2.2 s hs).self_of_nhds
  exact ⟨{
    S := S
    T := T
    ρ := ρ
    outerRadius := rS
    S_pos := hS
    T_pos := hT
    ρ_pos := hρ
    scale_lt := hScale
    outerRadius_pos := hrS
    outerRadius_add_half_lt := hrSR
    basePole := A.basePole
    normalPole := A.normalPole
    ambientCenter := A.ambientCenter
    core := A.core
    phase := A.phase
    coefficients := H
    cover := A.cover
    positive := fun i z hz => (hSplice i z hz).1
    compatible := hCompatible
    outer := hOuter
    inner := hInner }⟩

end

end Uniruledness.AbelianCover
