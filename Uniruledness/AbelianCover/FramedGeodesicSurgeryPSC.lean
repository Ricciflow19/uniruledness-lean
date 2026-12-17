import Uniruledness.AbelianCover.CompactFramedGeodesicProfiles
import Uniruledness.AbelianCover.FramedSurgeryOuterCoverPSC
import Uniruledness.AbelianCover.SurgeryTubeProfileCoordinates

/-! A native compact surgery metric from a common geodesic profile. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I E V M : Type u} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Coord (I : Type u) (n : ℕ) := I ⊕ Fin n → ℝ
private abbrev Model (I : Type u) (n : ℕ) [Fintype I] := 𝓘(ℝ, Coord I n)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Metric (I : Type u) (n : ℕ) [Fintype I] (P : Type u) [TopologicalSpace P]
    [ChartedSpace (Coord I n) P] [IsManifold (Model I n) ∞ P] :=
  ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := P) (Model I n))

/-- A compact smooth PSC gluing along the actual annulus of a reparametrized
framed tube. The exterior and handle are attached by exchanging the two
sphere factors at the matching radius. -/
def HasFramedSurgeryPSCMetricWith
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (radial : OpenPartialHomeomorph (Sphere E × V) M → Prop) : Prop :=
    ∃ (R' : ℝ) (tube' : OpenPartialHomeomorph (Sphere E × V) M),
      Real.exp 2 < R' ∧ tube'.target = tube.target ∧ tube'.source = univ ×ˢ ball (0 : V) R' ∧
      radial tube' ∧
      ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
        {x | Real.exp 1 < ρ x} = (tube' '' (univ ×ˢ closedBall (0 : V) (Real.exp 1)))ᶜ ∧
        (∀ p v, ‖v‖ ≤ Real.exp 2 → ρ (tube' (p, v)) = ‖v‖) ∧
        ρ ⁻¹' Iio (Real.exp 2) = tube' '' (univ ×ˢ ball (0 : V) (Real.exp 2)) ∧
        let U : Opens M := ⟨{x | Real.exp 1 < ρ x}, isOpen_lt continuous_const hρ⟩
        let D := nativeSurgeryHandleOpen (E := E) (V := V) (Real.exp 2)
        letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
        letI : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
        let L := nativeSurgeryHandleBasis eDisk n
        letI : ChartedSpace (Coord I n) D := realLinearChartedSpace (M := D) L.symm
        letI : IsManifold (Model I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) L.symm
        ∃ (e : OpenPartialHomeomorph U D)
          (he : ContMDiffOn (Model I n) (Model I n) ∞ e e.source)
          (hei : ContMDiffOn (Model I n) (Model I n) ∞ e.symm e.target),
          e.source = {x | ρ x.1 < Real.exp 2} ∧
          (∀ x ∈ e.source, let z := tube'.symm x.1;
            (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
          letI := openOverlapChartedSpace (E := Coord I n) e
          letI := openOverlapGlue_isManifold e he hei
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
            ∃ G' : Metric I n (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
              positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' q) (chartAt (Coord I n) q q)

/-- A compact PSC surgery with a smooth radial reparametrization of the tube. -/
abbrev HasFramedSurgeryPSCMetric
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (tube : OpenPartialHomeomorph (Sphere E × V) M) : Prop :=
  HasFramedSurgeryPSCMetricWith (n := n) eDisk tube (IsFramedTubeRadialReparametrization tube)

/-- The surgery metric together with the common radius needed to
reparametrize the other disk factor of the handle. -/
abbrev HasFramedSurgeryPSCMetricWithRadius
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (tube : OpenPartialHomeomorph (Sphere E × V) M) : Prop :=
  HasFramedSurgeryPSCMetricWith (n := n) eDisk tube (fun tube' => Nonempty (FramedTubeRadiusProfile tube tube'))

theorem HasFramedSurgeryPSCMetricWithRadius.toSurgeryPSCMetric
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    {eDisk : (I → ℝ) ≃L[ℝ] E} {tube : OpenPartialHomeomorph (Sphere E × V) M}
    (h : HasFramedSurgeryPSCMetricWithRadius (n := n) eDisk tube) :
    HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  obtain ⟨R, tube', hR, hTarget, hSource, ⟨A⟩, hRest⟩ := h
  exact ⟨R, tube', hR, hTarget, hSource, A.isRadialReparametrization, hRest⟩

set_option maxHeartbeats 3900000 in
/-- A family of sufficiently thin geodesic profiles produces a native
PSC metric after the framed surgery. The profile aligns the logarithmic
handle annulus with the round end and the outer strip with the original
normal geodesic radius. -/
theorem exists_framedGeodesicSurgery_psc_withRadius
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M] {Λ : Type*}
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (G : Metric I n M)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {R : ℝ}
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    (hProfiles : ∀ c₀ > 0, Nonempty (FramedGeodesicProfile (m := m) (n := n) G tube R c₀ Λ)) :
    HasFramedSurgeryPSCMetricWithRadius (n := n) eDisk tube := by
  obtain ⟨c₀, hc₀, hAttach⟩ := exists_framedSurgery_psc_from_exterior_cover
    (M := M) (m := m) (n := n) eDisk hDisk hn p₀ q₀ (Real.exp 2) (Real.exp_pos _)
  obtain ⟨P⟩ := hProfiles c₀ hc₀
  let d := P.T + 2
  let δ := P.outerRadius - P.S
  let R' := Real.exp (R - (P.outerRadius - P.S - (P.T + 2)))
  let a := Real.exp 1
  let b := Real.exp 2
  let l := Real.exp (P.T + 2 + P.S)
  let u := Real.exp (P.T + 2 + P.S + P.S / 2)
  obtain ⟨ha, haδ, hδb, hbl, hlu, huR, tube', hSrc, hTgt, hRadial, hSm, hInv, hInner, hUpper, hOuter⟩ :=
    exists_surgeryTube_profileCoordinates_withRadius ((𝓡 m)) (Model I n) tube
      P.S_pos P.T_pos P.outerRadius_pos P.outerRadius_add_half_lt hSource
      (by exact hTube) (by exact hTubeInv)
  obtain ⟨ρ, hρ, hExterior, hCutRadius, hBelow, e, he, hei, F, W, hES, hSwap, hFS, hFE, hF, hFi, hCover, hW, hPSC⟩ :=
    hAttach tube' hSm hInv ha haδ hδb hbl hlu huR hSrc
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  have hI : Fintype.card I = m + 1 := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ, eDisk.toLinearEquiv.finrank_eq]
    exact Fact.out
  let L := surgeryCylinderCoefficientBasis m n hI
  have hB (s : ℝ) (hs : s + d ∈ Ioo (Real.log a) (Real.log u)) : s < 2 * P.S := by
    simpa only [d, add_sub_cancel_right] using hUpper (s + d) hs
  have hS (s : ℝ) (hs : s + d ∈ Ioo (Real.log l) (Real.log u)) : s ∈ Ioo P.S (2 * P.S) := by
    simpa only [d, add_sub_cancel_right] using (hOuter (s + d) hs).1
  have hRadius (t : ℝ) (ht : t ∈ Ioo (Real.log l) (Real.log u)) (x : Sphere E) (v : V) (hv : ‖v‖ = 1) :
      tube' (x, Real.exp t • v) = tube (x, (t + δ - d) • v) := by
    have h := (hOuter t ht).2 x v hv
    have hEq : t + δ - d = t + (P.outerRadius - P.S - (P.T + 2)) := by
      dsimp [δ, d]
      ring
    rw [hEq]
    exact h
  obtain ⟨G₀, hPos, _, hCyl⟩ := exists_geodesicSurgeryExterior_metric G hG U W F hF hFi tube tube'
    (Real.log a) (Real.log b) (Real.log l) (Real.log u) d δ (P.ρ ^ 2) hFS hFE hCover hW hRadius
    L P.basePole P.normalPole P.ambientCenter P.core P.cover P.phase P.coefficients
    (fun i z hz s hs => P.positive i z hz s (hB s hs))
    (fun i j y hy hy' hi hj s hs => P.compatible i j y hy hy' hi hj s (hB s hs))
    (fun i z hz s hs => P.outer i z hz s (hS s hs))
    (fun i z hz s hs => P.inner i z hz s (by
      rw [show Real.log b = 2 from Real.log_exp 2] at hs
      dsimp [d] at hs
      linarith))
  exact ⟨R', tube', hbl.trans (hlu.trans huR), hTgt, hSrc, hRadial, ρ, hρ, hExterior, hCutRadius, hBelow, e, he, hei, hES, hSwap,
    hPSC (P.ρ ^ 2) (sq_pos_of_pos P.ρ_pos) P.scale_lt.le G₀ hPos hCyl⟩

/-- Positive scalar curvature survives the actual framed surgery when
the normal geodesics are represented on a compatible finite compact
chart cover of the original normal tube. -/
theorem exists_framedGeodesicSurgery_psc_of_compact_charts_withRadius
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M] {Λ : Type*} [Finite Λ]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (G : Metric I n M)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {R : ℝ}
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    (A : CompactFramedGeodesicData (m := m) (n := n) G tube R Λ) :
    HasFramedSurgeryPSCMetricWithRadius (n := n) eDisk tube := by
  have hI : Fintype.card I = m + 1 := by
    rw [← Module.finrank_fintype_fun_eq_card ℝ, eDisk.toLinearEquiv.finrank_eq]
    exact Fact.out
  have hDim : Fintype.card (PUnit.{1} ⊕ (Fin n ⊕ Fin m)) = Fintype.card (I ⊕ Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_punit, Fintype.card_fin, hI]
    omega
  exact exists_framedGeodesicSurgery_psc_withRadius eDisk hDisk hn p₀ q₀ G hG tube hTube hTubeInv hSource
    (fun _ hc₀ => CompactFramedGeodesicData.exists_framedGeodesicProfile G hG tube hSource A hn hDim hc₀)

/-- The framed PSC surgery with its underlying radial reparametrization. -/
theorem exists_framedGeodesicSurgery_psc
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M] {Λ : Type*}
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (G : Metric I n M)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {R : ℝ}
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    (hProfiles : ∀ c₀ > 0, Nonempty (FramedGeodesicProfile (m := m) (n := n) G tube R c₀ Λ)) :
    HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  exact (exists_framedGeodesicSurgery_psc_withRadius eDisk hDisk hn p₀ q₀ G hG tube hTube hTubeInv hSource hProfiles).toSurgeryPSCMetric

/-- The framed PSC surgery with its underlying radial reparametrization. -/
theorem exists_framedGeodesicSurgery_psc_of_compact_charts
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M] {Λ : Type*} [Finite Λ]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (G : Metric I n M)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Coord I n) x x))
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {R : ℝ}
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    (A : CompactFramedGeodesicData (m := m) (n := n) G tube R Λ) :
    HasFramedSurgeryPSCMetric (n := n) eDisk tube := by
  exact (exists_framedGeodesicSurgery_psc_of_compact_charts_withRadius eDisk hDisk hn p₀ q₀ G hG tube hTube hTubeInv hSource A).toSurgeryPSCMetric

end

end Uniruledness.AbelianCover
