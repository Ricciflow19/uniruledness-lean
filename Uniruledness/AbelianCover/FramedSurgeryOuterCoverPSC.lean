import Uniruledness.AbelianCover.FramedSurgeryPositiveMetric

/-! Use the complete exterior cylinder to supply the handle overlap. -/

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
private abbrev Cylinder (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Metric (I : Type u) (n : ℕ) [Fintype I] (P : Type u) [TopologicalSpace P]
    [ChartedSpace (Coord I n) P] [IsManifold (Model I n) ∞ P] :=
  ContMDiffRiemannianMetric (Model I n) ∞ (Coord I n) (TangentSpace (M := P) (Model I n))

set_option maxHeartbeats 2600000 in
/-- Use an extended logarithmic cylinder to cover the exterior together
with the unchanged outer part. An exterior metric matching the standard
product below the handle radius supplies the metric on the compact surgery.
The maximum normal scale is chosen before the exterior tube. -/
theorem exists_framedSurgery_psc_from_exterior_cover
    [ChartedSpace (Coord I n) M] [IsManifold (Model I n) ∞ M]
    (eDisk : (I → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y) (hn : 1 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (b : ℝ) (hb : 0 < b) :
    ∃ c₀ > 0, ∀ (tube : OpenPartialHomeomorph (Sphere E × V) M)
      (_ : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) (Model I n) ∞ tube tube.source)
      (_ : ContMDiffOn (Model I n) ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
      {a R δ l r : ℝ} (_ : 1 < a) (_ : a < δ) (_ : δ < b) (_ : b < l) (_ : l < r) (_ : r < R)
      (_ : tube.source = univ ×ˢ ball (0 : V) R),
      ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
        {x | a < ρ x} = (tube '' (univ ×ˢ closedBall (0 : V) a))ᶜ ∧
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
        let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
        let D := nativeSurgeryHandleOpen (E := E) (V := V) b
        letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
        letI : IsManifold 𝓘(ℝ, E × Euc n) ω (E × Sphere V) := productSelf_isManifold
        let L := nativeSurgeryHandleBasis eDisk n
        letI : ChartedSpace (Coord I n) D := realLinearChartedSpace (M := D) L.symm
        letI : IsManifold (Model I n) ∞ D := realLinearChartedSpace_isManifold (M := D) (n := ∞) L.symm
        ∃ (e : OpenPartialHomeomorph U D)
          (he : ContMDiffOn (Model I n) (Model I n) ∞ e e.source)
          (hei : ContMDiffOn (Model I n) (Model I n) ∞ e.symm e.target)
          (F : OpenPartialHomeomorph (Cylinder E V) U) (W : Opens U),
          e.source = {x | ρ x.1 < b} ∧
          (∀ x ∈ e.source, let z := tube.symm x.1;
            (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
          F.source = {y | y.1.1 ∈ Ioo (Real.log a) (Real.log r)} ∧
          (∀ y ∈ F.source, (F y).1 = tube (y.1.2, Real.exp y.1.1 • (y.2 : V))) ∧
          ContMDiffOn (CylModel m n) (Model I n) ∞ F F.source ∧
          ContMDiffOn (Model I n) (CylModel m n) ∞ F.symm F.target ∧
          (∀ x : U, x ∈ F.target ∨ x ∈ W) ∧
          (∀ y ∈ F.source, F y ∈ W ↔ Real.log l < y.1.1) ∧
          ∀ (c : ℝ), 0 < c → c ≤ c₀ → ∀ G₀ : Metric I n U,
            (∀ q : U, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ q) (chartAt (Coord I n) q q)) →
            (∀ y ∈ F.source, y.1.1 < Real.log b → ∀ u w : (ℝ × Euc m) × Euc n,
              let D₀ := mfderiv (CylModel m n) (Model I n) F y
              G₀.inner (F y) (D₀ u) (D₀ w) = framedSurgeryCylinderPairing c y u w) →
            letI := openOverlapChartedSpace (E := Coord I n) e
            letI := openOverlapGlue_isManifold e he hei
            CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
              ∃ G : Metric I n (OpenOverlapGlue e), ∀ q : OpenOverlapGlue e,
                positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G q) (chartAt (Coord I n) q q) := by
  obtain ⟨c₀, hc₀, hAttach⟩ := exists_framedSurgery_psc_uniform_in_tube
    (M := M) (m := m) (n := n) eDisk hDisk hn p₀ q₀ b hb
  refine ⟨c₀, hc₀, ?_⟩
  intro tube hTube hTubeInv a R δ l r ha haδ hδb hbl hlr hrR hSource
  have ha' := zero_lt_one.trans ha
  have hal := haδ.trans (hδb.trans hbl)
  obtain ⟨ρ, hρ, hExterior, hRadius, hBelow, e, he, hei, F₀, hES, hSwap, hFS₀, hFE₀, _, _, hCap⟩ :=
    hAttach tube hTube hTubeInv ha haδ hδb (hbl.trans (hlr.trans hrR)) hSource
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let U' := framedTubeExterior tube (hal.trans (hlr.trans hrR)) hSource
  have hU : U = U' := Opens.ext hExterior
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let W' := framedTubeExterior tube (hlr.trans hrR) hSource
  let W : Opens U := ⟨Subtype.val ⁻¹' W', W'.isOpen.preimage continuous_subtype_val⟩
  let Data (X : Opens M) := ∃ F : OpenPartialHomeomorph (Cylinder E V) X,
      F.source = {y | y.1.1 ∈ Ioo (Real.log a) (Real.log r)} ∧
      (∀ y ∈ F.source, (F y).1 = tube (y.1.2, Real.exp y.1.1 • (y.2 : V))) ∧
      ContMDiffOn (CylModel m n) (Model I n) ∞ F F.source ∧ ContMDiffOn (Model I n) (CylModel m n) ∞ F.symm F.target ∧
      (∀ x : X, x ∈ F.target ∨ x.1 ∈ W') ∧ ∀ y ∈ F.source, (F y).1 ∈ W' ↔ Real.log l < y.1.1
  have hLong' : Data U' :=
    exists_framedSurgeryExterior_cover (Model I n) (m := m) (n := n) p₀ q₀ tube hTube hTubeInv
      ha' hal hlr hrR hSource
  have hLong : Data U := hU.symm ▸ hLong'
  obtain ⟨F, hFS, hFE, hFSmooth, hFInv, hCover, hW⟩ := hLong
  refine ⟨ρ, hρ, hExterior, hRadius, hBelow, e, he, hei, F, W, hES, hSwap, hFS, hFE, hFSmooth, hFInv, hCover, hW, ?_⟩
  intro c hc hc₀' G₀ hPSC hCyl
  apply hCap c hc hc₀' G₀ hPSC
  intro y hy u w
  have hyStrip := hy
  rw [hFS₀] at hyStrip
  have hyF : y ∈ F.source := by
    rw [hFS]
    exact ⟨hyStrip.1, hyStrip.2.trans (Real.log_lt_log hb (hbl.trans hlr))⟩
  have hMaps : (F₀ : Cylinder E V → U) =ᶠ[𝓝 y] F := by
    filter_upwards [F₀.open_source.eventually_mem hy, F.open_source.eventually_mem hyF] with z hz hzf
    exact Subtype.ext ((hFE₀ z hz).trans (hFE z hzf).symm)
  let A : (ℝ × Euc m) × Euc n →L[ℝ] Coord I n := mfderiv (CylModel m n) (Model I n) F₀ y
  let B : (ℝ × Euc m) × Euc n →L[ℝ] Coord I n := mfderiv (CylModel m n) (Model I n) F y
  have hA : A = B := hMaps.mfderiv_eq
  change G₀.inner (F₀ y) (A u) (A w) = _
  rw [hA, hMaps.self_of_nhds]
  exact hCyl y hyF hyStrip.2 u w

end

end Uniruledness.AbelianCover
