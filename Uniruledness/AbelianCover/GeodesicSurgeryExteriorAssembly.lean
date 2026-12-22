import Uniruledness.AbelianCover.CompactSurgerySphereCharts
import Uniruledness.AbelianCover.FramedSurgeryCollarMetricGluing
import Uniruledness.AbelianCover.GeodesicExteriorCollarMatching
import Uniruledness.AbelianCover.GeodesicExteriorCoordinates

/-! Assemble a framed exterior from geodesic profile collars. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Cylinder (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Slice (m n : ℕ) := Fin n ⊕ Fin m → ℝ
private abbrev Indices (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m)
private abbrev Coords (m n : ℕ) := Indices m n → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric (I : Type*) [Fintype I] (P : Type*) [TopologicalSpace P] [ChartedSpace (I → ℝ) P]
    [IsManifold (Model I) ∞ P] := ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := P) (Model I))

set_option maxHeartbeats 4700000 in
/-- Geodesic collar profiles on the open interiors of a compact sphere
cover produce the native PSC exterior. The outer germ returns to the
original metric, and the inner germ supplies the standard cylinder
pairing required by the surgery handle. -/
theorem exists_geodesicSurgeryExterior_metric {Λ : Type*}
    (G : NativeMetric I M)
    (hG : ∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (I → ℝ) x x))
    (U : Opens M) (W : Opens U)
    (F : OpenPartialHomeomorph (Cylinder E V) U)
    (hF : ContMDiffOn (CylModel m n) (Model I) ∞ F F.source)
    (hFi : ContMDiffOn (Model I) (CylModel m n) ∞ F.symm F.target)
    (tube tube' : OpenPartialHomeomorph (Sphere E × V) M)
    (a b l u d δ c : ℝ)
    (hFS : F.source = {y | y.1.1 ∈ Ioo a u})
    (hFE : ∀ y ∈ F.source, (F y).1 = tube' (y.1.2, Real.exp y.1.1 • (y.2 : V)))
    (hCover : ∀ x : U, x ∈ F.target ∨ x ∈ W)
    (hW : ∀ y ∈ F.source, F y ∈ W ↔ l < y.1.1)
    (hRadius : ∀ t ∈ Ioo l u, ∀ x v, ‖v‖ = 1 → tube' (x, Real.exp t • v) = tube (x, (t + δ - d) • v))
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Λ → Sphere E) (q : Λ → Sphere V) (pA : Λ → M)
    (K : Λ → Set (Slice m n))
    (hK : ∀ y : Sphere E × Sphere V, ∃ i,
      y ∈ (surgerySphereSliceChart (m := m) (n := n) (p i) (q i)).source ∧
        surgerySphereSliceChart (p i) (q i) y ∈ interior (K i))
    (Ψ : Λ → ℝ × Slice m n → (I → ℝ) × (I → ℝ))
    (H : Λ → Coords m n → Matrix (Indices m n) (Indices m n) ℝ) :
    let C (i : Λ) := surgerySphereSliceChart (m := m) (n := n) (p i) (q i)
    let S (i j : Λ) := coordinateCollarSliceMap (coordinateProductMap
      (surgeryCylinderSphereChart (k := n) (q j) ∘ (surgeryCylinderSphereChart (k := n) (q i)).symm)
      (surgeryCylinderSphereChart (k := m) (p j) ∘ (surgeryCylinderSphereChart (k := m) (p i)).symm))
    (∀ i z, z ∈ K i → ∀ s, s + d ∈ Ioo a u → positiveSmoothCoordinateMetricAt (H i) (collarCoordinatePoint s z)) →
    (∀ i j y, y ∈ (C i).source → y ∈ (C j).source → C i y ∈ K i → C j y ∈ K j →
      ∀ s, s + d ∈ Ioo a u → H i (collarCoordinatePoint s (C i y)) =
        coordinateMetricPullback (H j) (S i j) (collarCoordinatePoint s (C i y))) →
    (∀ i z, z ∈ K i → ∀ s, s + d ∈ Ioo l u →
      DifferentiableAt ℝ (Ψ i) (s + δ, z) ∧
      tube (((C i).symm z).1, (s + δ) • (((C i).symm z).2 : V)) ∈ (chartAt (I → ℝ) (pA i)).source ∧
      (∀ᶠ w in 𝓝 (s + δ, z), chartAt (I → ℝ) (pA i)
        (tube (((C i).symm w.2).1, w.1 • (((C i).symm w.2).2 : V))) = (Ψ i w).1) ∧
      H i =ᶠ[𝓝 (collarCoordinatePoint s z)] coordinateMetricPullback
        (coordinateGeodesicCollarPullbackMetric (riemannianPreferredChartMatrix G (pA i)) (Ψ i))
        (coordinateCollarRadialShift δ)) →
    (∀ i z, z ∈ K i → ∀ s, s + d < b → H i (collarCoordinatePoint s z) =
      collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => c • Round n x) (Round m))
        (collarCoordinatePoint s z)) →
    ∃ G' : NativeMetric I U,
      (∀ x : U, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' x) (chartAt (I → ℝ) x x)) ∧
      (∀ x ∈ W, ∀ v w : I → ℝ, G'.inner x v w = G.inner x.1 v w) ∧
      ∀ y ∈ F.source, y.1.1 < b → ∀ v w : (ℝ × Euc m) × Euc n,
        let D := mfderiv (CylModel m n) (Model I) F y
        G'.inner (F y) (D v) (D w) = framedSurgeryCylinderPairing c y v w := by
  intro C S hPos hJoin hOuter hRound
  let Q (i : Λ) := surgeryCylinderChartInverse (m := m) (n := n) (p i) (q i) d
  let P (i : Λ) := (Q i).trans F
  let B (z : Coords m n) := (collarCoordinateComponents z).2
  let O (i : Λ) := (P i).target ∩ (P i).symm ⁻¹' (B ⁻¹' interior (K i))
  have hO (i : Λ) : IsOpen (O i) := (P i).isOpen_inter_preimage_symm
    (isOpen_interior.preimage (collarCoordinateComponents (I := Fin n ⊕ Fin m)).continuous.snd)
  let angular (y : Cylinder E V) : Sphere E × Sphere V := (y.1.2, y.2)
  have hQ (i : Λ) (y : Cylinder E V) (hy : angular y ∈ (C i).source) : y ∈ (Q i).target :=
    (surgeryCylinderChartInverse_target (p i) (q i) d y).mpr
      ((surgerySphereSliceChart_source (p i) (q i) (angular y)).mp hy)
  have hC (i : Λ) (y : Cylinder E V) : (Q i).symm y = collarCoordinatePoint (y.1.1 - d) (C i (angular y)) := by
    rw [show (Q i).symm y = _ from surgeryCylinderChartInverse_symm_apply (p i) (q i) d y]
    rfl
  have hU (y : Cylinder E V) (hy : y ∈ F.source) : ∃ i, F y ∈ O i := by
    obtain ⟨i, hyS, hyK⟩ := hK (angular y)
    have hyQ := hQ i y hyS
    refine ⟨i, ⟨F.map_source hy, ?_⟩, ?_⟩
    · change F.symm (F y) ∈ (Q i).target
      rwa [F.left_inv hy]
    · change B ((Q i).symm (F.symm (F y))) ∈ interior (K i)
      rw [F.left_inv hy, hC]
      exact hyK
  have hOcover (x : U) : x ∈ W ∨ ∃ i, x ∈ O i := by
    rcases hCover x with hx | hx
    · obtain ⟨i, hi⟩ := hU (F.symm x) (F.map_target hx)
      exact Or.inr ⟨i, F.right_inv hx ▸ hi⟩
    · exact Or.inl hx
  have hDS (i : Λ) (x : U) (hx : x ∈ O i) : angular (F.symm x) ∈ (C i).source ∧
      C i (angular (F.symm x)) ∈ K i ∧ (F.symm x).1.1 ∈ Ioo a u := by
    have hxQ : F.symm x ∈ (Q i).target := hx.1.2
    have hxF : F.symm x ∈ F.source := F.map_target hx.1.1
    refine ⟨(surgerySphereSliceChart_source (p i) (q i) _).mpr ((surgeryCylinderChartInverse_target _ _ _ _).mp hxQ),
      interior_subset ?_, ?_⟩
    · have h := hx.2
      change B ((Q i).symm (F.symm x)) ∈ interior (K i) at h
      rw [hC] at h
      exact h
    · rw [hFS] at hxF
      exact hxF
  have hUpos (x : U) (_ : x ∈ W) : positiveSmoothCoordinateMetricAt
      (riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) x) (chartAt (I → ℝ) x x) :=
    openSubsetRiemannianMetric_positiveSmoothAt U G x (ContinuousLinearEquiv.refl ℝ (I → ℝ)) _
      ((chartAt (I → ℝ) x).map_source (mem_chart_source _ _)) (hG x.1)
  refine exists_framedSurgeryExterior_metric_from_collars (openSubsetRiemannianMetric U G) W W.isOpen hUpos
    F hF hFi L p q d c b O hO hOcover (fun y hy _ => hU y hy) H (fun _ _ hx => hx.1) ?_ ?_ ?_ ?_
  · intro i x hx
    obtain ⟨_, hz, ht⟩ := hDS i x hx
    change positiveSmoothCoordinateMetricAt (H i) ((Q i).symm (F.symm x))
    rw [hC]
    exact hPos i _ hz _ (by rwa [sub_add_cancel])
  · intro i j x hi hj
    obtain ⟨hiC, hiK, ht⟩ := hDS i x hi
    obtain ⟨hjC, hjK, _⟩ := hDS j x hj
    change H i ((Q i).symm (F.symm x)) = coordinateMetricPullback (H j) (S i j) ((Q i).symm (F.symm x))
    rw [hC]
    exact hJoin i j _ hiC hjC hiK hjK _ (by rwa [sub_add_cancel])
  · intro i p₁ x hx hxW hp₁
    let y := F.symm x
    let s := y.1.1 - d
    let z := C i (angular y)
    let w := collarCoordinatePoint s z
    have hzy : w = (Q i).symm y := (hC i y).symm
    have hyQ : y ∈ (Q i).target := hx.1.2
    have wQ : w ∈ (Q i).source := hzy.symm ▸ (Q i).map_target hyQ
    have hyFw : y ∈ F.source := F.map_target hx.1.1
    have hwY : Q i w = y := by rw [hzy]; exact (Q i).right_inv hyQ
    have hwF : Q i w ∈ F.source := hwY.symm ▸ hyFw
    have hwP : w ∈ (P i).source := ⟨wQ, hwF⟩
    have hxP : P i w = x := by
      change F (Q i w) = x
      rw [hwY, F.right_inv hx.1.1]
    obtain ⟨_, hzK, ht⟩ := hDS i x hx
    have hyL : l < y.1.1 := (hW y hyFw).mp ((F.right_inv hx.1.1).symm ▸ hxW)
    have hTime : s + d ∈ Ioo l u := by
      change y.1.1 - d + d ∈ _
      rw [sub_add_cancel]
      exact ⟨hyL, ht.2⟩
    obtain ⟨hDiff, hAmbient, hPhi, hGerm⟩ := hOuter i z hzK s hTime
    have hP : MDifferentiableAt (Model (Indices m n)) (Model I) (P i) w := by
      have hQd := (((surgeryCylinderChartInverse_smooth (p i) (q i) d).1).contMDiffAt
        ((Q i).open_source.mem_nhds wQ)).mdifferentiableAt (by simp)
      have hFd := (hF.contMDiffAt (F.open_source.mem_nhds hwF)).mdifferentiableAt (by simp)
      exact hFd.comp w hQd
    have hB : (P i w).1 ∈ (chartAt (I → ℝ) (pA i)).source := by
      rw [hxP, ← F.right_inv hx.1.1, hFE y hyFw, hRadius _ ⟨hyL, ht.2⟩ _ _ (norm_eq_of_mem_sphere y.2)]
      have hZY : (C i).symm z = angular y := (C i).left_inv (hDS i x hx).1
      have hD : y.1.1 + δ - d = s + δ := by dsimp [s]; ring
      rw [hD]
      simpa only [hZY, angular] using hAmbient
    have hPhi' : ∀ᶠ t in 𝓝 (s + δ, z), chartAt (I → ℝ) (pA i)
        (tube ((surgeryCylinderSphereChart (k := m) (p i)).symm (secondCoordinateProjection t.2),
          t.1 • ((surgeryCylinderSphereChart (k := n) (q i)).symm (firstCoordinateProjection t.2) : V))) =
          (Ψ i t).1 := hPhi.mono fun t ht' => by
      rw [surgerySphereSliceChart_symm_apply] at ht'
      exact ht'
    have hCoord := geodesicExterior_chart_eventuallyEq_position U F tube tube' (p i) (q i) (pA i)
      s d δ l u z (Ψ i) wQ hwF hTime hFE hRadius hPhi'
    change H i ((Q i).symm y) = coordinateMetricPullback
      (riemannianPreferredChartMatrix (openSubsetRiemannianMetric U G) p₁)
      (chartAt (I → ℝ) p₁ ∘ P i) ((Q i).symm y)
    rw [← hzy]
    exact geodesicExteriorCollar_matches_restricted_metric U G (Ψ i) (P i) (H i) z s δ (pA i) p₁
      hDiff hP (hxP.symm ▸ hp₁) hB hCoord hGerm
  · intro i y hy hCut hyO
    have hY : F.symm (F y) = y := F.left_inv hy
    have hz : C i (angular y) ∈ K i := by
      have h := (hDS i (F y) hyO).2.1
      rwa [hY] at h
    rw [hC]
    exact hRound i _ hz _ (by rwa [sub_add_cancel])

end

end Uniruledness.AbelianCover
