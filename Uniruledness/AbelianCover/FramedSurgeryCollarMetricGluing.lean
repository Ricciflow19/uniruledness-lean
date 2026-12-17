import Uniruledness.AbelianCover.FramedSurgeryExteriorMetric
import Uniruledness.AbelianCover.CoordinateMetricLinearConjugation

/-! Glue normal-first collar coefficient matrices on the framed exterior. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev CylModel (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Indices (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m)
private abbrev Coords (m n : ℕ) := Indices m n → ℝ
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

variable {I : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

set_option maxHeartbeats 3900000 in
/-- Glue prescribed PSC collars expressed in normal-first coordinates.
The collar transition fixes time, the metric at the outer overlap is
the ambient pullback, and the inner product gives exact agreement on
native tangent vectors in the logarithmic cylinder. -/
theorem exists_framedSurgeryExterior_metric_from_collars {Λ : Type*}
    (G : NativeMetric (I := I) (M := M)) (W : Set M) (hW : IsOpen W)
    (hG : ∀ x ∈ W, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (I → ℝ) x x))
    (F : OpenPartialHomeomorph (Cyl E V) M)
    (hF : ContMDiffOn (CylModel m n) (Model I) ∞ F F.source)
    (hFi : ContMDiffOn (Model I) (CylModel m n) ∞ F.symm F.target)
    (L : Coords m n ≃L[ℝ] (I → ℝ)) (p : Λ → Sphere E) (q : Λ → Sphere V) (d c t₀ : ℝ)
    (U : Λ → Set M) (hU : ∀ i, IsOpen (U i))
    (hCover : ∀ x : M, x ∈ W ∨ ∃ i, x ∈ U i)
    (hInnerCover : ∀ y ∈ F.source, y.1.1 < t₀ → ∃ i, F y ∈ U i)
    (H : Λ → Coords m n → Matrix (Indices m n) (Indices m n) ℝ) :
    let Q (i : Λ) := surgeryCylinderChartInverse (m := m) (n := n) (p i) (q i) d
    let E (i : Λ) := (Q i).trans F
    let S (i j : Λ) := coordinateCollarSliceMap (coordinateProductMap
      (surgeryCylinderSphereChart (k := n) (q j) ∘ (surgeryCylinderSphereChart (k := n) (q i)).symm)
      (surgeryCylinderSphereChart (k := m) (p j) ∘ (surgeryCylinderSphereChart (k := m) (p i)).symm))
    (∀ i, U i ⊆ (E i).target) →
    (∀ i x, x ∈ U i → positiveSmoothCoordinateMetricAt (H i) ((E i).symm x)) →
    (∀ i j x, x ∈ U i → x ∈ U j →
      H i ((E i).symm x) = coordinateMetricPullback (H j) (S i j) ((E i).symm x)) →
    (∀ i a x, x ∈ U i → x ∈ W → x ∈ (chartAt (I → ℝ) a).source →
      H i ((E i).symm x) = coordinateMetricPullback (riemannianPreferredChartMatrix G a)
        (chartAt (I → ℝ) a ∘ E i) ((E i).symm x)) →
    (∀ i y, y ∈ F.source → y.1.1 < t₀ → F y ∈ U i →
      H i ((Q i).symm y) = collarCoordinateMetric (fun _ => productCoordinateMetric
        (fun x => c • Round n x) (Round m)) ((Q i).symm y)) →
    ∃ G' : NativeMetric (I := I) (M := M),
      (∀ x : M, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' x) (chartAt (I → ℝ) x x)) ∧
      (∀ x ∈ W, ∀ u w : I → ℝ, G'.inner x u w = G.inner x u w) ∧
      ∀ y ∈ F.source, y.1.1 < t₀ → ∀ u w : (ℝ × Euc m) × Euc n,
        let D := mfderiv (CylModel m n) (Model I) F y
        G'.inner (F y) (D u) (D w) = framedSurgeryCylinderPairing c y u w := by
  intro Q E S hSub hPos hJoin hOld hRound
  let C (i : Λ) := framedSurgeryExteriorChart F L (p i) (q i) d
  let g (i : Λ) := coordinateMetricPullback (H i) L.symm
  have hC (i : Λ) (x : M) : C i x = L ((E i).symm x) := rfl
  have hCInv (i : Λ) : ((C i).symm : (I → ℝ) → M) = E i ∘ L.symm := rfl
  have hCS (i : Λ) : (C i).source = (E i).target := by
    rw [framedSurgeryExteriorChart_source]
    exact (OpenPartialHomeomorph.trans_target (Q i) F).symm
  have hSm (i : Λ) := (framedSurgeryExteriorChart_smooth F hF hFi L (p i) (q i) d).1
  have hInv (i : Λ) := (framedSurgeryExteriorChart_smooth F hF hFi L (p i) (q i) d).2
  have hEP (i : Λ) : ContMDiffOn 𝓘(ℝ, Coords m n) (Model I) ∞ (E i) (E i).source :=
    hF.comp ((surgeryCylinderChartInverse_smooth (p i) (q i) d).1.mono inter_subset_left) (fun _ hz => hz.2)
  refine exists_framedSurgeryExterior_metric_from_charts G W hW hG F hF hFi L p q d c t₀ U hU hCover
    hInnerCover g (fun i x hx => (hCS i).symm ▸ hSub i hx) ?_ ?_ ?_ ?_
  · intro i x hx
    let z := (E i).symm x
    have hz : z ∈ (E i).source := (E i).map_target (hSub i hx)
    change positiveSmoothCoordinateMetricAt (g i) (C i x)
    rw [hC]
    apply positiveSmoothCoordinateMetricAt_linear_change (H i) L z (hPos i x hx)
    have hNear : ∀ᶠ z' in 𝓝 z, E i z' ∈ U i :=
      ((E i).continuousAt hz).eventually (by rw [(E i).right_inv (hSub i hx)]; exact (hU i).eventually_mem hx)
    filter_upwards [(E i).open_source.eventually_mem hz, hNear] with z' hz' hx' a b
    have hP := (hPos i (E i z') hx').1
    rw [(E i).left_inv hz'] at hP
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hP.isHermitian.eq b) a
  · intro i j x hi hj
    let z := (E i).symm x
    let T := C j ∘ (C i).symm
    have hxC : x ∈ (C i).source := (hCS i).symm ▸ hSub i hi
    have hxC' : x ∈ (C j).source := (hCS j).symm ▸ hSub j hj
    have hzE : z ∈ (E i).source := (E i).map_target (hSub i hi)
    have hzQ : z ∈ (Q i).source := hzE.1
    have hyF : Q i z ∈ F.source := hzE.2
    have hT : T =ᶠ[𝓝 (L z)] L ∘ S i j ∘ L.symm :=
      framedSurgeryExteriorChart_transition_germ F L (p i) (p j) (q i) (q j) d z hzQ hyF
    have hAt : (C i).symm (L z) = x := (hC i x) ▸ (C i).left_inv hxC
    have hDi : MDifferentiableAt (Model I) (Model I) (C i).symm (L z) := by
      have hCt : L z ∈ (C i).target := (hC i x) ▸ (C i).map_source hxC
      exact ((hInv i).contMDiffAt ((C i).open_target.mem_nhds hCt)).mdifferentiableAt (by simp)
    have hDj : MDifferentiableAt (Model I) (Model I) (C j) ((C i).symm (L z)) := by
      rw [hAt]
      exact ((hSm j).contMDiffAt ((C j).open_source.mem_nhds hxC')).mdifferentiableAt (by simp)
    have hDT : DifferentiableAt ℝ T (L z) := (hDj.comp (L z) hDi).differentiableAt
    have hDS : DifferentiableAt ℝ (S i j) z := by
      have hNear := hT.comp_tendsto L.continuous.continuousAt.tendsto
      have hEq : (L.symm ∘ T ∘ L : Coords m n → Coords m n) =ᶠ[𝓝 z] S i j :=
        hNear.mono fun v hv => by simpa only [Function.comp_apply, L.symm_apply_apply] using congrArg L.symm hv
      exact (L.symm.differentiableAt.comp z (hDT.comp z L.differentiableAt)).congr_of_eventuallyEq hEq.symm
    have hH : H i z = coordinateMetricPullback (H j) (S i j) z := hJoin i j x hi hj
    change g i (C i x) = coordinateMetricPullback (g j) T (C i x)
    rw [hC]
    calc
      g i (L z) = coordinateMetricPullback (coordinateMetricPullback (H j) (S i j)) L.symm (L z) := by
        unfold g coordinateMetricPullback
        change _ * H i (L.symm (L z)) * _ = _ * coordinateMetricPullback (H j) (S i j) (L.symm (L z)) * _
        rw [L.symm_apply_apply, hH]
      _ = coordinateMetricPullback (g j) (L ∘ S i j ∘ L.symm) (L z) :=
        (coordinateMetricPullback_linear_conjugation (H j) L (S i j) z hDS).symm
      _ = coordinateMetricPullback (g j) T (L z) := by
        simp only [coordinateMetricPullback, coordinateJacobianMatrix, hT.fderiv_eq, hT.self_of_nhds]
  · intro i a x hx hxW hxA
    let z := (E i).symm x
    let K := chartAt (I → ℝ) a
    have hz : z ∈ (E i).source := (E i).map_target (hSub i hx)
    have hEx : E i z = x := (E i).right_inv (hSub i hx)
    have hDE : MDifferentiableAt 𝓘(ℝ, Coords m n) (Model I) (E i) z :=
      ((hEP i).contMDiffAt ((E i).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hDK : MDifferentiableAt (Model I) (Model I) K (E i z) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) (hEx.symm ▸ hxA)
    have hDT : DifferentiableAt ℝ (K ∘ E i) (L.symm (L z)) := by
      rw [L.symm_apply_apply]
      exact (hDK.comp z hDE).differentiableAt
    have hEq : H i z = coordinateMetricPullback (riemannianPreferredChartMatrix G a) (K ∘ E i) z :=
      hOld i a x hx hxW hxA
    change g i (C i x) = coordinateMetricPullback (riemannianPreferredChartMatrix G a) (K ∘ (C i).symm) (C i x)
    rw [hC, hCInv]
    change g i (L z) = coordinateMetricPullback (riemannianPreferredChartMatrix G a)
      ((K ∘ E i) ∘ L.symm) (L z)
    rw [coordinateMetricPullback_comp _ (K ∘ E i) L.symm (L z) hDT L.symm.differentiableAt]
    unfold g coordinateMetricPullback
    change _ * H i (L.symm (L z)) * _ = _ *
      coordinateMetricPullback (riemannianPreferredChartMatrix G a) (K ∘ E i) (L.symm (L z)) * _
    rw [L.symm_apply_apply, hEq]
  · intro i y hy ht hiy
    change coordinateMetricPullback (coordinateMetricPullback (H i) L.symm) L ((Q i).symm y) = _
    rw [coordinateMetricPullback_linear_cancel]
    exact hRound i y hy ht hiy

end

end Uniruledness.AbelianCover
