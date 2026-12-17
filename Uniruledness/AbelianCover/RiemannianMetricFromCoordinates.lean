import Uniruledness.AbelianCover.CoordinateMetricBilinearForm
import Uniruledness.AbelianCover.RiemannianMetricGluing
import Uniruledness.AbelianCover.CoordinateGaussVariation
import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Coordinate metrics as local sections of the native tangent bundle. -/

namespace Uniruledness.AbelianCover

open Bornology Bundle ContinuousLinearMap Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3200000

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (𝓘(ℝ, I → ℝ)) 1 M]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev T (p : M) := TangentSpace (Model I) p
private abbrev Form := V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ

/-- Interpret the metric matrix in a manifold chart as a bilinear form
on its actual tangent space, using the chart's tangent trivialization. -/
def coordinateMetricTangentSection (p : M) (g : V (I := I) → Matrix I I ℝ) (q : M) :
    T (I := I) q →L[ℝ] T (I := I) q →L[ℝ] ℝ :=
  letI : IsNormableSpace ℝ (T (I := I) q) := (tangentSpaceCastModel (I := Model I) q).isNormableSpace
  let t := trivializationAt (V (I := I)) (T (I := I) (M := M)) p
  let L := t.continuousLinearMapAt ℝ q
  (coordinateMetricBilinearForm (g (chartAt (V (I := I)) p q))).bilinearComp L L

omit [DecidableEq I] in
theorem coordinateMetricTangentSection_chartForm
    (p q : M) (g : V (I := I) → Matrix I I ℝ) (hq : q ∈ (chartAt (V (I := I)) p).source) :
    (trivializationAt (Form (I := I)) (fun x : M => T (I := I) x →L[ℝ] T (I := I) x →L[ℝ] ℝ) p
      ⟨q, coordinateMetricTangentSection p g q⟩).2 =
      coordinateMetricBilinearForm (g (chartAt (V (I := I)) p q)) := by
  let t := trivializationAt (V (I := I)) (T (I := I) (M := M)) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by
    change q ∈ (univ : Set M)
    trivial
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht hTriv]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv]
  change coordinateMetricTangentSection p g q (t.symm q v) (t.symm q w) = _
  rw [← t.symmL_apply (R := ℝ) ht, ← t.symmL_apply (R := ℝ) ht]
  change coordinateMetricBilinearForm (g (chartAt (V (I := I)) p q))
    (t.continuousLinearMapAt ℝ q (t.symmL ℝ q v)) (t.continuousLinearMapAt ℝ q (t.symmL ℝ q w)) = _
  rw [t.continuousLinearMapAt_symmL ht, t.continuousLinearMapAt_symmL ht]

omit [DecidableEq I] in
/-- The tangent tensor obtained from smooth matrix entries is smooth
on the domain of the chart. -/
theorem coordinateMetricTangentSection_contMDiffAt
    (p q : M) (g : V (I := I) → Matrix I I ℝ) (hq : q ∈ (chartAt (V (I := I)) p).source)
    {n : ℕ∞ω} [IsManifold (Model I) (n + 1) M]
    (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) (chartAt (V (I := I)) p q)) :
    ContMDiffAt (Model I) ((Model I).prod 𝓘(ℝ, Form (I := I))) n
      (fun x => TotalSpace.mk' (Form (I := I)) x (coordinateMetricTangentSection p g x)) q := by
  let : IsManifold (Model I) n M := IsManifold.of_le (show n ≤ n + 1 from le_self_add)
  letI : ContMDiffVectorBundle n (V (I := I)) (T (I := I) (M := M)) (Model I) := TangentBundle.contMDiffVectorBundle
  let t := trivializationAt (Form (I := I)) (fun x : M => T (I := I) x →L[ℝ] T (I := I) x →L[ℝ] ℝ) p
  have ht : q ∈ t.baseSet := by
    simp only [t, hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap, Set.mem_inter_iff]
    exact ⟨hq, hq, Set.mem_univ _⟩
  apply (Bundle.Trivialization.contMDiffAt_section_iff (s := coordinateMetricTangentSection p g) t ht).mpr
  have hChart : ContMDiffAt (Model I) (Model I) n (chartAt (V (I := I)) p) q :=
    (contMDiffOn_chart (I := Model I) (n := n) (x := p) q hq).contMDiffAt
      ((chartAt (V (I := I)) p).open_source.mem_nhds hq)
  have hG := (coordinateMetricBilinearForm_contDiffAt g _ hg).contMDiffAt.comp q hChart
  apply hG.congr_of_eventuallyEq
  filter_upwards [(chartAt (V (I := I)) p).open_source.eventually_mem hq] with x hx
  exact coordinateMetricTangentSection_chartForm p x g hx

omit [DecidableEq I] in
/-- Positive definiteness gives a symmetric positive tangent form
with bounded unit sublevel in the original tangent topology. -/
theorem coordinateMetricTangentSection_positive
    (p q : M) (g : V (I := I) → Matrix I I ℝ) (hq : q ∈ (chartAt (V (I := I)) p).source)
    (hg : (g (chartAt (V (I := I)) p q)).PosDef) :
    (∀ u w, coordinateMetricTangentSection p g q u w = coordinateMetricTangentSection p g q w u) ∧
    (∀ u, u ≠ 0 → 0 < coordinateMetricTangentSection p g q u u) ∧
    IsVonNBounded ℝ {v | coordinateMetricTangentSection p g q v v < 1} := by
  let t := trivializationAt (V (I := I)) (T (I := I) (M := M)) p
  let L := t.continuousLinearMapAt ℝ q
  have ht : q ∈ t.baseSet := hq
  let Q := coordinateMetricBilinearForm (g (chartAt (V (I := I)) p q))
  have hPos (x : V (I := I)) (hx : x ≠ 0) : 0 < Q x x := by
    simp only [Q, coordinateMetricBilinearForm_apply]
    simpa only [star_trivial] using hg.dotProduct_mulVec_pos hx
  refine ⟨?_, ?_, ?_⟩
  · intro u w
    change Q (L u) (L w) = Q (L w) (L u)
    simp only [Q, coordinateMetricBilinearForm_apply]
    apply coordinateMetricPair_symm
    intro i j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hg.isHermitian.eq j) i
  · intro u hu
    change 0 < Q (L u) (L u)
    apply hPos
    intro hLu
    apply hu
    calc
      u = t.symmL ℝ q (L u) := (t.symmL_continuousLinearMapAt ht u).symm
      _ = 0 := by rw [hLu, map_zero]
  · apply ((isVonNBounded_of_positiveBilinearForm Q hPos).image (t.symmL ℝ q)).subset
    intro v hv
    exact ⟨L v, hv, t.symmL_continuousLinearMapAt ht v⟩

end

end Uniruledness.AbelianCover
