import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.NormalizationKahlerScalarSign
import Uniruledness.AbelianCover.NormalizationKahlerVolumeOrientation

/-!
# A point of strictly negative scalar curvature in every Kähler metric
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace LinearAlgebra.Projectivization
  Manifold Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

local instance negativePointHausdorffProjective (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance negativePointCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance negativePointRealAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold

local instance negativePointRealSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the dimension-29 hypothesis, any smooth Kähler metric on the
normalization has a point at which its real Ricci trace is strictly negative. -/
theorem normalizationKahlerScalar_exists_negative_point_of_finrank
    (hDim : Module.finrank ℝ (realOneOneChartClasses c A) = 29)
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x ∈ (c i).target, ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im) :
    ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection (H q)) x
      letI : NormedAddCommGroup V := (H q x).toNormedAddCommGroup (hHPos q x hq)
      letI : SeminormedAddCommGroup V := (H q x).toSeminormedAddCommGroup (hHPos q x hq).posSemidef
      letI : InnerProductSpace ℂ V := (H q x).toInnerProductSpace (hHPos q x hq).posSemidef
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
      ∀ b : OrthonormalBasis (Fin 3) ℂ V,
        (∑ a : Fin 3 × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0 := by
  classical
  have hCover : (univ : Set Z) ⊆ ⋃ i : Z, (c i).source :=
    fun q _ => mem_iUnion_of_mem q (mem_chart_source V q)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : Z => (c i).source)
    (fun i => (c i).open_source) hCover
  have hCover' : (univ : Set Z) ⊆ ⋃ i : t, (c i).source := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiy
  obtain ⟨w, hwNonneg, hwOne, hwSupp, hwSmooth⟩ :=
    exists_finite_smooth_chart_partition (fun i : t => c i.val)
      (fun i => IsManifold.chart_mem_maximalAtlas i.val) hCover'
  obtain ⟨s, hs, hInt⟩ :=
    normalizationKahlerScalarIntegral_neg_of_finrank hDim 0 H η t w hwOne hwSupp hwSmooth hH hHPos hAssoc
  have hPoint : ∃ q, s q < 0 := by
    by_contra! hAll
    refine (not_lt_of_ge (Finset.sum_nonneg fun i _ => ?_)) hInt
    apply setIntegral_nonneg (c i.val).open_target.measurableSet
    intro y hy
    have hVolume := normalizationKahlerVolumeCoordinate_pos 0 (H i.val y) (η.val i.val y)
      (hHPos i.val y hy) (hAssoc i.val y hy)
    exact mul_nonneg (hwNonneg i _) (div_nonneg (mul_nonneg (div_nonneg (hAll _) (by norm_num)) hVolume.le)
      (by positivity))
  obtain ⟨q, hq⟩ := hPoint
  let x := c q q
  have hSource : q ∈ (c q).source := mem_chart_source V q
  have hx : x ∈ (c q).target := (c q).map_source hSource
  have hNear := (c q).open_target.eventually_mem hx
  have hTrace := kahlerMetricCoordinateScalar_eq_realRicciTrace 2 (by decide) (H q) (η.val q) x
    (s ((c q).symm x))
    (hNear.mono (fun _ hy => (hH q).contDiffAt ((c q).open_target.mem_nhds hy)))
    (hNear.mono (fun _ hy => hHPos q _ hy))
    (hNear.mono fun y hy =>
      ⟨((smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) q).contDiffAt
        ((c q).open_target.mem_nhds hy)).differentiableAt (by simp), closedChartTwoForms_closed η q y hy⟩)
    (hNear.mono (fun _ hy => hAssoc q _ hy)) (hs q x hx)
  refine ⟨q, hx, ?_⟩
  dsimp only
  intro b
  rw [← hTrace b, show (c q).symm x = q from (c q).left_inv hSource]
  exact hq

end

end Uniruledness.AbelianCover
