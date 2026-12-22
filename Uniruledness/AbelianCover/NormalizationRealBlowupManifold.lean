import Uniruledness.AbelianCover.NormalizationRealBlowupFromFreeChart
import Uniruledness.AbelianCover.HalfSpaceCoordinateJacobianComposition
import Uniruledness.AbelianCover.NormalizationRealBlowupCompact

/-!
# The actual compact oriented smooth seven-dimensional resolution
-/

namespace Uniruledness.AbelianCover

open Set Function Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev X := NormalizationRealCylinderBlowup
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7

theorem normalizationRealBlowupToFree_transition_contDiffOn (p : F) (i : Fin 4) (A : NormalizationCylinderFreeSheet) :
    ContDiffOn ℝ ∞ (halfSpaceCoordinateChange (normalizationRealBlowupStandardChart p i) A.blowupChart)
      (halfSpaceCoordinateOverlap (normalizationRealBlowupStandardChart p i) A.blowupChart) :=
  fun w hw => (normalizationRealBlowupToFree_transition_point p i A w hw).1

/-- The inverse free-to-radial transition has positive determinant by
the verified model chain rule on the closed half-space. -/
theorem normalizationRealBlowupFromFree_transition_det_pos (A : NormalizationCylinderFreeSheet) (p : F) (i : Fin 4)
    (w : E) (hw : w ∈ halfSpaceCoordinateOverlap A.blowupChart (normalizationRealBlowupStandardChart p i)) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange A.blowupChart (normalizationRealBlowupStandardChart p i))
      (range I) w).toLinearMap.det :=
  halfSpaceCoordinateChange_det_pos_of_inverse_pos _ _
    (normalizationRealBlowupFromFree_transition_contDiffOn A p i)
    (normalizationRealBlowupToFree_transition_contDiffOn p i A) w hw
    (normalizationRealBlowupToFree_transition_point p i A _ (halfSpaceCoordinateOverlap_reverse _ _ w hw)).2

/-- At positive radius two radial charts have positive transition
determinant because both agree with the oriented ordinary free charts. -/
theorem normalizationRealBlowupStandardChart_transition_interior_det_pos (p q : F) (i j : Fin 4)
    (w : E) (hw : w ∈ halfSpaceCoordinateOverlap (normalizationRealBlowupStandardChart p i)
      (normalizationRealBlowupStandardChart q j)) (hr : 0 < w 0) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange (normalizationRealBlowupStandardChart p i)
      (normalizationRealBlowupStandardChart q j)) (range I) w).toLinearMap.det := by
  let c := normalizationRealBlowupStandardChart p i
  let d := normalizationRealBlowupStandardChart q j
  obtain ⟨u, hu, hC⟩ := normalizationRealBlowupStandardChart_inverse p i w hw.2 hw.1.1
  have hRad : 0 < u.val.1 := by
    rw [hu, normalizationBlowupHalfSpaceLinearEquiv_symm_first]
    exact hr
  obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i u hRad.ne'
  obtain ⟨A, hA⟩ := normalizationRealBlowupFreeChart_cover y
  have hOverlap : w ∈ halfSpaceCoordinateOverlap c A.blowupChart := by
    refine ⟨⟨hw.1.1, ?_⟩, hw.2⟩
    change c.symm (I.symm w) ∈ A.blowupChart.source
    rw [hC, hy]
    exact hA
  have hAfter := halfSpaceCoordinateOverlap_after c A.blowupChart d w hOverlap hw
  have hF := (normalizationRealBlowupToFree_transition_point p i A w hOverlap).2
  have hG := normalizationRealBlowupFromFree_transition_det_pos A q j _ hAfter
  have hD := halfSpaceCoordinateChange_fderivWithin_comp c A.blowupChart d
    (normalizationRealBlowupToFree_transition_contDiffOn p i A)
    (normalizationRealBlowupFromFree_transition_contDiffOn A q j) w hOverlap hw
  change 0 < (fderivWithin ℝ (halfSpaceCoordinateChange c d) (range I) w).toLinearMap.det
  rw [hD]
  change 0 < ((fderivWithin ℝ (halfSpaceCoordinateChange A.blowupChart d) (range I)
    (halfSpaceCoordinateChange c A.blowupChart w)).toLinearMap.comp
      (fderivWithin ℝ (halfSpaceCoordinateChange c A.blowupChart) (range I) w).toLinearMap).det
  rw [LinearMap.det_comp]
  exact mul_pos hG hF

/-- The positive radial-chart determinants extend to their entire
exceptional boundary, since the smooth inverse transition has
nonzero determinant there. -/
theorem normalizationRealBlowupStandardChart_transition_det_pos (p q : F) (i j : Fin 4)
    (w : E) (hw : w ∈ halfSpaceCoordinateOverlap (normalizationRealBlowupStandardChart p i)
      (normalizationRealBlowupStandardChart q j)) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange (normalizationRealBlowupStandardChart p i)
      (normalizationRealBlowupStandardChart q j)) (range I) w).toLinearMap.det :=
  halfSpaceCoordinateChange_det_pos_of_interior _ _
    (normalizationRealBlowupStandardChart_transition_contDiffOn p q i j)
    (normalizationRealBlowupStandardChart_transition_contDiffOn q p j i)
    (normalizationRealBlowupStandardChart_transition_interior_det_pos p q i j) w hw

private abbrev Index := NormalizationCylinderFreeSheet ⊕ (F × Fin 4)

/-- The actual smooth atlas consists of the ordinary free sheets and
the radial projective blow-up charts. -/
def normalizationRealBlowupManifoldChart (a : Index) : OpenPartialHomeomorph X H :=
  match a with
  | Sum.inl A => A.blowupChart
  | Sum.inr (p, i) => normalizationRealBlowupStandardChart p i

theorem normalizationRealBlowupManifoldChart_cover (x : X) :
    ∃ a : Index, x ∈ (normalizationRealBlowupManifoldChart a).source := by
  cases x with
  | inl y =>
    obtain ⟨A, hA⟩ := normalizationRealBlowupFreeChart_cover y
    exact ⟨Sum.inl A, hA⟩
  | inr z =>
    obtain ⟨p, i, h⟩ := normalizationRealBlowupExceptional_cover z
    exact ⟨Sum.inr (p, i), (normalizationRealBlowupStandardChart_source p i).symm ▸ h⟩

/-- Actual charted-space structure in the standard seven-dimensional
Euclidean half-space. -/
@[instance_reducible]
def normalizationRealBlowupChartedSpace : ChartedSpace H X where
  atlas := range normalizationRealBlowupManifoldChart
  chartAt x := normalizationRealBlowupManifoldChart (normalizationRealBlowupManifoldChart_cover x).choose
  mem_chart_source x := (normalizationRealBlowupManifoldChart_cover x).choose_spec
  chart_mem_atlas x := mem_range_self _

theorem normalizationRealBlowupManifoldChart_transition_contDiffOn (a b : Index) :
    ContDiffOn ℝ ∞ (halfSpaceCoordinateChange (normalizationRealBlowupManifoldChart a) (normalizationRealBlowupManifoldChart b))
      (halfSpaceCoordinateOverlap (normalizationRealBlowupManifoldChart a) (normalizationRealBlowupManifoldChart b)) := by
  cases a with
  | inl A =>
    cases b with
    | inl B => exact normalizationRealBlowupFreeChart_transition_contDiffOn A B
    | inr B => exact normalizationRealBlowupFromFree_transition_contDiffOn A B.1 B.2
  | inr A =>
    cases b with
    | inl B => exact normalizationRealBlowupToFree_transition_contDiffOn A.1 A.2 B
    | inr B => exact normalizationRealBlowupStandardChart_transition_contDiffOn A.1 B.1 A.2 B.2

/-- The globally resolved normalization cylinder is an actual
smooth seven-dimensional manifold with boundary. -/
theorem normalizationRealBlowup_isManifold :
    letI := normalizationRealBlowupChartedSpace
    IsManifold I ∞ X := by
  letI := normalizationRealBlowupChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨b, rfl⟩ := hd
  exact normalizationRealBlowupManifoldChart_transition_contDiffOn a b

theorem normalizationRealBlowupManifoldChart_transition_det_pos (a b : Index) (w : E)
    (hw : w ∈ halfSpaceCoordinateOverlap (normalizationRealBlowupManifoldChart a) (normalizationRealBlowupManifoldChart b)) :
    0 < (fderivWithin ℝ (halfSpaceCoordinateChange (normalizationRealBlowupManifoldChart a)
      (normalizationRealBlowupManifoldChart b)) (range I) w).toLinearMap.det := by
  cases a with
  | inl A =>
    cases b with
    | inl B => exact (normalizationRealBlowupFreeChart_transition_point A B w hw).2
    | inr B => exact normalizationRealBlowupFromFree_transition_det_pos A B.1 B.2 w hw
  | inr A =>
    cases b with
    | inl B => exact (normalizationRealBlowupToFree_transition_point A.1 A.2 B w hw).2
    | inr B => exact normalizationRealBlowupStandardChart_transition_det_pos A.1 B.1 A.2 B.2 w hw

/-- The compact resolved cylinder has a globally consistent
positive-Jacobian orientation. -/
theorem normalizationRealBlowup_positiveJacobianAtlas :
    letI := normalizationRealBlowupChartedSpace
    PositiveJacobianAtlas I X := by
  letI := normalizationRealBlowupChartedSpace
  rintro c ⟨a, rfl⟩ d ⟨b, rfl⟩ w hw
  exact normalizationRealBlowupManifoldChart_transition_det_pos a b w hw

theorem normalizationRealBlowup_secondCountable :
    SecondCountableTopology X := by
  letI := normalizationRealBlowup_compactSpace
  letI := normalizationRealBlowupChartedSpace
  letI : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H X

end

end Uniruledness.AbelianCover
