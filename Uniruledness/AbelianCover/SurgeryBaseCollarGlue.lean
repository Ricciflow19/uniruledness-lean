import Uniruledness.AbelianCover.CoordinateCollarReflection

/-! Splicing the extra base collar into the surgery collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

private abbrev V := J → ℝ
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J
private abbrev Collar := Indices J → ℝ
private abbrev MetricField := Collar (J := J) → Matrix (Indices J) (Indices J) ℝ

/-- Choose the outer metric above a cut and the inner metric below it. -/
def coordinateCollarGlueAtRadius (B A : MetricField (J := J)) (c : ℝ) : MetricField (J := J) :=
  coordinateMetricGlue {z | c < (collarCoordinateComponents z).1} B A

/-- Insert a reflected base deformation on the inner side of the original collar. -/
def coordinateSurgeryCollarWithBase (H₀ : MetricField (J := J))
    (B : ℝ → V (J := J) → Matrix J J ℝ) (T₀ : ℝ) : MetricField (J := J) :=
  coordinateCollarGlueAtRadius H₀ (collarCoordinateMetric (fun t => B (-t + (-T₀ - 2)))) ((-T₀ - 2) + 1)

/-- Translation in the radial coordinate shifts the family of slice
metrics and preserves the local PSC condition. -/
theorem coordinateCollarTranslation_positiveSmoothAt (B : ℝ → V (J := J) → Matrix J J ℝ) (d s : ℝ)
    (x : V (J := J)) (h : positiveSmoothCoordinateMetricAt (collarCoordinateMetric B) (collarCoordinatePoint (s + d) x))
    (hSymm : ∀ᶠ z in 𝓝 (collarCoordinatePoint (s + d) x), ∀ i j,
      collarCoordinateMetric B z i j = collarCoordinateMetric B z j i) :
    positiveSmoothCoordinateMetricAt (collarCoordinateMetric (fun t => B (t + d))) (collarCoordinatePoint s x) := by
  let z := collarCoordinatePoint s x
  let F := coordinateCollarRadialShift (J := J) d
  let L := ContinuousLinearEquiv.refl ℝ (Collar (J := J))
  have hD : HasFDerivAt F (L : Collar (J := J) →L[ℝ] Collar (J := J)) z :=
    ((hasFDerivAt_id z).add_const (collarCoordinatePoint d 0)).congr_of_eventuallyEq
      (.of_forall (coordinateCollarRadialShift_eq_add d))
  have hReg : ContDiffAt ℝ ∞ F z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (.of_forall (coordinateCollarRadialShift_eq_add d))
  have hPos := positiveSmoothCoordinateMetricAt_pullback (collarCoordinateMetric B) F z L hD hReg h hSymm
  have hEq : coordinateMetricPullback (collarCoordinateMetric B) F = collarCoordinateMetric (fun t => B (t + d)) := by
    funext y
    let p := collarCoordinateComponents y
    have hP : collarCoordinatePoint p.1 p.2 = y := by
      funext i
      cases i with
      | inl i => cases i; rfl
      | inr i => rfl
    symm
    rw [← hP]
    exact coordinateBentCollar_eq_radialShift B (fun t => t + d) p.1 d p.2 rfl
  rwa [hEq] at hPos

/-- Splice two coordinate metrics at a radial cut in their common germ.
The glued metric equals the chosen metric on either open side. -/
theorem coordinateCollarGlueAtRadius_positive (B A : MetricField (J := J)) (x : V (J := J)) (c upper : ℝ)
    (hMatch : B =ᶠ[𝓝 (collarCoordinatePoint c x)] A)
    (hB : ∀ s < upper, c < s → positiveSmoothCoordinateMetricAt B (collarCoordinatePoint s x))
    (hA : ∀ s ≤ c, positiveSmoothCoordinateMetricAt A (collarCoordinatePoint s x)) :
    let H := coordinateCollarGlueAtRadius B A c
    (∀ s < upper, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x)) ∧
      (∀ s > c, H =ᶠ[𝓝 (collarCoordinatePoint s x)] B) ∧
      ∀ s ≤ c, H =ᶠ[𝓝 (collarCoordinatePoint s x)] A := by
  classical
  let P := collarCoordinateComponents (I := J)
  let U := {z | c < (P z).1}
  let H := coordinateCollarGlueAtRadius B A c
  have hCont : Continuous (fun z => (P z).1) := continuous_fst.comp P.continuous
  have hAbove (s : ℝ) (hs : c < s) : H =ᶠ[𝓝 (collarCoordinatePoint s x)] B := by
    have hMem : (P (collarCoordinatePoint s x)).1 ∈ Ioi c := hs
    filter_upwards [hCont.continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)] with z hz
    exact ite_eq_left hz
  have hBelow (s : ℝ) (hs : s ≤ c) : H =ᶠ[𝓝 (collarCoordinatePoint s x)] A := by
    rcases eq_or_lt_of_le hs with rfl | hs'
    · filter_upwards [hMatch] with z hz
      by_cases hU : z ∈ U
      · exact (ite_eq_left hU).trans hz
      · exact ite_eq_right hU
    · have hMem : (P (collarCoordinatePoint s x)).1 ∈ Iio c := hs'
      filter_upwards [hCont.continuousAt.eventually (isOpen_Iio.eventually_mem hMem)] with z hz
      have hz' : (P z).1 < c := hz
      exact ite_eq_right (not_lt_of_ge hz'.le)
  refine ⟨?_, hAbove, hBelow⟩
  intro s hs
  by_cases h : c < s
  · exact (positiveSmoothCoordinateMetricAt_congr (hAbove s h)).mpr (hB s hs h)
  · exact (positiveSmoothCoordinateMetricAt_congr (hBelow s (le_of_not_gt h))).mpr (hA s (le_of_not_gt h))

/-- Splicing two metrics in their common germ gives a PSC collar. -/
theorem exists_coordinateCollar_glue_at_radius (B A : MetricField (J := J)) (x : V (J := J)) (c upper : ℝ)
    (hMatch : B =ᶠ[𝓝 (collarCoordinatePoint c x)] A)
    (hB : ∀ s < upper, c < s → positiveSmoothCoordinateMetricAt B (collarCoordinatePoint s x))
    (hA : ∀ s ≤ c, positiveSmoothCoordinateMetricAt A (collarCoordinatePoint s x)) :
    ∃ H : MetricField (J := J),
      (∀ s < upper, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x)) ∧
      (∀ s > c, H =ᶠ[𝓝 (collarCoordinatePoint s x)] B) ∧
      ∀ s ≤ c, H =ᶠ[𝓝 (collarCoordinatePoint s x)] A :=
  ⟨_, coordinateCollarGlueAtRadius_positive B A x c upper hMatch hB hA⟩

/-- Insert the PSC base deformation into the inner cylinder of the
geodesic collar, leaving its outer germ and providing the round-base
product at the new inner end. -/
theorem coordinateSurgeryCollarWithBase_positive
    (H₀ : MetricField (J := J)) (B : ℝ → V (J := J) → Matrix J J ℝ)
    (P₀ P₁ : V (J := J) → Matrix J J ℝ) (x : V (J := J)) (T₀ T₁ S : ℝ)
    (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hS : 0 < S)
    (h₀ : ∀ s < 2 * S, positiveSmoothCoordinateMetricAt H₀ (collarCoordinatePoint s x))
    (hOuterCylinder : ∀ s < -T₀, H₀ =ᶠ[𝓝 (collarCoordinatePoint s x)] collarCoordinateMetric (fun _ => P₀))
    (hBase : ∀ s, positiveSmoothCoordinateMetricAt (collarCoordinateMetric B) (collarCoordinatePoint s x))
    (hSymm : ∀ s y i j, B s y i j = B s y j i)
    (hBaseInner : ∀ t ≤ 0, B t = P₀) (hBaseOuter : ∀ t ≥ T₁, B t = P₁) :
    let H := coordinateSurgeryCollarWithBase H₀ B T₀
    (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s x)] H₀) ∧
      ∀ s < -(T₀ + 2 + T₁), H =ᶠ[𝓝 (collarCoordinatePoint s x)] collarCoordinateMetric (fun _ => P₁) := by
  let d := -T₀ - 2
  let c := d + 1
  let P := collarCoordinateComponents (I := J)
  let A (t : ℝ) := B (-t + d)
  let G := collarCoordinateMetric A
  have hSymmAt (t : ℝ) (z : Collar (J := J)) (i j : Indices J) :
      collarCoordinateMetric (fun s => B (s + t)) z i j = collarCoordinateMetric (fun s => B (s + t)) z j i := by
    rcases i with i | i <;> rcases j with j | j
    · cases i; cases j; rfl
    · rfl
    · rfl
    · exact hSymm _ _ _ _
  have hG (s : ℝ) : positiveSmoothCoordinateMetricAt G (collarCoordinatePoint s x) :=
    coordinateCollarReflection_positiveSmoothAt (fun t => B (t + d)) s x
      (coordinateCollarTranslation_positiveSmoothAt B d (-s) x (hBase (-s + d))
        (.of_forall fun z => by simpa only [add_zero] using hSymmAt 0 z))
      (.of_forall fun z => hSymmAt d z)
  have hCont : Continuous (fun z => (P z).1) := continuous_fst.comp P.continuous
  have hCut : c < -T₀ := by dsimp [c, d]; linarith
  have hNear : G =ᶠ[𝓝 (collarCoordinatePoint c x)] collarCoordinateMetric (fun _ => P₀) := by
    have hMem : (P (collarCoordinatePoint c x)).1 ∈ Ioi d := by
      change d < c
      dsimp [c]
      linarith
    filter_upwards [hCont.continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)] with y hy
    have hy' : d < (P y).1 := hy
    simp only [G, A, collarCoordinateMetric, hBaseInner _ (by linarith : -(P y).1 + d ≤ 0), P]
  obtain ⟨hH, hUp, hDown⟩ := coordinateCollarGlueAtRadius_positive H₀ G x c (2 * S)
    ((hOuterCylinder c hCut).trans hNear.symm) (fun s hs _ => h₀ s hs) (fun s _ => hG s)
  refine ⟨hH, fun s hs => hUp s (by linarith [hs.1]), ?_⟩
  intro s hs
  apply (hDown s (by dsimp [c, d]; linarith)).trans
  have hMem : (P (collarCoordinatePoint s x)).1 ∈ Iio (d - T₁) := by
    rw [collarCoordinateComponents_point]
    change s < d - T₁
    dsimp [d]
    linarith
  filter_upwards [hCont.continuousAt.eventually (isOpen_Iio.eventually_mem hMem)] with y hy
  have hy' : (P y).1 < d - T₁ := hy
  simp only [G, A, collarCoordinateMetric, hBaseOuter _ (by linarith : T₁ ≤ -(P y).1 + d), P]

/-- The base deformation admits a PSC splice with the prescribed end germs. -/
theorem exists_coordinateSurgeryCollar_glue_baseChange
    (H₀ : MetricField (J := J)) (B : ℝ → V (J := J) → Matrix J J ℝ)
    (P₀ P₁ : V (J := J) → Matrix J J ℝ) (x : V (J := J)) (T₀ T₁ S : ℝ)
    (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hS : 0 < S)
    (h₀ : ∀ s < 2 * S, positiveSmoothCoordinateMetricAt H₀ (collarCoordinatePoint s x))
    (hOuterCylinder : ∀ s < -T₀, H₀ =ᶠ[𝓝 (collarCoordinatePoint s x)] collarCoordinateMetric (fun _ => P₀))
    (hBase : ∀ s, positiveSmoothCoordinateMetricAt (collarCoordinateMetric B) (collarCoordinatePoint s x))
    (hSymm : ∀ s y i j, B s y i j = B s y j i)
    (hBaseInner : ∀ t ≤ 0, B t = P₀) (hBaseOuter : ∀ t ≥ T₁, B t = P₁) :
    ∃ H : MetricField (J := J),
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s x)] H₀) ∧
      ∀ s < -(T₀ + 2 + T₁), H =ᶠ[𝓝 (collarCoordinatePoint s x)] collarCoordinateMetric (fun _ => P₁) :=
  ⟨_, coordinateSurgeryCollarWithBase_positive H₀ B P₀ P₁ x T₀ T₁ S hT₀ hT₁ hS
    h₀ hOuterCylinder hBase hSymm hBaseInner hBaseOuter⟩

end

end Uniruledness.AbelianCover
