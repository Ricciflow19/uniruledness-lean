import Uniruledness.AbelianCover.CoordinateProductPullback
import Uniruledness.AbelianCover.CoordinatePullbackComposition
import Uniruledness.AbelianCover.TorpedoStereographicCollar

/-! The exact product collar of a torpedo cap over a base chart. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Radial := PUnit.{1}
private abbrev Collar (I : Type*) := V (Radial ⊕ I)
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

private def associateCollarCoordinates :
    Collar (I ⊕ J) →L[ℝ] V ((Radial ⊕ I) ⊕ J) :=
  coordinateReindex (Equiv.sumAssoc Radial I J).symm

/-- The cap's logarithmic polar coordinates, leaving the base coordinate
fixed and grouping the radial and angular coordinates together. -/
def torpedoProductCollarMap (A : E →L[ℝ] V K) (v : E) (e : V I →L[ℝ] PoleOrthogonal v)
    (ρ d : ℝ) : Collar (I ⊕ J) → V (K ⊕ J) :=
  coordinateProductMap (torpedoStereographicCollarMap A v e ρ d) id ∘ associateCollarCoordinates

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem torpedoProductCollarMap_contDiffAt (A : E →L[ℝ] V K) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d : ℝ) (z : Collar (I ⊕ J)) :
    ContDiffAt ℝ ∞ (torpedoProductCollarMap A v e ρ d (J := J)) z :=
  (coordinateProductMap_contDiffAt _ _ _ (torpedoStereographicCollarMap_contDiff A hv e ρ d).contDiffAt
    contDiffAt_id).comp z (associateCollarCoordinates (I := I) (J := J)).contDiff.contDiffAt

set_option maxHeartbeats 1200000 in
/-- The cap product pulls back to the very same product cylinder used
at the inner end of the straightened surgery collar. -/
theorem exists_torpedoProductCollar_pullback (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ)
    {v : E} (hv : ‖v‖ = 1) (e : V I →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : V J → Matrix J J ℝ) (ρ d : ℝ), 0 < ρ →
      ∀ z : Collar (I ⊕ J), 0 < (collarCoordinateComponents z).1 / ρ + d →
        coordinateMetricPullback (productCoordinateMetric (fun x => (ρ ^ 2 / C) • torpedoConformalMetric x) b)
          (torpedoProductCollarMap A v e ρ d) z =
        collarCoordinateMetric
          (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) b) z := by
  obtain ⟨C, hC, hCap⟩ := exists_torpedoStereographicCollar_pullback A hA hv e he
  refine ⟨C, hC, ?_⟩
  intro b ρ d hρ z hz
  let R := associateCollarCoordinates (I := I) (J := J)
  let F := torpedoStereographicCollarMap A v e ρ d
  let F' := coordinateProductMap (J := J) F id
  let g := fun x : V K => (ρ ^ 2 / C) • torpedoConformalMetric x
  let g' := productCoordinateMetric g b
  let a := fun x : V I => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x
  let p := collarCoordinateComponents z
  have hFirst : firstCoordinateProjection (R z) = collarCoordinatePoint p.1 (firstCoordinateProjection p.2) := by
    funext k
    cases k with
    | inl k => cases k; rfl
    | inr k => rfl
  have hSecond : secondCoordinateProjection (R z) = secondCoordinateProjection p.2 := rfl
  have hTime : 0 < (collarCoordinateComponents (firstCoordinateProjection (R z))).1 / ρ + d := by
    rw [hFirst, collarCoordinateComponents_point]
    exact hz
  have hF := (torpedoStereographicCollarMap_contDiff A hv e ρ d).contDiffAt (x := firstCoordinateProjection (R z))
  have hF' := coordinateProductMap_contDiffAt F (id : V J → V J) (R z) hF contDiffAt_id
  have hBlock := coordinateMetricPullback_product g b F id (R z) (hF.differentiableAt (by simp)) differentiableAt_id
  rw [coordinateMetricPullback_id] at hBlock
  change coordinateMetricPullback g' (F' ∘ R) z = _
  rw [coordinateMetricPullback_comp g' F' R z (hF'.differentiableAt (by simp)) R.differentiableAt]
  ext i j
  let σ := (Equiv.sumAssoc Radial I J).symm
  have hEntry : coordinateMetricPullback (coordinateMetricPullback g' F') R z i j =
      productCoordinateMetric (coordinateMetricPullback g F) b (R z) (σ i) (σ j) :=
    (coordinateMetricPullback_reindex (coordinateMetricPullback g' F') σ z i j).trans
      (congrFun (congrFun hBlock (σ i)) (σ j))
  rw [hEntry]
  have hCapEq := hCap ρ d hρ (firstCoordinateProjection (R z)) hTime
  change coordinateMetricPullback g F (firstCoordinateProjection (R z)) =
    collarCoordinateMetric (fun _ => a) (firstCoordinateProjection (R z)) at hCapEq
  rw [hFirst] at hCapEq
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals simp only [σ, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, productCoordinateMetric, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hFirst, hSecond,
    collarCoordinateMetric]
  all_goals try rw [hCapEq]
  all_goals rfl

/-- The cap coordinate transition is regular wherever its product
cylinder has positive radius and the base metric is positive definite. -/
theorem torpedoProductCollar_hasFDerivAt_equiv
    (A : E →L[ℝ] V K) {v : E} (hv : ‖v‖ = 1) (e : V I →L[ℝ] PoleOrthogonal v)
    (b : V J → Matrix J J ℝ) (ρ d C : ℝ) (hρ : 0 < ρ)
    (hCard : Fintype.card (Radial ⊕ (I ⊕ J)) = Fintype.card (K ⊕ J))
    (z : Collar (I ⊕ J)) (hb : (b (secondCoordinateProjection (collarCoordinateComponents z).2)).PosDef)
    (hEq : coordinateMetricPullback (productCoordinateMetric (fun x => (ρ ^ 2 / C) • torpedoConformalMetric x) b)
      (torpedoProductCollarMap A v e ρ d) z =
      collarCoordinateMetric
        (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) b) z) :
    ∃ L : Collar (I ⊕ J) ≃L[ℝ] V (K ⊕ J),
      HasFDerivAt (torpedoProductCollarMap A v e ρ d) (L : Collar (I ⊕ J) →L[ℝ] V (K ⊕ J)) z := by
  apply exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det _ _ z hCard
    ((torpedoProductCollarMap_contDiffAt A hv e ρ d z).differentiableAt (by simp))
  rw [hEq]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply fromBlocks_zero_posDef Matrix.PosDef.one
  apply fromBlocks_zero_posDef _ hb
  exact (Matrix.PosDef.one.smul (roundStereographicScale_pos _)).smul (sq_pos_of_pos hρ)

end

end Uniruledness.AbelianCover
