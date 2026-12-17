import Uniruledness.AbelianCover.FermatFlatScalarCurvature

/-!
# Translation coordinates on finite powers of the Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

/-- The product of one Fermat translation chart in each factor. -/
def fermatPowerChart {m : ℕ} (C : Fin m → FermatProjectiveTranslationChart) :
    OpenPartialHomeomorph (Fin m → E) (Fin m → ℂ) :=
  OpenPartialHomeomorph.pi fun i => (C i).chart

/-- The product translation charts cover the actual finite product. -/
theorem fermatPower_has_chart {m : ℕ} (p : Fin m → E) :
    ∃ C : Fin m → FermatProjectiveTranslationChart, p ∈ (fermatPowerChart C).source := by
  let C (i : Fin m) := (fermatProjectiveComplexCurve_has_translationChart (p i)).choose
  refine ⟨C, ?_⟩
  intro i _
  exact (fermatProjectiveComplexCurve_has_translationChart (p i)).choose_spec

/-- The transitions of product charts are translations near each point
in their common source. -/
theorem fermatPower_overlap_translation {m : ℕ} (C D : Fin m → FermatProjectiveTranslationChart)
    (p : Fin m → E) (hC : p ∈ (fermatPowerChart C).source) (hD : p ∈ (fermatPowerChart D).source) :
    ∃ b : Fin m → ℂ, ∀ᶠ w in 𝓝 p, fermatPowerChart D w = fermatPowerChart C w + b := by
  have h_i (i : Fin m) := (C i).overlap_translation (D i) (p i) (hC i (mem_univ i)) (hD i (mem_univ i))
  let b (i : Fin m) : ℂ := (h_i i).choose
  have hNear (i : Fin m) : ∀ᶠ w : Fin m → E in 𝓝 p,
      (D i).chart (w i) = (C i).chart (w i) + b i :=
    (continuous_apply i).continuousAt.eventually (h_i i).choose_spec
  refine ⟨b, (Filter.eventually_all.mpr hNear).mono (fun w hw => ?_)⟩
  funext i
  exact hw i

/-- In product model coordinates the real Jacobian of a translation
transition is the identity. -/
theorem fermatPower_overlap_hasFDerivAt {m : ℕ} (C D : Fin m → FermatProjectiveTranslationChart)
    (p : Fin m → E) (hC : p ∈ (fermatPowerChart C).source) (hD : p ∈ (fermatPowerChart D).source) :
    HasFDerivAt (fun z => fermatPowerChart D ((fermatPowerChart C).symm z))
      (ContinuousLinearMap.id ℝ (Fin m → ℂ)) (fermatPowerChart C p) := by
  let A := fermatPowerChart C
  let B := fermatPowerChart D
  obtain ⟨b, hb⟩ := fermatPower_overlap_translation C D p hC hD
  have ht : A p ∈ A.target := A.map_source hC
  have hT : Tendsto A.symm (𝓝 (A p)) (𝓝 p) := by
    simpa only [ContinuousAt, A.left_inv hC] using A.symm.continuousAt ht
  apply ((hasFDerivAt_id (A p)).add_const b).congr_of_eventuallyEq
  filter_upwards [hT.eventually hb, A.open_target.eventually_mem ht] with z hz hzT
  change B (A.symm z) = A (A.symm z) + b at hz
  simpa only [A.right_inv hzT, id_eq] using hz

/-- Put the real coordinates of all the complex model planes in the
coordinate order indexed by `Fin m × Fin 2`. -/
def fermatPowerRealCoordinateEquiv (m : ℕ) : (Fin m × Fin 2 → ℝ) ≃L[ℝ] (Fin m → ℂ) where
  toFun z i := fermatRealCoordinateEquiv (fun j => z (i, j))
  invFun w a := fermatRealCoordinateEquiv.symm (w a.1) a.2
  left_inv z := by
    funext a
    exact congrFun (fermatRealCoordinateEquiv.symm_apply_apply (fun j => z (a.1, j))) a.2
  right_inv w := by
    funext i
    exact fermatRealCoordinateEquiv.apply_symm_apply (w i)
  map_add' z w := by
    funext i
    exact fermatRealCoordinateEquiv.map_add (fun j => z (i, j)) (fun j => w (i, j))
  map_smul' r z := by
    funext i
    exact fermatRealCoordinateEquiv.map_smul r (fun j => z (i, j))
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact fermatRealCoordinateEquiv.continuous.comp (continuous_pi fun j => continuous_apply (i, j))
  continuous_invFun := by
    apply continuous_pi
    intro a
    exact (continuous_apply a.2).comp (fermatRealCoordinateEquiv.symm.continuous.comp (continuous_apply a.1))

end

end Uniruledness.AbelianCover
