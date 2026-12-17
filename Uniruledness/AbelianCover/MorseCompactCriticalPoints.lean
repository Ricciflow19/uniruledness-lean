import Uniruledness.AbelianCover.MorseManifoldChartIndependence
import Uniruledness.AbelianCover.CompactMorseBandPSC
import Uniruledness.AbelianCover.SmoothMorseNormalForm

/-! Compact Morse perturbations give a finite set of critical
points, with no assumption on the indices of their Hessians. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev J (n : ℕ) := 𝓘(ℝ, V n)
private abbrev R := 𝓘(ℝ, ℝ)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M] [IsManifold (J n) ∞ M]

/-- The translated preferred chart used in the Morse normal form
has the same Hessian as the chart at the image of the point. -/
theorem centeredMorseCoordinateFunction_hessian (f : M → ℝ) (x : M) :
    morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) f x) 0 =
      morseHessianMatrix (f ∘ (chartAt (V n) x).symm) (chartAt (V n) x x) := by
  let a := chartAt (V n) x x
  let g := f ∘ (chartAt (V n) x).symm
  change morseHessianMatrix (fun y => g (y + a)) 0 = morseHessianMatrix g a
  have he : fderiv ℝ (fun y => g (y + a)) = fun y => fderiv ℝ g (y + a) := by
    funext y
    exact fderiv_comp_add_right a
  unfold morseHessianMatrix
  rw [he, fderiv_comp_add_right, zero_add]

/-- The preferred chart detects the vanishing of the manifold
derivative by the chain rule. -/
theorem fderiv_preferredChart_eq_zero_of_mfderiv_eq_zero
    {f : M → ℝ} (hf : ContMDiff (J n) R ∞ f) (x : M) (hx : mfderiv (J n) R f x = 0) :
    fderiv ℝ (f ∘ (chartAt (V n) x).symm) (chartAt (V n) x x) = 0 := by
  let c := chartAt (V n) x
  have hSource : x ∈ c.source := mem_chart_source _ _
  have hInv := (contMDiffOn_chart_symm (I := J n) (n := ∞) (x := x)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hSource))
  have hFM : fderiv ℝ (f ∘ c.symm) (c x) = mfderiv (J n) R (f ∘ c.symm) (c x) :=
    (mfderiv_eq_fderiv (f := f ∘ c.symm) (x := c x)).symm
  have h := mfderiv_comp (c x) (hf.contMDiffAt.mdifferentiableAt (by simp))
    (hInv.mdifferentiableAt (by simp))
  change mfderiv (J n) R (f ∘ c.symm) (c x) =
    (mfderiv (J n) R f (c.symm (c x)) : V n →L[ℝ] ℝ).comp
      (mfderiv (J n) (J n) c.symm (c x) : V n →L[ℝ] V n) at h
  have hZero : mfderiv (J n) R f (c.symm (c x)) = 0 := by rwa [c.left_inv hSource]
  rw [hZero] at h
  exact hFM.trans (h.trans (ContinuousLinearMap.zero_comp _))

/-- Chart nondegeneracy yields the centered Hessian hypothesis
used by the analytic Morse normal form. -/
theorem isUnit_centeredMorseHessian_of_preferred_chart
    {f : M → ℝ} (hf : ContMDiff (J n) R ∞ f) (x : M) (hx : mfderiv (J n) R f x = 0)
    (h : chartCriticalPointsNondegenerate (n := n) f x {x}) :
    IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) f x) 0).det := by
  rw [centeredMorseCoordinateFunction_hessian]
  exact h x (mem_singleton x) (fderiv_preferredChart_eq_zero_of_mfderiv_eq_zero hf x hx)

/-- On any compact subset, nondegenerate critical points are
finite if every critical point there is nondegenerate. -/
theorem finite_nondegenerate_critical_points_on_compact
    [T2Space M] [SigmaCompactSpace M] {f : M → ℝ} (hf : ContMDiff (J n) R ∞ f) {K : Set M} (hK : IsCompact K)
    {d : ℕ} (hd : n = d + 1)
    (hMorse : ∀ x ∈ K, mfderiv (J n) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) f x) 0).det) :
    {x ∈ K | mfderiv (J n) R f x = 0}.Finite := by
  have hDim : Fintype.card (Fin n) = d + 1 := (Fintype.card_fin n).trans hd
  have hOpen (p : K) : ∃ U : Set M, IsOpen U ∧ p.val ∈ U ∧
      ∀ x ∈ U, mfderiv (J n) R f x = 0 → x = p.val := by
    by_cases hp : mfderiv (J n) R f p.val = 0
    · obtain ⟨negative, _, e, he, hZero, _, hei, hHeight⟩ :=
        exists_manifoldSmoothMorseNormalForm f p.val hf hp (hMorse p.val p.property hp)
      exact exists_isolatingOpen_of_quadraticMorseChart hf e he hZero hei hHeight
    · obtain ⟨U, hU, hpU, hReg⟩ := exists_regularHeight_open hf hDim hp
      exact ⟨U, hU, hpU, fun x hx hD => (hReg x hx hD).elim⟩
  choose U hU hIn hUnique using hOpen
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hIn ⟨x, hx⟩⟩)
  refine (t.finite_toSet.image (Subtype.val : K → M)).subset ?_
  intro x hx
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (ht hx.1)
  exact ⟨p, hp, (hUnique p x hxU hx.2).symm⟩

end

end Uniruledness.AbelianCover
