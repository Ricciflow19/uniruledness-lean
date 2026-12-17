import Uniruledness.AbelianCover.DenseHolomorphicExtension
import Uniruledness.AbelianCover.ExplicitBranchAnalyticCoordinates
import Uniruledness.AbelianCover.LocalHolomorphicCoordinateDivision
import Uniruledness.AbelianCover.NormalizationAnalyticCharacterFrameDeck

/-!
# Holomorphic division by an actual toric branch equation
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 10700000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- Local holomorphic coordinates for the zero set turn a vanishing
holomorphic function into a globally divisible section. -/
theorem exists_holomorphic_division_of_adapted_coordinates {D f : V → ℂ} {U : Set V}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hAna : ∀ x ∈ U, AnalyticAt ℂ D x) (hDense : Dense {x | D x ≠ 0})
    (hZero : ∀ x ∈ U, D x = 0 → f x = 0)
    (hCoord : ∀ x ∈ U, D x = 0 → ∃ (e : OpenPartialHomeomorph V V) (i : Fin 3),
      x ∈ e.source ∧ AnalyticAt ℂ e x ∧ AnalyticAt ℂ e.symm (e x) ∧ ∀ y, e y i = D y) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g U ∧ EqOn f (fun x => D x * g x) U := by
  classical
  have hLocal (x : V) (hx : x ∈ U) :
      ∃ (W : Set V) (g : V → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        DifferentiableOn ℂ g W ∧ EqOn f (fun y => D y * g y) W := by
    by_cases hz : D x = 0
    · obtain ⟨e, i, he, heA, hInv, heD⟩ := hCoord x hx hz
      let F := f ∘ e.symm
      have hxT : e x ∈ e.target := e.map_source he
      have hxInv : e.symm (e x) ∈ U := by rwa [e.left_inv he]
      have hNear : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ e.symm y ∈ U ∧ AnalyticAt ℂ e.symm y := by
        filter_upwards [e.open_target.eventually_mem hxT, hInv.continuousAt.eventually (hU.eventually_mem hxInv),
          hInv.eventually_analyticAt] with y hy₁ hy₂ hy₃
        exact ⟨hy₁, hy₂, hy₃⟩
      obtain ⟨T, hT, hTOpen, hxT'⟩ := _root_.mem_nhds_iff.mp hNear
      have hF : DifferentiableOn ℂ F T := by
        apply hf.comp
        · exact fun y hy => (hT hy).2.2.differentiableAt.differentiableWithinAt
        · exact fun y hy => (hT hy).2.1
      have hFzero (y : V) (hy : y ∈ T) (hy₀ : y i = 0) : F y = 0 := by
        apply hZero _ (hT hy).2.1
        exact (heD (e.symm y)).symm.trans ((congrArg (fun v : V => v i) (e.right_inv (hT hy).1)).trans hy₀)
      obtain ⟨T', d, hT', hxT'', hSub, hd, hEq⟩ := exists_local_holomorphic_coordinate_division
        i hTOpen hF hFzero hxT' ((heD x).trans hz)
      have hNear' : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ U ∧ e y ∈ T' ∧ AnalyticAt ℂ e y := by
        filter_upwards [e.open_source.eventually_mem he, hU.eventually_mem hx,
          heA.continuousAt.eventually (hT'.eventually_mem hxT''), heA.eventually_analyticAt]
          with y hy₁ hy₂ hy₃ hy₄
        exact ⟨hy₁, hy₂, hy₃, hy₄⟩
      obtain ⟨W, hW, hw, hxW⟩ := _root_.mem_nhds_iff.mp hNear'
      refine ⟨W, d ∘ e, hw, hxW, fun y hy => (hW hy).2.1, hd.comp
        (fun y hy => (hW hy).2.2.2.differentiableAt.differentiableWithinAt)
        (fun y hy => (hW hy).2.2.1), ?_⟩
      intro y hy
      have hh := hEq (hW hy).2.2.1
      change f (e.symm (e y)) = e y i * d (e y) at hh
      rwa [e.left_inv (hW hy).1, heD] at hh
    · have hA := hAna x hx
      have hNear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ D y ≠ 0 ∧ AnalyticAt ℂ D y := by
        filter_upwards [hU.eventually_mem hx,
          hA.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hz), hA.eventually_analyticAt]
          with y hy hNz hAn
        exact ⟨hy, hNz, hAn⟩
      obtain ⟨W, hW, hw, hxW⟩ := _root_.mem_nhds_iff.mp hNear
      refine ⟨W, fun y => f y * (D y)⁻¹, hw, hxW, fun y hy => (hW hy).1, ?_, ?_⟩
      · apply (hf.mono (fun y hy => (hW hy).1)).mul
        exact fun y hy => ((hW hy).2.2.inv (hW hy).2.1).differentiableAt.differentiableWithinAt
      · intro y hy
        simp only
        rw [mul_left_comm, mul_inv_cancel₀ (hW hy).2.1, mul_one]
  have hh (x : V) (hx : x ∈ U) :
      ∃ (W : Set V) (g : V → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        DifferentiableOn ℂ g W ∧ EqOn g (fun y => f y / D y) (W ∩ {y | D y ≠ 0}) := by
    obtain ⟨W, g, hw, hxW, hWU, hg, he⟩ := hLocal x hx
    refine ⟨W, g, hw, hxW, hWU, hg, fun y hy => ?_⟩
    exact (eq_div_iff hy.2).mpr ((mul_comm _ _).trans (he hy.1).symm)
  obtain ⟨g, hg, hEq⟩ := exists_holomorphic_extension_of_local_dense_extensions hDense
    (fun y => f y / D y) hh
  have he (y : V) (hy : y ∈ U ∩ {y | D y ≠ 0}) : f y = D y * g y := by
    have h := (eq_div_iff hy.2).mp (hEq hy)
    exact h.symm.trans (mul_comm _ _)
  exact ⟨g, hg, continuousOn_eqOn_of_dense hDense hU hf.continuousOn (by
    apply ContinuousOn.mul
    · exact fun y hy => (hAna y hy).continuousAt.continuousWithinAt
    · exact hg.continuousOn) he⟩

private abbrev β (i : MaximalChart) (b : Fin 4) (x : V) :=
  MvPolynomial.aeval x (hBranchPolynomialSection ℂ i b)

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each branch of the actual normalization is a holomorphic
coordinate wherever its vertex equation vanishes. -/
theorem hBranchPolynomialSection_has_analytic_coordinate_at_zero
    (i : MaximalChart) (b : Fin 4) (x : V) (hx : β i b x = 0) :
    ∃ (e : OpenPartialHomeomorph V V) (j : Fin 3), x ∈ e.source ∧
      AnalyticAt ℂ e x ∧ AnalyticAt ℂ e.symm (e x) ∧ ∀ y, e y j = β i b y := by
  let π := Equiv.swap (0 : Fin 4) b
  have hπ : π ((0 : Fin 3).castSucc) = b := by
    change Equiv.swap (0 : Fin 4) b 0 = b
    exact Equiv.swap_apply_left _ _
  obtain ⟨B, r, e, hB, hr, hxE, he, heA, heInv⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_with_inverse_for_permutation i x π
  have h0 : (0 : Fin 3) ∈ B := (hB 0).mpr (by rw [hπ]; exact hx)
  refine ⟨e, 0, hxE, heA, heInv, fun y => ?_⟩
  rw [he]
  change MvPolynomial.aeval y (r 0) = β i b y
  rw [hr 0 h0, hπ]

/-- The nonzero locus of a branch equation is dense in its vertex. -/
theorem hBranchPolynomialSection_nonzero_dense (i : MaximalChart) (b : Fin 4) :
    Dense {x : V | β i b x ≠ 0} := by
  have h : Dense (toricComplexVertexMap i ⁻¹' toricComplexBranchComplement) :=
    toricComplexBranchComplement_dense.preimage (toricComplexVertexMap_openEmbedding i).isOpenMap
  apply h.mono
  intro x hx
  exact (toricComplexBranchComplement_chart i (toricComplexVertexMap i)
    (toricComplexVertexMap_schemePoint i) x).mp hx b

/-- Holomorphic functions vanishing on an actual branch are divisible
by its vertex equation on every open subset of that vertex. -/
theorem hBranchPolynomialSection_holomorphic_division
    (i : MaximalChart) (b : Fin 4) {U : Set V} (hU : IsOpen U)
    {f : V → ℂ} (hf : DifferentiableOn ℂ f U) (hz : ∀ x ∈ U, β i b x = 0 → f x = 0) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g U ∧ EqOn f (fun x => β i b x * g x) U :=
  exists_holomorphic_division_of_adapted_coordinates hU hf
    (fun x _ => complexPolynomial_analyticAt _ x) (hBranchPolynomialSection_nonzero_dense i b)
    hz (fun x _ => hBranchPolynomialSection_has_analytic_coordinate_at_zero i b x)

end

end Uniruledness.AbelianCover
