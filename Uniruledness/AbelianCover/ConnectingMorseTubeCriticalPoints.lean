import Uniruledness.AbelianCover.SeparableMorseHeightCriticalSet
import Uniruledness.AbelianCover.ConnectingOrbitCompactParameter
import Uniruledness.AbelianCover.MorseRegularityParameterStability

/-! The critical points of the separable compact-orbit
tube are exactly its two endpoints. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev I := Model (ℝ × (E × V))
private abbrev R := Model ℝ

set_option maxHeartbeats 3700000 in
/-- A separable height chart is critical exactly over the
two critical parameters of its longitudinal profile. -/
theorem critical_set_in_separable_two_critical_point_tube
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f) {p q : M} (h : ℝ → ℝ)
    (hh : Differentiable ℝ h) (hDer : ∀ s, deriv h s = 0 ↔ s = 0 ∨ s = 1)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T.symm T.target)
    (hS₀ : ((0 : ℝ), (0 : E × V)) ∈ T.source) (hS₁ : ((1 : ℝ), (0 : E × V)) ∈ T.source)
    (hT₀ : T (0, 0) = p) (hT₁ : T (1, 0) = q)
    (hProfile : ∀ z ∈ T.source,
      f (T z) = h z.1 + quadraticMorseFunction z.2) :
    {y ∈ T.target | mfderiv (Model D) R f y = 0} = {p, q} := by
  have hCrit (z : ℝ × (E × V)) (hz : z ∈ T.source) :
      mfderiv (Model D) R f (T z) = 0 ↔ (z.1 = 0 ∨ z.1 = 1) ∧ z.2 = 0 := by
    have hEq : f ∘ T =ᶠ[𝓝 z] fun w => h w.1 + quadraticMorseFunction w.2 :=
      (T.open_source.eventually_mem hz).mono hProfile
    have H := fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hf T.symm hTi hT (T.map_source hz)
    change fderiv ℝ (f ∘ T) (T.symm (T z)) = 0 ↔ mfderiv (Model D) R f (T z) = 0 at H
    rw [T.left_inv hz, hEq.fderiv_eq, fderiv_separable_morse_height_eq_zero_iff hh,
      hDer] at H
    exact H.symm
  ext y
  constructor
  · rintro ⟨hy, hdy⟩
    let z := T.symm y
    have hz := T.map_target hy
    have he : T z = y := T.right_inv hy
    obtain ⟨hEnds, hZ⟩ := (hCrit z hz).mp (he.symm ▸ hdy)
    rcases hEnds with ha | hb
    · exact Or.inl (he.symm.trans ((congrArg T (Prod.ext ha hZ)).trans hT₀))
    · exact Or.inr (he.symm.trans ((congrArg T (Prod.ext hb hZ)).trans hT₁))
  · rintro (rfl | rfl)
    · rw [← hT₀]
      exact ⟨T.map_source hS₀, (hCrit _ hS₀).mpr ⟨Or.inl rfl, rfl⟩⟩
    · rw [← hT₁]
      exact ⟨T.map_source hS₁, (hCrit _ hS₁).mpr ⟨Or.inr rfl, rfl⟩⟩

set_option maxHeartbeats 3700000 in
/-- A separable chart with the compact connecting-orbit
profile contains precisely the two specified critical
points. -/
theorem critical_set_in_connecting_morse_tube
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f) {p q : M} (hOrder : f p < f q)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (I (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (I (E := E) (V := V)) ∞ T.symm T.target)
    (hS₀ : ((0 : ℝ), (0 : E × V)) ∈ T.source) (hS₁ : ((1 : ℝ), (0 : E × V)) ∈ T.source)
    (hT₀ : T (0, 0) = p) (hT₁ : T (1, 0) = q)
    (hProfile : ∀ z ∈ T.source,
      f (T z) = connectingOrbitCompactHeight (f p) (f q) z.1 + quadraticMorseFunction z.2) :
    {y ∈ T.target | mfderiv (Model D) R f y = 0} = {p, q} := by
  exact critical_set_in_separable_two_critical_point_tube hf (connectingOrbitCompactHeight (f p) (f q))
    ((contDiff_connectingOrbitCompactHeight hOrder.le).differentiable (by simp))
    (deriv_connectingOrbitCompactHeight_eq_zero_iff hOrder) T hT hTi hS₀ hS₁ hT₀ hT₁ hProfile

end

end Uniruledness.AbelianCover
