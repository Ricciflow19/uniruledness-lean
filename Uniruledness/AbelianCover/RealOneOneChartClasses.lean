import Uniruledness.AbelianCover.HermitianLineDeRhamClass
import Uniruledness.AbelianCover.ComplexPositiveFormPullback

/-!
# Real classes represented by closed forms of type (1,1)
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Closed real chart two-forms invariant under the simultaneous action
of the complex structure on the two arguments. -/
def realOneOneChartForms (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Submodule ℝ (closedChartTwoForms c A) where
  carrier := {α | ∀ i x, x ∈ (c i).target → ∀ v w : E,
    α.val i x ![Complex.I • v, Complex.I • w] = α.val i x ![v, w]}
  zero_mem' := by simp
  add_mem' := by
    intro α β hα hβ i x hx v w
    change α.val i x ![Complex.I • v, Complex.I • w] + β.val i x ![Complex.I • v, Complex.I • w] =
      α.val i x ![v, w] + β.val i x ![v, w]
    rw [hα i x hx, hβ i x hx]
  smul_mem' := by
    intro r α hα i x hx v w
    change r • α.val i x ![Complex.I • v, Complex.I • w] = r • α.val i x ![v, w]
    rw [hα i x hx]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real de Rham subspace admitting a closed representative of type (1,1). -/
def realOneOneChartClasses (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Submodule ℝ (AtlasDeRhamTwo c A) := by
  let f : ↥(closedChartTwoForms c A) →ₗ[ℝ] AtlasDeRhamTwo c A :=
    Submodule.mkQ (R := ℝ) (M := ↥(closedChartTwoForms c A)) (exactChartTwoForms c A)
  exact (realOneOneChartForms c A).map f

/-- The chart classes with a positive real (1,1) representative. -/
def kahlerChartClasses (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Set (AtlasDeRhamTwo c A) :=
  {a | ∃ α : closedChartTwoForms c A, α ∈ realOneOneChartForms c A ∧
    (∀ i x, x ∈ (c i).target → PositiveOnComplexLines (α.val i x)) ∧
      (Submodule.Quotient.mk α : AtlasDeRhamTwo c A) = a}

/-- The classes admitting a Kähler representative lie in the real (1,1) subspace. -/
theorem kahlerChartClasses_subset_realOneOneChartClasses
    (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    kahlerChartClasses c A ⊆ realOneOneChartClasses c A := by
  intro a ha
  obtain ⟨α, hα, _, hEq⟩ := ha
  exact ⟨α, hα, hEq⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sum of Kähler classes is represented by the sum of their positive forms. -/
theorem kahlerChartClasses_add {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {a b : AtlasDeRhamTwo c A} (ha : a ∈ kahlerChartClasses c A) (hb : b ∈ kahlerChartClasses c A) :
    a + b ∈ kahlerChartClasses c A := by
  obtain ⟨α, hα, hpα, hEqα⟩ := ha
  obtain ⟨β, hβ, hpβ, hEqβ⟩ := hb
  refine ⟨α + β, (realOneOneChartForms c A).add_mem hα hβ, ?_, ?_⟩
  · intro i x hx v hv
    change 0 < α.val i x ![v, Complex.I • v] + β.val i x ![v, Complex.I • v]
    exact add_pos (hpα i x hx v hv) (hpβ i x hx v hv)
  · change (Submodule.Quotient.mk α : AtlasDeRhamTwo c A) + Submodule.Quotient.mk β = a + b
    rw [hEqα, hEqβ]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a Kähler class by a positive real scalar preserves
membership in the Kähler cone. -/
theorem kahlerChartClasses_pos_smul {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {a : AtlasDeRhamTwo c A} (ha : a ∈ kahlerChartClasses c A) {r : ℝ} (hr : 0 < r) :
    r • a ∈ kahlerChartClasses c A := by
  obtain ⟨α, hα, hpα, hEqα⟩ := ha
  refine ⟨r • α, (realOneOneChartForms c A).smul_mem r hα, ?_, ?_⟩
  · intro i x hx v hv
    change 0 < r * α.val i x ![v, Complex.I • v]
    exact mul_pos hr (hpα i x hx v hv)
  · change r • (Submodule.Quotient.mk α : AtlasDeRhamTwo c A) = r • a
    rw [hEqα]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sum over a nonempty finite family of Kähler classes is Kähler. -/
theorem kahlerChartClasses_sum {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {J : Type*} (a : J → AtlasDeRhamTwo c A) (s : Finset J) (hs : s.Nonempty)
    (ha : ∀ j ∈ s, a j ∈ kahlerChartClasses c A) :
    (∑ j ∈ s, a j) ∈ kahlerChartClasses c A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hI := ha i (Finset.mem_insert_self i s)
    by_cases hS : s.Nonempty
    · exact kahlerChartClasses_add hI (ih hS fun j hj => ha j (Finset.mem_insert_of_mem hj))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, add_zero]
      exact hI

/-- A finite average of Kähler classes is Kähler. -/
theorem kahlerChartClasses_finite_average {c : I → OpenPartialHomeomorph M E}
    {A : I → I → E → E →L[ℂ] E} {J : Type*} [Fintype J] [Nonempty J]
    (a : J → AtlasDeRhamTwo c A) (ha : ∀ j, a j ∈ kahlerChartClasses c A) :
    ((Fintype.card J : ℝ)⁻¹ • ∑ j, a j) ∈ kahlerChartClasses c A :=
  kahlerChartClasses_pos_smul (kahlerChartClasses_sum a Finset.univ Finset.univ_nonempty fun j _ => ha j)
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Hermitian curvature of a holomorphic line represents a real
class of type (1,1). -/
theorem chartHermitianLineMetric_curvature_mem_realOneOneChartForms [CompleteSpace E]
    (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) (g : I → I → E → ℂ)
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (m : ChartHermitianLineMetric c g) :
    chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m ∈ realOneOneChartForms c A := by
  intro i x hx v w
  have hm := ((m.smooth i).contDiffAt ((c i).open_target.mem_nhds hx)).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  exact extDeriv_complexPotentialOneForm_complexStructure_invariant (hm.log (m.positive i x hx).ne') v w

end

end Uniruledness.AbelianCover
