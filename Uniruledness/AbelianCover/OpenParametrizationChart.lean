import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.QuadraticMorseGradientFlow

/-! An injective local diffeomorphism from an open model set
defines a chart on its full image. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {M D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

set_option maxHeartbeats 6600000 in
/-- The inverse chart of an open parametrization has exactly the given
open parameter set as its target. The chart recovers every parameter. -/
theorem exists_full_chart_of_injective_open_parametrization
    (U : Opens D) (y₀ : U) (j : U → M)
    (hj : IsLocalDiffeomorph (J D) (J E) ∞ j) (hInj : Injective j) :
    ∃ c : OpenPartialHomeomorph M D,
      c.source = range j ∧ c.target = (U : Set D) ∧ (∀ y : U, c (j y) = y.val) ∧
      ContMDiffOn (J E) (J D) ∞ c c.source ∧ ContMDiffOn (J D) (J E) ∞ c.symm c.target := by
  let V := hj.image
  let F := IsLocalDiffeomorph.diffeomorphToOpenRange hj hInj
  let A := opensInclusion_partialDiffeomorph (I := J E) V ⟨F y₀⟩
  let B := opensInclusion_partialDiffeomorph (I := J D) U ⟨y₀⟩
  let C := (A.symm.trans F.symm.toPartialDiffeomorph).trans B
  let c := C.toOpenPartialHomeomorph
  have hAT : A.target = (V : Set M) := Opens.openPartialHomeomorphSubtypeCoe_target V _
  have hS (x : M) : x ∈ c.source ↔ x ∈ range j := by
    change ((x ∈ A.target ∧ A.symm x ∈ (univ : Set V)) ∧ F.symm (A.symm x) ∈ (univ : Set U)) ↔ x ∈ V
    simp [hAT]
  have hC (y : U) : c (j y) = y.val := by
    have hDy : F y = A.symm (j y) := (A.left_inv (mem_univ (F y))).symm
    change (F.symm (A.symm (j y))).val = y.val
    rw [← hDy, F.symm_apply_apply]
  have hT : c.target = (U : Set D) := by
    rw [← c.image_source_eq_target]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := (hS x).mp hx
      exact (hC y).symm ▸ y.property
    · intro hz
      let y : U := ⟨z, hz⟩
      exact ⟨j y, (hS _).mpr (mem_range_self y), hC y⟩
  exact ⟨c, Set.ext hS, hT, hC, C.contMDiffOn_toFun, C.contMDiffOn_invFun⟩

/-- The full inverse chart of an open quadratic patch preserves
both the center and the prescribed quadratic expression. -/
theorem exists_full_quadratic_chart_of_open_parametrization
    {D V : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : Opens (D × V)) (y₀ : U) (h₀ : y₀.val = 0) (j : U → M)
    (hj : IsLocalDiffeomorph (J (D × V)) (J E) ∞ j) (hInj : Injective j)
    (f : M → ℝ) {h : ℝ} (hF : ∀ y, f (j y) = h + quadraticMorseFunction y.val) :
    ∃ c : OpenPartialHomeomorph M (D × V),
      c.source = range j ∧ c.target = (U : Set (D × V)) ∧
      (∀ y : U, c (j y) = y.val) ∧ (∀ y : U, c.symm y.val = j y) ∧
      j y₀ ∈ c.source ∧ c (j y₀) = 0 ∧
      ContMDiffOn (J E) (J (D × V)) ∞ c c.source ∧
      ContMDiffOn (J (D × V)) (J E) ∞ c.symm c.target ∧
      ∀ x ∈ c.source, f x = f (j y₀) + quadraticMorseFunction (c x) := by
  obtain ⟨c, hS, hT, hC, hc, hci⟩ := exists_full_chart_of_injective_open_parametrization U y₀ j hj hInj
  have hjC (y : U) : j y ∈ c.source := hS.symm ▸ mem_range_self y
  have hCi (y : U) : c.symm y.val = j y := (hC y) ▸ c.left_inv (hjC y)
  have hCenter : f (j y₀) = h := by
    rw [hF, h₀]
    simp [quadraticMorseFunction]
  refine ⟨c, hS, hT, hC, hCi, hjC y₀, (hC y₀).trans h₀, hc, hci, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hS ▸ hx
  rw [hCenter, hC, hF]

end

end Uniruledness.AbelianCover
