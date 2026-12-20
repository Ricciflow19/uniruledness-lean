import Uniruledness.AbelianCover.TwoSphereSurgeryTraceOpenGluing
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.CompactMorseBandPSC

/-! The only critical chart in a two-sphere-surgery trace has its
three-dimensional negative disk and the prescribed positive disk. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev HandleModel := Euc 3 × Euc 4

variable {I W : Type} [Fintype I] [DecidableEq I] [TopologicalSpace W]
  [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W]

set_option maxHeartbeats 13500000 in
omit [DecidableEq I] [IsManifold (J (I → ℝ)) ∞ W] in
/-- The quadratic handle supplies the exact index-three Morse
coordinates at the center of the trace. -/
theorem exists_twoSphereSurgeryTrace_center_MorseChart
    {l u r : ℝ} (F : W → ℝ)
    (j : twoSphereSurgeryTraceHandle l u r → W)
    (hj : IsLocalDiffeomorph (J (HandleModel)) (J (I → ℝ)) ∞ j) (hInj : Injective j)
    (hF : ∀ y, F (j y) = quadraticMorseFunction y.val)
    (y₀ : twoSphereSurgeryTraceHandle l u r) (h₀ : y₀.val = 0) :
    ∃ e : OpenPartialHomeomorph W (HandleModel),
      j y₀ ∈ e.source ∧ e (j y₀) = 0 ∧
      ContMDiffOn (J (I → ℝ)) (J (HandleModel)) ∞ e e.source ∧
      ContMDiffOn (J (HandleModel)) (J (I → ℝ)) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, F x = F (j y₀) + quadraticMorseFunction (e x) := by
  let Y := twoSphereSurgeryTraceHandle l u r
  let U := hj.image
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hj hInj
  let a := opensInclusion_partialDiffeomorph (I := J (I → ℝ)) U ⟨D y₀⟩
  let b := opensInclusion_partialDiffeomorph (I := J (HandleModel)) Y ⟨y₀⟩
  let S := (a.symm.trans D.symm.toPartialDiffeomorph).trans b
  have hAT : a.target = (U : Set W) := Opens.openPartialHomeomorphSubtypeCoe_target U _
  have hS (x : W) : x ∈ S.source ↔ x ∈ U := by
    change ((x ∈ a.target ∧ a.symm x ∈ (univ : Set U)) ∧ D.symm (a.symm x) ∈ (univ : Set Y)) ↔ x ∈ U
    simp [hAT]
  have hX (x : W) (hx : x ∈ S.source) : j (D.symm (a.symm x)) = x := by
    have h := D.apply_symm_apply (a.symm x)
    have h' : j (D.symm (a.symm x)) = (a.symm x).val := congrArg (fun u : U => u.val) h
    exact h'.trans (a.right_inv (hAT.symm ▸ (hS x).mp hx))
  have hy₀ : j y₀ ∈ S.source := (hS _).mpr (mem_range_self y₀)
  have hD₀ : D.symm (a.symm (j y₀)) = y₀ := hInj (hX _ hy₀)
  have hZero : S (j y₀) = 0 := by
    change (D.symm (a.symm (j y₀))).val = 0
    rw [hD₀, h₀]
  have hValue : F (j y₀) = 0 := by rw [hF, h₀]; simp [quadraticMorseFunction]
  refine ⟨S.toOpenPartialHomeomorph, hy₀, hZero, S.contMDiffOn_toFun, S.contMDiffOn_invFun, ?_⟩
  intro x hx
  rw [hValue, zero_add]
  change F x = quadraticMorseFunction (D.symm (a.symm x)).val
  rw [← hF, hX x hx]

omit [DecidableEq I] [IsManifold (J (I → ℝ)) ∞ W] in
/-- With positive normal disk of dimension at least three, the
center chart is admissible for the PSC surgery theorem. -/
theorem twoSphereSurgeryTrace_center_hasPSCMorseChart
    {l u r : ℝ} (F : W → ℝ)
    (j : twoSphereSurgeryTraceHandle l u r → W)
    (hj : IsLocalDiffeomorph (J (HandleModel)) (J (I → ℝ)) ∞ j) (hInj : Injective j)
    (hF : ∀ y, F (j y) = quadraticMorseFunction y.val)
    (y₀ : twoSphereSurgeryTraceHandle l u r) (h₀ : y₀.val = 0) :
    HasPSCMorseChart (I := I) F (j y₀) 6 := by
  obtain ⟨e, he, he₀, heS, heT, hQ⟩ := exists_twoSphereSurgeryTrace_center_MorseChart F j hj hInj hF y₀ h₀
  exact ⟨3, 4, e, by decide, by decide, by decide, he, he₀, heS, heT, hQ⟩

end

end Uniruledness.AbelianCover
