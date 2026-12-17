import Uniruledness.AbelianCover.ToricAnalyticBranchFrame
import Uniruledness.AbelianCover.ExplicitBranchAnalyticCoordinates

/-!
# Points away from the other branches are dense in each branch
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i

/-- The smooth part of one branch disjoint from the other branch
divisors, in the given vertex coordinates. -/
def toricAnalyticSimpleBranch (i : MaximalChart) (b : Fin 4) : Set V :=
  {x | β i b x = 0 ∧ ∀ c : Fin 4, c ≠ b → β i c x ≠ 0}

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous branch coordinates give points of the simple branch
arbitrarily near every point of that branch. -/
theorem toricAnalyticBranch_mem_closure_simple (i : MaximalChart) (b : Fin 4) (x : V)
    (hx : β i b x = 0) : x ∈ closure (toricAnalyticSimpleBranch i b) := by
  classical
  obtain ⟨π, _, _, _, hPivot, _, _, _, _⟩ := hBranchPolynomialSections_has_analyticCoordinates i x
  obtain ⟨B, r, e, hB, hr, hX, hCoord, _, _⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_with_inverse_for_permutation i x π
  have hP : π.symm b ≠ Fin.last 3 := by
    intro h
    have hb : b = π 3 := (π.apply_symm_apply b).symm.trans (congrArg π h)
    rw [hb] at hx
    exact hPivot hx
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hP
  have hjb : π j.castSucc = b := (congrArg π hj).trans (π.apply_symm_apply b)
  have hjB : j ∈ B := (hB j).mpr (by rw [hjb]; exact hx)
  have hE (k : Fin 3) (hk : k ∈ B) (z : V) : e z k = β i (π k.castSucc) z := by
    rw [hCoord]
    change MvPolynomial.aeval z (r k) = _
    rw [hr k hk]
    rfl
  have h0 : e x j = 0 := (hE j hjB x).trans (by rw [hjb]; exact hx)
  let U := fun z : V => Function.update z j (0 : ℂ)
  have hU : Continuous U := continuous_id.update j continuous_const
  have hU₀ : U (e x) = e x := by
    change Function.update (e x) j 0 = e x
    rw [← h0, Function.update_eq_self]
  have hT := e.map_source hX
  let P := e.symm ∘ U
  have hP₀ : P (e x) = x := by
    change e.symm (U (e x)) = x
    rw [hU₀, e.left_inv hX]
  have hPC : ContinuousAt P (e x) :=
    (e.symm.continuousAt (hU₀.symm ▸ hT)).comp hU.continuousAt
  have hAway : ∀ᶠ z in 𝓝 x, ∀ c : Fin 4, β i c x ≠ 0 → β i c z ≠ 0 := by
    apply eventually_all.mpr
    intro c
    by_cases hc : β i c x ≠ 0
    · have hC := (toricAnalyticBranchCoefficient_differentiable c i x).continuousAt
      exact (hC.eventually (isOpen_compl_singleton.eventually_mem hc)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hc h).elim)
  have hDense : Dense (puncturedCoordinates (Finset.univ : Finset (Fin 3))) := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  rw [mem_closure_iff]
  intro W hOpen hxW
  have hNear : ∀ᶠ z in 𝓝 (e x), U z ∈ e.target ∧ P z ∈ W ∧
      ∀ c : Fin 4, β i c x ≠ 0 → β i c (P z) ≠ 0 := by
    filter_upwards [hU.continuousAt.eventually (e.open_target.eventually_mem (hU₀.symm ▸ hT)),
      hPC.eventually (hOpen.eventually_mem (hP₀.symm ▸ hxW)),
      hPC.eventually (hP₀.symm ▸ hAway)] with z h₁ h₂ h₃
    exact ⟨h₁, h₂, fun c hc => h₃ c (by simpa only [hP₀] using hc)⟩
  obtain ⟨z, hz, hZT, hZW, hZA⟩ := hDense.inter_nhds_nonempty hNear
  have hRight : e (P z) = U z := e.right_inv hZT
  refine ⟨P z, hZW, ?_, ?_⟩
  · rw [← hjb, ← hE j hjB, hRight]
    exact Function.update_self _ _ _
  · intro c hc
    by_cases hcNZ : β i c x ≠ 0
    · exact hZA c hcNZ
    have hNeLast : π.symm c ≠ Fin.last 3 := by
      intro hh
      have heq : c = π 3 := (π.apply_symm_apply c).symm.trans (congrArg π hh)
      rw [heq] at hcNZ
      exact hcNZ hPivot
    obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hNeLast
    have hkc : π k.castSucc = c := (congrArg π hk).trans (π.apply_symm_apply c)
    have hkB : k ∈ B := (hB k).mpr (by rw [hkc]; exact not_ne_iff.mp hcNZ)
    have hkj : k ≠ j := by
      rintro rfl
      exact hc (hkc.symm.trans hjb)
    rw [← hkc, ← hE k hkB, hRight]
    simpa only [U, Function.update_of_ne hkj] using hz k (Finset.mem_univ k)

end

end Uniruledness.AbelianCover
