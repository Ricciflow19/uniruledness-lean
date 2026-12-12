import Uniruledness.AbelianCover.DolbeaultPolydiscCoordinates

/-!
# Local solvability of the closed Dolbeault equation on polydisks
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

universe u

private abbrev C (n : ℕ) := Fin n → ℂ

section Pullback

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private theorem antiDifferential_pullbackLinear {S : Set F} {T : Set E}
    (a : SmoothDolbeaultOneData S) (hS : IsOpen S) (A : E →L[ℂ] F)
    (hMap : MapsTo A T S) {x : E} (hx : x ∈ T) (d v : E) :
    antiHolomorphicFunctionDifferential (fun y => (a.pullbackLinear hS A hMap).coeff y v) d x =
      antiHolomorphicFunctionDifferential (fun y => a.coeff y (A v)) (A d) (A x) := by
  have hEq : (fun y => (a.pullbackLinear hS A hMap).coeff y v) = (fun y => a.coeff y (A v)) ∘ A := by
    funext y
    exact a.pullbackLinear_apply hS A hMap y v
  have hD := ((a.smooth (A v)).contDiffAt (hS.mem_nhds (hMap hx))).differentiableAt (by simp)
  rw [hEq, antiHolomorphicFunctionDifferential_comp_clm _ hD]

end Pullback

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth closed Dolbeault datum admits a potential on each
smaller concentric polydisk. The potential can preserve every
parameter direction in which its vertical coefficients are
already holomorphic. -/
theorem exists_dolbeaultSolutionOnPolydisc (n : ℕ) {P : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
    {s : Set P} (hs : IsOpen s) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (a : SmoothDolbeaultOneData (s ×ˢ ball (0 : C n) R)) :
    ∃ u : P × C n → ℂ, ContDiffOn ℝ ∞ u (s ×ˢ ball (0 : C n) r) ∧
      (∀ q ∈ s ×ˢ ball (0 : C n) r, ∀ v : C n,
        antiHolomorphicFunctionDifferential u (0, v) q = a.coeff q (0, v)) ∧
      (∀ d : P, (∀ q ∈ s ×ˢ ball (0 : C n) R, ∀ v : C n,
        antiHolomorphicFunctionDifferential (fun y => a.coeff y (0, v)) (d, 0) q = 0) →
        ∀ q ∈ s ×ˢ ball (0 : C n) r, antiHolomorphicFunctionDifferential u (d, 0) q = 0) := by
  induction n generalizing P with
  | zero =>
    refine ⟨0, contDiffOn_const, ?_, ?_⟩
    · intro q _ v
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv]
      change antiHolomorphicFunctionDifferential (0 : P × C 0 → ℂ) 0 q = a.coeff q 0
      simp
    · intro d _ q _
      change antiHolomorphicFunctionDifferential (0 : P × C 0 → ℂ) (d, 0) q = 0
      simp [antiHolomorphicFunctionDifferential, fderiv_zero]
  | succ n ih =>
    let e := complexPolydiscJoinWithParameter P n
    let k := complexPolydiscSwapDisk P n
    let ρ := (r + R) / 2
    have hR : 0 < R := hr.trans hrR
    have hrρ : r < ρ := by dsimp [ρ]; linarith
    have hρR : ρ < R := by dsimp [ρ]; linarith
    let A := s ×ˢ ball (0 : C n) R
    let B := s ×ˢ ball (0 : ℂ) ρ
    let W := A ×ˢ ball (0 : ℂ) ρ
    let S₁ := s ×ˢ ball (0 : C (n + 1)) R
    let T₁ := A ×ˢ ball (0 : ℂ) R
    let S₂ := B ×ˢ ball (0 : C n) R
    let T := s ×ˢ ball (0 : C (n + 1)) r
    have hA : IsOpen A := hs.prod isOpen_ball
    have hB : IsOpen B := hs.prod isOpen_ball
    have hW : IsOpen W := hA.prod isOpen_ball
    have hT₁ : IsOpen T₁ := hA.prod isOpen_ball
    have he : MapsTo e T₁ S₁ := by
      rintro ⟨⟨p, z⟩, w⟩ h
      refine ⟨h.1.1, (complexPolydiscSplit_mem_ball hR _).2 ?_⟩
      simp only [complexPolydiscJoinWithParameter_apply, e, complexPolydiscSplit_apply,
        Fin.cons_zero, Fin.tail_cons, mem_prod]
      exact ⟨h.1.2, h.2⟩
    let a₁ := a.pullbackLinear (hs.prod isOpen_ball) e.toContinuousLinearMap he
    obtain ⟨u₁, hu₁, hu₁eq, hu₁res, hu₁preserve⟩ :=
      exists_smoothDolbeaultOneCoordinateReduction hA (hr.trans hrρ) hρR a₁
    have hWsub : W ⊆ T₁ := Set.prod_mono Subset.rfl (ball_subset_ball hρR.le)
    have hWuniv : W ⊆ A ×ˢ (univ : Set ℂ) := Set.prod_mono Subset.rfl (subset_univ _)
    have hu₁W : ContDiffOn ℝ ∞ u₁ W := hu₁.mono hWuniv
    let res := (a₁.mono hWsub).subDifferential hW u₁ hu₁W
    have hRes (q v : (P × C n) × ℂ) :
        res.coeff q v = a₁.coeff q v - antiHolomorphicFunctionDifferential u₁ v q := rfl
    have hk : MapsTo k S₂ W := by
      rintro ⟨⟨p, w⟩, z⟩ h
      exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    let a₂ := res.pullbackLinear hW k.toContinuousLinearMap hk
    obtain ⟨u₂, hu₂, hu₂eq, hu₂preserve⟩ := ih hB a₂
    let U₂ := B ×ˢ ball (0 : C n) r
    let L := k.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap
    let u := (u₁ ∘ e.symm) + (u₂ ∘ L)
    have hInv (q : P × C (n + 1)) (hq : q ∈ T) :
        e.symm q ∈ W ∧ L q ∈ U₂ := by
      obtain ⟨p, z⟩ := q
      have hz := (complexPolydiscSplit_mem_ball hr z).1 hq.2
      refine ⟨⟨⟨hq.1, ball_subset_ball hrR.le hz.1⟩, ball_subset_ball hrρ.le hz.2⟩,
        ⟨⟨hq.1, ball_subset_ball hrρ.le hz.2⟩, hz.1⟩⟩
    have hMap₁ : MapsTo e.symm T W := fun q hq => (hInv q hq).1
    have hMap₂ : MapsTo L T U₂ := fun q hq => (hInv q hq).2
    have hu : ContDiffOn ℝ ∞ u T :=
      (hu₁W.comp (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn hMap₁).add (hu₂.comp (L.restrictScalars ℝ).contDiff.contDiffOn hMap₂)
    have hB₁ (q : P × C (n + 1)) (hq : q ∈ T) :
        DifferentiableAt ℝ u₁ (e.symm q) :=
      (hu₁W.contDiffAt (hW.mem_nhds (hMap₁ hq))).differentiableAt (by simp)
    have hB₂ (q : P × C (n + 1)) (hq : q ∈ T) :
        DifferentiableAt ℝ u₂ (L q) :=
      (hu₂.contDiffAt ((hB.prod isOpen_ball).mem_nhds (hMap₂ hq))).differentiableAt (by simp)
    have huDiff (q : P × C (n + 1)) (hq : q ∈ T) (v : P × C (n + 1)) :
        antiHolomorphicFunctionDifferential u v q =
          antiHolomorphicFunctionDifferential u₁ (e.symm v) (e.symm q) +
          antiHolomorphicFunctionDifferential u₂ (L v) (L q) := by
      have h₁ := (hB₁ q hq).comp q ((e.symm.toContinuousLinearMap.restrictScalars ℝ).differentiableAt)
      have h₂ := (hB₂ q hq).comp q ((L.restrictScalars ℝ).differentiableAt)
      rw [show u = _ from rfl, antiHolomorphicFunctionDifferential_add h₁ h₂]
      exact congrArg₂ (· + ·)
        (antiHolomorphicFunctionDifferential_comp_clm e.symm.toContinuousLinearMap (hB₁ q hq) v)
        (antiHolomorphicFunctionDifferential_comp_clm L (hB₂ q hq) v)
    have hResDisk (q : (P × C n) × ℂ) (hq : q ∈ W) (w : ℂ) :
        res.coeff q (0, w) = 0 := by
      rw [show (0, w) = w • ((0, 1) : (P × C n) × ℂ) by simp [Prod.smul_mk],
        LinearMap.map_smulₛₗ, hRes, hu₁eq q hq, sub_self, smul_zero]
    have hTwoPresDisk (w : ℂ) (q : (P × ℂ) × C n) (hq : q ∈ U₂) :
        antiHolomorphicFunctionDifferential u₂ ((0, w), 0) q = 0 := by
      apply hu₂preserve (0, w) _ q hq
      intro y hy v
      rw [antiDifferential_pullbackLinear res hW k.toContinuousLinearMap hk hy]
      have h : k ((0, w), (0 : C n)) = (0, w) := rfl
      change antiHolomorphicFunctionDifferential (fun y' => res.coeff y' (k (0, v)))
        (k ((0, w), (0 : C n))) (k y) = 0
      rw [h, show (0, w) = w • ((0, 1) : (P × C n) × ℂ) by simp [Prod.smul_mk],
        antiHolomorphicFunctionDifferential_smul_direction]
      change _ • antiHolomorphicFunctionDifferential (fun y' => res.coeff y' (k (0, v))) (0, 1) (k y) = 0
      simpa only [hRes, smul_zero] using congrArg (fun t : ℂ => (starRingEnd ℂ) w • t)
        (hu₁res (k (0, v)) (k y) (hk hy))
    refine ⟨u, hu, ?_, ?_⟩
    · intro q hq v
      let q₁ := e.symm q
      let q₂ := L q
      let v₀ := v 0
      let v' := Fin.tail v
      have hq₁ : q₁ ∈ W := hMap₁ hq
      have hq₂ : q₂ ∈ U₂ := hMap₂ hq
      have hkq : k q₂ = q₁ := k.apply_symm_apply _
      have hV₁ : e.symm (0, v) = ((0, v'), v₀) := rfl
      have hV₂ : L (0, v) = ((0, v₀), v') := rfl
      have hResSplit : res.coeff q₁ ((0, v'), v₀) = res.coeff q₁ ((0, v'), 0) := by
        have hV : (((0, v'), v₀) : (P × C n) × ℂ) = ((0, v'), 0) + (0, v₀) := by
          apply Prod.ext <;> simp
        calc
          _ = res.coeff q₁ (((0, v'), 0) + (0, v₀)) := congrArg (res.coeff q₁) hV
          _ = _ := by rw [map_add, hResDisk q₁ hq₁ v₀, add_zero]
      have hu₂Val : antiHolomorphicFunctionDifferential u₂ ((0, v₀), v') q₂ =
          res.coeff q₁ ((0, v'), 0) := by
        have hV : (((0, v₀), v') : (P × ℂ) × C n) = ((0, v₀), 0) + (0, v') := by
          apply Prod.ext <;> simp
        rw [hV, antiHolomorphicFunctionDifferential_add_direction, hTwoPresDisk v₀ q₂ hq₂, zero_add,
          hu₂eq q₂ hq₂ v']
        rw [SmoothDolbeaultOneData.pullbackLinear_apply]
        exact congrArg (fun y => res.coeff y ((0, v'), 0)) hkq
      rw [huDiff q hq, hV₁, hV₂, hu₂Val, ← hResSplit, hRes]
      have hCoeff : a₁.coeff q₁ ((0, v'), v₀) = a.coeff q (0, v) := by
        rw [SmoothDolbeaultOneData.pullbackLinear_apply]
        exact congrArg₂ (fun x w => a.coeff x w) (e.apply_symm_apply q)
          (congrArg e hV₁.symm |>.trans (e.apply_symm_apply (0, v)))
      rw [hCoeff]
      abel
    · intro d hd q hq
      have hD : e ((d, 0), (0 : ℂ)) = (d, 0) := by
        change (d, Fin.cons (α := fun _ : Fin (n + 1) => ℂ) 0 (0 : C n)) = (d, 0)
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp
      have hParam₁ (x : (P × C n) × ℂ) (hx : x ∈ A ×ˢ (univ : Set ℂ)) :
          antiHolomorphicFunctionDifferential u₁ ((d, 0), 0) x = 0 := by
        apply hu₁preserve (d, 0) _ x hx
        intro y hy
        rw [antiDifferential_pullbackLinear a (hs.prod isOpen_ball) e.toContinuousLinearMap he hy]
        change antiHolomorphicFunctionDifferential (fun y' => a.coeff y' (e (0, 1)))
          (e ((d, 0), 0)) (e y) = 0
        rw [hD]
        exact hd (e y) (he hy) (Fin.cons 1 0)
      have hParam₂ : antiHolomorphicFunctionDifferential u₂ ((d, 0), 0) (L q) = 0 := by
        apply hu₂preserve (d, 0) _ (L q) (hMap₂ hq)
        intro y hy v
        rw [antiDifferential_pullbackLinear res hW k.toContinuousLinearMap hk hy]
        have hkD : k ((d, 0), (0 : C n)) = ((d, 0), 0) := rfl
        change antiHolomorphicFunctionDifferential (fun y' => res.coeff y' (k (0, v)))
          (k ((d, 0), (0 : C n))) (k y) = 0
        rw [hkD]
        have hPrev : antiHolomorphicFunctionDifferential
            (fun y' => (a₁.mono hWsub).coeff y' (k (0, v))) ((d, 0), 0) (k y) = 0 := by
          change antiHolomorphicFunctionDifferential (fun y' => a₁.coeff y' (k (0, v))) ((d, 0), 0) (k y) = 0
          rw [antiDifferential_pullbackLinear a (hs.prod isOpen_ball) e.toContinuousLinearMap he (hWsub (hk hy))]
          change antiHolomorphicFunctionDifferential (fun y' => a.coeff y' (e (k (0, v))))
            (e ((d, 0), 0)) (e (k y)) = 0
          rw [hD]
          exact hd (e (k y)) (he (hWsub (hk hy))) (Fin.cons 0 v)
        exact (a₁.mono hWsub).subDifferential_preserves_holomorphicDirection hW hu₁W (hk hy) hPrev
          ((hW.eventually_mem (hk hy)).mono fun y' hy' => hParam₁ y' (hWuniv hy'))
      have hV₁ : e.symm (d, 0) = ((d, 0), 0) := rfl
      have hV₂ : L (d, 0) = ((d, 0), 0) := rfl
      rw [huDiff q hq, hV₁, hV₂, hParam₁ _ (hWuniv (hMap₁ hq)), hParam₂, add_zero]

end

end Uniruledness.AbelianCover
