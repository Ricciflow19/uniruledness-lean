import Uniruledness.AbelianCover.DolbeaultPolydiscCoordinates
import Uniruledness.AbelianCover.PlaneCoordinateCutoff

/-!
# Local solvability on finite products of plane domains
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

universe u

private abbrev C (n : ℕ) := Fin n → ℂ

/-- The product in complex coordinate space of a family of plane sets. -/
def complexCoordinateProduct {n : ℕ} (U : Fin n → Set ℂ) : Set (C n) :=
  {z | ∀ j, z j ∈ U j}

theorem complexCoordinateProduct_isOpen {n : ℕ} (U : Fin n → Set ℂ) (hU : ∀ j, IsOpen (U j)) :
    IsOpen (complexCoordinateProduct U) := by
  have hEq : complexCoordinateProduct U = ⋂ j, (fun z : C n => z j) ⁻¹' (U j) := by
    ext z
    simp [complexCoordinateProduct]
  rw [hEq]
  exact isOpen_iInter_of_finite (fun j => (hU j).preimage (continuous_apply j))

theorem complexCoordinateProduct_mono {n : ℕ} {U V : Fin n → Set ℂ}
    (h : ∀ j, U j ⊆ V j) : complexCoordinateProduct U ⊆ complexCoordinateProduct V :=
  fun _ hz j => h j (hz j)

private theorem complexCoordinateProduct_finCons {n : ℕ} (U : Fin (n + 1) → Set ℂ)
    (z : C (n + 1)) :
    z ∈ complexCoordinateProduct U ↔ z 0 ∈ U 0 ∧ Fin.tail z ∈ complexCoordinateProduct (fun j => U j.succ) := by
  constructor
  · intro hz
    exact ⟨hz 0, fun j => hz j.succ⟩
  · intro h j
    exact Fin.cases h.1 h.2 j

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

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth closed Dolbeault datum on a finite product of open plane
sets has a potential on the smaller product supplied with coordinate
cutoffs. The potential preserves the holomorphic parameter directions. -/
theorem exists_dolbeaultSolutionOnCoordinateProduct (n : ℕ) {P : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
    {s : Set P} (hs : IsOpen s) {U V : Fin n → Set ℂ}
    (hU : ∀ j, IsOpen (U j)) (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j)
    (cut : ∀ j, PlaneCoordinateCutoff (U j) (V j))
    (a : SmoothDolbeaultOneData (s ×ˢ complexCoordinateProduct V)) :
    ∃ u : P × C n → ℂ, ContDiffOn ℝ ∞ u (s ×ˢ complexCoordinateProduct U) ∧
      (∀ q ∈ s ×ˢ complexCoordinateProduct U, ∀ v : C n,
        antiHolomorphicFunctionDifferential u (0, v) q = a.coeff q (0, v)) ∧
      (∀ d : P, (∀ q ∈ s ×ˢ complexCoordinateProduct V, ∀ v : C n,
        antiHolomorphicFunctionDifferential (fun y => a.coeff y (0, v)) (d, 0) q = 0) →
        ∀ q ∈ s ×ˢ complexCoordinateProduct U, antiHolomorphicFunctionDifferential u (d, 0) q = 0) := by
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
    let U' (j : Fin n) := U j.succ
    let V' (j : Fin n) := V j.succ
    let A := s ×ˢ complexCoordinateProduct V'
    let B := s ×ˢ U 0
    let W := A ×ˢ U 0
    let S₁ := s ×ˢ complexCoordinateProduct V
    let T₁ := A ×ˢ V 0
    let S₂ := B ×ˢ complexCoordinateProduct V'
    let T := s ×ˢ complexCoordinateProduct U
    have hAv : IsOpen (complexCoordinateProduct V') := complexCoordinateProduct_isOpen _ (fun j => hV j.succ)
    have hSu : IsOpen (complexCoordinateProduct U') := complexCoordinateProduct_isOpen _ (fun j => hU j.succ)
    have hSv : IsOpen (complexCoordinateProduct V) := complexCoordinateProduct_isOpen _ hV
    have hA : IsOpen A := hs.prod hAv
    have hB : IsOpen B := hs.prod (hU 0)
    have hW : IsOpen W := hA.prod (hU 0)
    have he : MapsTo e T₁ S₁ := by
      rintro ⟨⟨p, z⟩, w⟩ h
      refine ⟨h.1.1, (complexCoordinateProduct_finCons V _).2 ?_⟩
      simp only [complexPolydiscJoinWithParameter_apply, e, Fin.cons_zero, Fin.tail_cons]
      exact ⟨h.2, h.1.2⟩
    let a₁ := a.pullbackLinear (hs.prod hSv) e.toContinuousLinearMap he
    let b := cut 0
    obtain ⟨u₁, hu₁, hu₁eq, hu₁res, hu₁preserve⟩ :=
      exists_smoothDolbeaultOneCoordinateReduction_of_cutoff hA (hU 0) (hV 0) (hUV 0)
        b.isCompact b.subset_outer b.value b.smooth b.one_inner b.zero_off a₁
    have hWsub : W ⊆ T₁ := Set.prod_mono Subset.rfl (hUV 0)
    have hWuniv : W ⊆ A ×ˢ (univ : Set ℂ) := Set.prod_mono Subset.rfl (subset_univ _)
    have hu₁W : ContDiffOn ℝ ∞ u₁ W := hu₁.mono hWuniv
    let res := (a₁.mono hWsub).subDifferential hW u₁ hu₁W
    have hRes (q v : (P × C n) × ℂ) :
        res.coeff q v = a₁.coeff q v - antiHolomorphicFunctionDifferential u₁ v q := rfl
    have hk : MapsTo k S₂ W := by
      rintro ⟨⟨p, w⟩, z⟩ h
      exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    let a₂ := res.pullbackLinear hW k.toContinuousLinearMap hk
    obtain ⟨u₂, hu₂, hu₂eq, hu₂preserve⟩ := ih hB (fun j => hU j.succ) (fun j => hV j.succ) (fun j => hUV j.succ) (fun j => cut j.succ) a₂
    let U₂ := B ×ˢ complexCoordinateProduct U'
    let L := k.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap
    let u := (u₁ ∘ e.symm) + (u₂ ∘ L)
    have hInv (q : P × C (n + 1)) (hq : q ∈ T) :
        e.symm q ∈ W ∧ L q ∈ U₂ := by
      obtain ⟨p, z⟩ := q
      have hz := (complexCoordinateProduct_finCons U z).1 hq.2
      exact ⟨⟨⟨hq.1, complexCoordinateProduct_mono (fun j => hUV j.succ) hz.2⟩, hz.1⟩,
        ⟨⟨hq.1, hz.1⟩, hz.2⟩⟩
    have hMap₁ : MapsTo e.symm T W := fun q hq => (hInv q hq).1
    have hMap₂ : MapsTo L T U₂ := fun q hq => (hInv q hq).2
    have hu : ContDiffOn ℝ ∞ u T :=
      (hu₁W.comp (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn hMap₁).add (hu₂.comp (L.restrictScalars ℝ).contDiff.contDiffOn hMap₂)
    have hB₁ (q : P × C (n + 1)) (hq : q ∈ T) :
        DifferentiableAt ℝ u₁ (e.symm q) :=
      (hu₁W.contDiffAt (hW.mem_nhds (hMap₁ hq))).differentiableAt (by simp)
    have hB₂ (q : P × C (n + 1)) (hq : q ∈ T) :
        DifferentiableAt ℝ u₂ (L q) :=
      (hu₂.contDiffAt ((hB.prod hSu).mem_nhds (hMap₂ hq))).differentiableAt (by simp)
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
        rw [antiDifferential_pullbackLinear a (hs.prod hSv) e.toContinuousLinearMap he hy]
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
          rw [antiDifferential_pullbackLinear a (hs.prod hSv) e.toContinuousLinearMap he (hWsub (hk hy))]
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
