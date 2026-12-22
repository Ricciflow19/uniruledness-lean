import Uniruledness.AbelianCover.NormalizationComplexDeckAction

/-!
# Complex deck stabilizers at simple branch points
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev R := rootsOfUnity 3 ℂ

/-- Multiply the radical corresponding to one branch by a cube root of
unity, with the fourth homogeneous coordinate normalized to one. -/
def normalizationComplexBranchMultiplier (b : Fin 4) (μ : R) : NormalizationComplexDeckGroup :=
  fun j => if b = 3 then μ⁻¹ else if j.castSucc = b then μ else 1

private theorem branchMultiplier_injective (b : Fin 4) :
    Function.Injective (normalizationComplexBranchMultiplier b) := by
  intro μ ν h
  by_cases hb : b = 3
  · have hEq : μ⁻¹ = ν⁻¹ := by
      simpa only [normalizationComplexBranchMultiplier, if_pos hb] using congrFun h (0 : Fin 3)
    simpa only [inv_inv] using congrArg Inv.inv hEq
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hb
    simpa only [normalizationComplexBranchMultiplier, if_neg hb, if_pos hj] using congrFun h j

private def rootMultiplier (g : NormalizationComplexDeckGroup) : Fin 4 → R := Fin.lastCases 1 g

private theorem rootMultiplier_val (g : NormalizationComplexDeckGroup) (c : Fin 4) :
    (rootMultiplier g c).val = homogeneousMultiplier g c := by
  refine Fin.lastCases ?_ (fun k => ?_) c
  · simp only [rootMultiplier, homogeneousMultiplier, Fin.lastCases_last, OneMemClass.coe_one]
  · simp only [rootMultiplier, homogeneousMultiplier, Fin.lastCases_castSucc]

private theorem rootMultiplier_three (g : NormalizationComplexDeckGroup) : rootMultiplier g 3 = 1 := by
  change rootMultiplier g (Fin.last 3) = (1 : R)
  simp only [rootMultiplier, Fin.lastCases_last]

private theorem rootMultiplier_castSucc (g : NormalizationComplexDeckGroup) (j : Fin 3) :
    rootMultiplier g j.castSucc = g j := by simp only [rootMultiplier, Fin.lastCases_castSucc]

set_option maxHeartbeats 9500000 in
private theorem rootMultiplier_branchMultiplier_off (b c : Fin 4) (h : c ≠ b) (μ : R) :
    rootMultiplier (normalizationComplexBranchMultiplier b μ) c = if b = 3 then μ⁻¹ else 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) c h
  · intro h
    have hb : b ≠ 3 := h.symm
    change rootMultiplier (normalizationComplexBranchMultiplier b μ) 3 = _
    rw [rootMultiplier_three, if_neg hb]
  · intro h
    simp only [rootMultiplier_castSucc, normalizationComplexBranchMultiplier, if_neg h]

private theorem rootMultiplier_branchMultiplier_self (b : Fin 4) (μ : R) :
    rootMultiplier (normalizationComplexBranchMultiplier b μ) b = if b = 3 then 1 else μ := by
  refine Fin.lastCases ?_ (fun j => ?_) b
  · simp [rootMultiplier_three]
  · have h : j.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last j
    simp only [rootMultiplier_castSucc, normalizationComplexBranchMultiplier, h, if_false, if_true]

/-- Normalizing by any denominator radical distinct from the given branch
makes the inertia action multiply exactly that branch ratio. -/
theorem normalizationComplexBranchMultiplier_ratio (b c d : Fin 4) (hd : d ≠ b) (μ : R) :
    (homogeneousMultiplier (normalizationComplexBranchMultiplier b μ) c : ℂ) /
      (homogeneousMultiplier (normalizationComplexBranchMultiplier b μ) d : ℂ) =
      if c = b then (μ.val : ℂ) else 1 := by
  let g := normalizationComplexBranchMultiplier b μ
  have hR : rootMultiplier g c / rootMultiplier g d = if c = b then μ else 1 := by
    rw [rootMultiplier_branchMultiplier_off b d hd μ]
    by_cases h : c = b
    · subst c
      rw [if_pos rfl, rootMultiplier_branchMultiplier_self b μ]
      split <;> simp
    · rw [if_neg h, rootMultiplier_branchMultiplier_off b c h μ, div_self']
  by_cases h : c = b <;>
    simpa [h, rootMultiplier_val] using congrArg (fun a : R => (a.val : ℂ)) hR

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
/-- At a point above exactly one branch divisor, its deck stabilizer
consists of the multipliers of that branch radical. -/
theorem normalizationComplexDeck_simple_branch_stabilizer (g : NormalizationComplexDeckGroup)
    (q : normalizationComplexPoints) (π : Equiv.Perm (Fin 4)) (u : Fin 3 → ℂ) (b : Fin 4)
    (hq : q.val.2 = branchComplexProjectiveChart π u) (hDenom : π 3 ≠ b)
    (hRoots : ∀ j, u j = 0 ↔ π j.castSucc = b) :
    g • q = q ↔ ∃ μ : R, g = normalizationComplexBranchMultiplier b μ := by
  rw [normalizationComplexDeck_smul_eq_self_iff g q π u hq]
  constructor
  · intro h
    let w := rootMultiplier g
    let μ := w b / w (π 3)
    have hOff (c : Fin 4) (hc : c ≠ b) : w c = w (π 3) := by
      by_cases hLast : c = π 3
      · exact congrArg w hLast
      · have hI : π.symm c ≠ Fin.last 3 := by
          intro hEq
          exact hLast ((π.apply_symm_apply c).symm.trans (congrArg π hEq))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hI
        have hJ := (congrArg π hj).trans (π.apply_symm_apply c)
        have hNZ : u j ≠ 0 := fun hZ => hc (hJ.symm.trans ((hRoots j).mp hZ))
        rw [← hJ]
        apply Subtype.ext
        change (rootMultiplier g (π j.castSucc)).val = (rootMultiplier g (π 3)).val
        simpa only [rootMultiplier_val] using h j hNZ
    refine ⟨μ, ?_⟩
    funext j
    change g j = if b = 3 then μ⁻¹ else if j.castSucc = b then μ else 1
    have hW : w j.castSucc = g j := rootMultiplier_castSucc g j
    by_cases hb : b = 3
    · have hWb : w b = 1 := by rw [hb]; exact rootMultiplier_three g
      have hjb : j.castSucc ≠ b := fun h => Fin.castSucc_ne_last j (h.trans hb)
      rw [if_pos hb, ← hW, hOff j.castSucc hjb]
      simp only [μ, hWb, one_div, inv_inv]
    · have hWd : w (π 3) = 1 := (hOff 3 (fun h => hb h.symm)).symm.trans (rootMultiplier_three g)
      rw [if_neg hb, ← hW]
      by_cases hj : j.castSucc = b
      · rw [if_pos hj, hj]
        simp only [μ, hWd, div_one]
      · rw [if_neg hj, hOff _ hj, hWd]
  · rintro ⟨μ, rfl⟩ j hj
    have hJ : π j.castSucc ≠ b := fun h => hj ((hRoots j).mpr h)
    rw [← rootMultiplier_val, ← rootMultiplier_val,
      rootMultiplier_branchMultiplier_off b _ hJ μ,
      rootMultiplier_branchMultiplier_off b _ hDenom μ]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
/-- In the actual ordinary complex normalization, a point over exactly
one branch has precisely three stabilizing deck transformations. -/
theorem normalizationComplexPoint_simple_branch_stabilizer_card (q : normalizationComplexPoints)
    (b : Fin 4) (h : ∀ j : Fin 4, normalizationComplexProjection q ∈ toricComplexBranchDivisor j ↔ j = b) :
    Nat.card {g : NormalizationComplexDeckGroup // g • q = q} = 3 := by
  obtain ⟨i, C, a, E, t, _, _, rfl, hBase, hRad, hA⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  let f (j : Fin 4) := MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i j)
  have hZero (j : Fin 4) : f j = 0 ↔ j = b := by
    have hLocal := h j
    rw [hBase, toricComplexBranchDivisor_chart i a hA] at hLocal
    exact hLocal
  have hd : f (C.perm 3) ≠ 0 := t.property.2.1
  have hDenom : C.perm 3 ≠ b := fun hb => hd ((hZero _).mpr hb)
  have hRoots (j : Fin 3) : t.val.2 j = 0 ↔ C.perm j.castSucc = b := by
    rw [← hZero]
    have hEq : t.val.2 j ^ 3 * f (C.perm 3) = f (C.perm j.castSucc) :=
      (eq_div_iff hd).mp (t.property.2.2 j)
    constructor
    · intro hz
      simpa only [hz, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using hEq.symm
    · intro hz
      by_contra hNZ
      exact (mul_ne_zero (pow_ne_zero 3 hNZ) hd) (hEq.trans hz)
  have hFix (g : NormalizationComplexDeckGroup) :=
    normalizationComplexDeck_simple_branch_stabilizer g (E t) C.perm t.val.2 b (hRad t) hDenom hRoots
  let e (μ : R) : {g : NormalizationComplexDeckGroup // g • E t = E t} :=
    ⟨normalizationComplexBranchMultiplier b μ, (hFix _).mpr ⟨μ, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro μ ν hEq
      exact branchMultiplier_injective b (congrArg Subtype.val hEq)
    · intro g
      obtain ⟨μ, hμ⟩ := (hFix g.val).mp g.property
      exact ⟨μ, Subtype.ext hμ.symm⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  exact (Nat.card_congr (Equiv.ofBijective e he)).symm.trans hζ.card_rootsOfUnity

end

end Uniruledness.AbelianCover
