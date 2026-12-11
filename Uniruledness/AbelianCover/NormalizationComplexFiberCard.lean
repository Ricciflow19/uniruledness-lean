import Uniruledness.AbelianCover.CubicRootFiberPoints
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering
import Mathlib.Data.Fintype.Option

/-!
# Fibers of the ordinary complex covering
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option backward.isDefEq.respectTransparency false in
private theorem denominator_nonzero {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (z : C.complexBaseDomain) :
    MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 := by
  letI := C.ground
  obtain ⟨g, hZ, _⟩ := (C.complexBaseDomain_iff_existsUnique z.val).mp z.property
  have h := C.eval_branchSections g (C.perm 3)
  rw [hZ, C.denominator_eq] at h
  rw [← h]
  exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map g)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the transverse affine domain the number of normalized points
is three to the number of nonvanishing numerator branch sections. -/
theorem ExplicitBranchTransverseChart.normalizationComplexProjection_fiber_card
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (a : V → toricComplexPoints)
    (ha : IsOpenEmbedding a)
    (hA : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ toricProjectiveEmbedding ℂ =
      complexProjectiveSchemePoint ToricHomogeneousIndex (a z).val) (z : C.complexBaseDomain) :
    Nat.card {q : normalizationComplexPoints // normalizationComplexProjection q = a z.val} =
      3 ^ Nat.card {j : Fin 3 // MvPolynomial.aeval z.val
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) ≠ 0} := by
  obtain ⟨E, hE, hComm, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart a ha hA
  letI := C.ground
  let d := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  let ρ (j : Fin 3) := s j / d
  have hd : d ≠ 0 := denominator_nonzero C z
  let S := {q : C.complexPolynomialSolutions // q.val.1 = z.val}
  let T := {q : normalizationComplexPoints // normalizationComplexProjection q = a z.val}
  have hBase (q : S) : normalizationComplexProjection (E q.val) = a z.val := by
    rw [hComm, q.property]
  let f (q : S) : T := ⟨E q.val, hBase q⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r h
      exact Subtype.ext (hE.injective (congrArg Subtype.val h))
    · intro q
      have hIn : q.val ∈ range E := by
        rw [hRange]
        exact ⟨z.val, z.property, q.property.symm⟩
      obtain ⟨t, ht⟩ := hIn
      have hZ : t.val.1 = z.val := ha.injective (by
        rw [← hComm, ht, q.property])
      exact ⟨⟨t, hZ⟩, Subtype.ext ht⟩
  let U := {u : V // ∀ j, u j ^ 3 = ρ j}
  have hRoots (q : S) : ∀ j, q.val.val.2 j ^ 3 = ρ j := by
    intro j
    have h := q.val.property.2.2 j
    change q.val.val.2 j ^ 3 = MvPolynomial.aeval q.val.val.1
      (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) / MvPolynomial.aeval q.val.val.1
      (hBranchPolynomialSection ℂ i (C.perm 3)) at h
    rwa [q.property] at h
  let F : S ≃ U :=
    { toFun := fun q => ⟨q.val.val.2, hRoots q⟩
      invFun := fun u => ⟨⟨(z.val, u.val), z.property, hd, u.property⟩, rfl⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext q.property.symm rfl))
      right_inv := fun _ => rfl }
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let H := (Equiv.ofBijective f hf).symm.trans (F.trans ((cubicRootPointEquiv ρ).symm.trans
    (cubicRootFiberPointEquiv ρ hξ)))
  have hNumerator (j : Fin 3) : ρ j ≠ 0 ↔ s j ≠ 0 := by
    constructor
    · intro hr hs
      apply hr
      change s j / d = 0
      rw [hs, zero_div]
    · intro hs
      exact div_ne_zero hs hd
  let J : {j : Fin 3 // ρ j ≠ 0} ≃ {j : Fin 3 // s j ≠ 0} :=
    { toFun := fun j => ⟨j.val, (hNumerator j.val).mp j.property⟩
      invFun := fun j => ⟨j.val, (hNumerator j.val).mpr j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card T = 3 ^ Nat.card {j : Fin 3 // s j ≠ 0}
  rw [Nat.card_congr H, Nat.card_fun, Nat.card_fin, Nat.card_congr J]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every branch stratum the fiber cardinality is determined by the
number of branch divisors avoided by the base point. -/
theorem normalizationComplexProjection_fiber_card_eq_branch_count (y : toricComplexPoints) :
    Nat.card {q : normalizationComplexPoints // normalizationComplexProjection q = y} =
      3 ^ (Nat.card {b : Fin 4 // y ∉ toricComplexBranchDivisor b} - 1) := by
  obtain ⟨i, C, a, z, ha, rfl, hA⟩ := toricComplexPoint_has_transverseChart y
  let J := {j : Fin 3 // MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) ≠ 0}
  let N := {b : Fin 4 // a z.val ∉ toricComplexBranchDivisor b}
  have hNumerator (j : Fin 3) : MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) ≠ 0 ↔
      a z.val ∉ toricComplexBranchDivisor (C.perm j.castSucc) :=
    not_congr (toricComplexBranchDivisor_chart i a hA _ z.val).symm
  have hDenom : a z.val ∉ toricComplexBranchDivisor (C.perm 3) :=
    fun h => denominator_nonzero C z ((toricComplexBranchDivisor_chart i a hA _ z.val).mp h)
  let e : Option J → N
    | none => ⟨C.perm 3, hDenom⟩
    | some j => ⟨C.perm j.val.castSucc, (hNumerator j.val).mp j.property⟩
  have hE : Function.Bijective e := by
    constructor
    · intro x y he
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j => exact False.elim (Fin.castSucc_ne_last j.val (C.perm.injective (congrArg Subtype.val he).symm))
      | some j =>
        cases y with
        | none => exact False.elim (Fin.castSucc_ne_last j.val (C.perm.injective (congrArg Subtype.val he)))
        | some k =>
          have h := C.perm.injective (congrArg Subtype.val he)
          exact congrArg Option.some (Subtype.ext (Fin.castSucc_injective 3 h))
    · intro b
      by_cases h : b.val = C.perm 3
      · exact ⟨none, Subtype.ext h.symm⟩
      · have hi : C.perm.symm b.val ≠ Fin.last 3 := fun h' =>
          h ((C.perm.apply_symm_apply b.val).symm.trans (congrArg C.perm h'))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hi
        have hB : C.perm j.castSucc = b.val := (congrArg C.perm hj).trans (C.perm.apply_symm_apply b.val)
        have hNZ : a z.val ∉ toricComplexBranchDivisor (C.perm j.castSucc) := by
          rw [hB]
          exact b.property
        exact ⟨some ⟨j, (hNumerator j).mpr hNZ⟩, Subtype.ext hB⟩
  have hCount : Nat.card N = Nat.card J + 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective e hE), Nat.card_eq_fintype_card,
      Fintype.card_option, ← Nat.card_eq_fintype_card]
  rw [C.normalizationComplexProjection_fiber_card a ha hA z]
  change 3 ^ Nat.card J = 3 ^ (Nat.card N - 1)
  rw [hCount, Nat.add_sub_cancel]

/-- Over a point avoiding the four branch divisors, the ordinary
covering has 27 points in its fiber. -/
theorem normalizationComplexProjection_fiber_card_eq_twentySeven
    (y : toricComplexPoints) (hy : y ∈ toricComplexBranchComplement) :
    Nat.card {q : normalizationComplexPoints // normalizationComplexProjection q = y} = 27 := by
  obtain ⟨i, C, a, z, ha, rfl, hA⟩ := toricComplexPoint_has_transverseChart y
  have hNZ := (toricComplexBranchComplement_chart i a hA z.val).mp hy
  let J := {j : Fin 3 // MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) ≠ 0}
  let e : J ≃ Fin 3 :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, hNZ (C.perm j.castSucc)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [C.normalizationComplexProjection_fiber_card a ha hA z]
  change 3 ^ Nat.card J = 27
  rw [Nat.card_congr e, Nat.card_fin]
  decide

end

end Uniruledness.AbelianCover
