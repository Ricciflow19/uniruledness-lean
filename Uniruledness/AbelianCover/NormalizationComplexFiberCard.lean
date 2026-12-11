import Uniruledness.AbelianCover.CubicRootFiberPoints
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering

/-!
# Fibers of the ordinary complex covering
-/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a point avoiding the four branch divisors, the ordinary
covering has 27 points in its fiber. -/
theorem normalizationComplexProjection_fiber_card_eq_twentySeven
    (y : toricComplexPoints) (hy : y ∈ toricComplexBranchComplement) :
    Nat.card {q : normalizationComplexPoints // normalizationComplexProjection q = y} = 27 := by
  obtain ⟨i, C, a, z, ha, hz, hA⟩ := toricComplexPoint_has_transverseChart y
  obtain ⟨E, hE, hComm, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart a ha hA
  have hAvoid : a z.val ∈ toricComplexBranchComplement := hz.symm ▸ hy
  have hNZ := (toricComplexBranchComplement_chart i a hA z.val).mp hAvoid
  let d := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm 3))
  let ρ (j : Fin 3) := MvPolynomial.aeval z.val (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) / d
  have hr (j : Fin 3) : ρ j ≠ 0 := div_ne_zero (hNZ _) (hNZ _)
  let S := {q : C.complexPolynomialSolutions // q.val.1 = z.val}
  let T := {q : normalizationComplexPoints // normalizationComplexProjection q = y}
  have hBase (q : S) : normalizationComplexProjection (E q.val) = y := by
    rw [hComm, q.property, hz]
  let f (q : S) : T := ⟨E q.val, hBase q⟩
  have hf : Function.Bijective f := by
    constructor
    · intro q r h
      exact Subtype.ext (hE.injective (congrArg Subtype.val h))
    · intro q
      have hIn : q.val ∈ range E := by
        rw [hRange]
        exact ⟨z.val, z.property, hz.trans q.property.symm⟩
      obtain ⟨t, ht⟩ := hIn
      have hZ : t.val.1 = z.val := ha.injective (by
        rw [← hComm, ht, q.property, hz])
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
      invFun := fun u => ⟨⟨(z.val, u.val), z.property, hNZ (C.perm 3), u.property⟩, rfl⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext q.property.symm rfl))
      right_inv := fun _ => rfl }
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let H := (Equiv.ofBijective f hf).symm.trans (F.trans ((cubicRootPointEquiv ρ).symm.trans
    (cubicRootFiberPointEquiv ρ hξ)))
  let J : {j : Fin 3 // ρ j ≠ 0} ≃ Fin 3 :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, hr j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card T = 27
  rw [Nat.card_congr H, Nat.card_fun, Nat.card_fin, Nat.card_congr J, Nat.card_fin]
  decide

end

end Uniruledness.AbelianCover
