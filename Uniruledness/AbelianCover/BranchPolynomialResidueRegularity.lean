import Uniruledness.AbelianCover.ExplicitBranchReducedCharts

/-!
# Affine divisibility consequences of the explicit branch transversality
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance branchResidueBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private theorem polynomialResidueField_charZero (M : Ideal (MvPolynomial (Fin 3) K)) [M.IsMaximal] :
    CharZero (MvPolynomial (Fin 3) K ⧸ M) := by
  letI := Ideal.Quotient.field M
  let f := (Ideal.Quotient.mk M).comp MvPolynomial.C
  exact ⟨fun m n h => Nat.cast_injective (R := K) (f.injective (by simpa only [map_natCast] using h))⟩

private theorem branchDifferentialAt_mul_of_zero {F : Type u} [Field F] (f : MvPolynomial (Fin 3) K →+* F)
    (d q : MvPolynomial (Fin 3) K) (hd : f d = 0) :
    branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) (d * q) =
      f q • branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) d := by
  funext j
  change f ((mvPolynomialBasis K (Fin 3)).repr (D K _ (d * q)) j) =
    f q * f ((mvPolynomialBasis K (Fin 3)).repr (D K _ d) j)
  rw [mvPolynomialBasis_repr_apply, mvPolynomialBasis_repr_apply, MvPolynomial.pderiv_mul]
  simp [hd, mul_comm]

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Distinct explicit branch equations have no common nonunit factor in
any maximal polynomial chart. Such a factor would make the two branch
differentials proportional in a residue field. -/
theorem hBranchPolynomialSections_isRelPrime (i : MaximalChart) {b c : Fin 4} (hbc : b ≠ c) :
    IsRelPrime (hBranchPolynomialSection K i b) (hBranchPolynomialSection K i c) := by
  intro d hb hc
  by_contra hn
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {d}
  have hI : I ≠ ⊤ := fun h => hn (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : M.IsMaximal := hM
  let F := MvPolynomial (Fin 3) K ⧸ M
  letI : Field F := Ideal.Quotient.field M
  letI : CharZero F := polynomialResidueField_charZero K M
  let f : MvPolynomial (Fin 3) K →+* F := Ideal.Quotient.mk M
  have hf : f d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (by simp)))
  obtain ⟨p, hp⟩ := hb
  obtain ⟨q, hq⟩ := hc
  have hb₀ : f (hBranchPolynomialSection K i b) = 0 := by rw [hp, map_mul, hf, zero_mul]
  have hc₀ : f (hBranchPolynomialSection K i c) = 0 := by rw [hq, map_mul, hf, zero_mul]
  let T := {k : Fin 4 // f (hBranchPolynomialSection K i k) = 0}
  let j : T := ⟨b, hb₀⟩
  let k : T := ⟨c, hc₀⟩
  let w (z : T) := branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) (hBranchPolynomialSection K i z.val)
  have hInd : LinearIndependent F w := hBranchPolynomialSections_differentials K f i
  have hP : w j = f p • branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) d :=
    (congrArg (branchDifferentialAt f (mvPolynomialBasis K (Fin 3))) hp).trans
      (branchDifferentialAt_mul_of_zero K f d p hf)
  have hQ : w k = f q • branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) d :=
    (congrArg (branchDifferentialAt f (mvPolynomialBasis K (Fin 3))) hq).trans
      (branchDifferentialAt_mul_of_zero K f d q hf)
  have hq₀ : f q ≠ 0 := fun h => hInd.ne_zero k (by rw [hQ, h, zero_smul])
  have hjk : j ∉ ({k} : Set T) := fun h => hbc (congrArg Subtype.val (Set.mem_singleton_iff.mp h))
  apply hInd.notMem_span_image hjk
  rw [Set.image_singleton, Submodule.mem_span_singleton]
  refine ⟨f p / f q, ?_⟩
  rw [hP, hQ, smul_smul, div_mul_cancel₀ _ hq₀]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A branch equation and its three derivatives generate the unit ideal
in its polynomial chart. -/
theorem hBranchPolynomialSection_gradientIdeal_top (i : MaximalChart) (b : Fin 4) :
    Ideal.span (insert (hBranchPolynomialSection K i b)
      (Set.range (fun j : Fin 3 => MvPolynomial.pderiv j (hBranchPolynomialSection K i b)))) = ⊤ := by
  let s := hBranchPolynomialSection K i b
  let I := Ideal.span (insert s (Set.range fun j : Fin 3 => MvPolynomial.pderiv j s))
  by_contra hI
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : M.IsMaximal := hM
  let F := MvPolynomial (Fin 3) K ⧸ M
  letI : Field F := Ideal.Quotient.field M
  letI : CharZero F := polynomialResidueField_charZero K M
  let f : MvPolynomial (Fin 3) K →+* F := Ideal.Quotient.mk M
  have hS : f s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (by simp)))
  have hD : branchDifferentialAt f (mvPolynomialBasis K (Fin 3)) s = 0 := by
    funext j
    change f ((mvPolynomialBasis K (Fin 3)).repr (D K _ s) j) = 0
    rw [mvPolynomialBasis_repr_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))))
  let z : {k : Fin 4 // f (hBranchPolynomialSection K i k) = 0} := ⟨b, hS⟩
  exact (hBranchPolynomialSections_differentials K f i).ne_zero z hD

end Uniruledness.AbelianCover
