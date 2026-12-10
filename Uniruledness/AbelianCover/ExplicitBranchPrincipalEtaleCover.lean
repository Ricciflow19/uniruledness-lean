import Uniruledness.AbelianCover.BranchPrincipalEtaleRefinement
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth

/-!
# A principal cover by mixed branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

/-- Denominators of principal localizations admitting mixed branch coordinates
for the four equations of the explicit cover. -/
def hBranchPrincipalEtaleDenominators (i : MaximalChart) : Set (MvPolynomial (Fin 3) K) :=
  {q | q ≠ 0 ∧ ∃ (c : MvPolynomial (Fin 3) K) (d : Localization.Away c),
    let S := Localization.Away c
    let T := Localization.Away d
    let p := (algebraMap S T).comp (algebraMap (MvPolynomial (Fin 3) K) S)
    IsLocalization.Away q T ∧
      ∃ (π : Equiv.Perm (Fin 4)) (v : Tˣ) (J : Finset (Fin 3)) (r : Fin 3 → T),
        let s := p ∘ hBranchPolynomialSection K i
        s (π 3) = (v : T) ∧
        (∀ j ∈ J, r j = branchLocalRatio (s ∘ π) v j) ∧
        (∀ j ∉ J, IsUnit (branchLocalRatio (s ∘ π) v j)) ∧
        Etale (cubeChartCoordinateMap K T r)}

local instance principalEtaleBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The principal opens carrying these mixed coordinates cover the
entire maximal polynomial chart. -/
theorem hBranchPrincipalEtaleDenominators_span_top (i : MaximalChart) :
    Ideal.span (hBranchPrincipalEtaleDenominators K i) = ⊤ := by
  by_contra hProper
  obtain ⟨M, hM, hLe⟩ := Ideal.exists_le_maximal _ hProper
  letI : M.IsMaximal := hM
  let A := MvPolynomial (Fin 3) K
  let F := A ⧸ M
  letI : Field F := Ideal.Quotient.field M
  let f : A →+* F := Ideal.Quotient.mk M
  let f₀ : K →+* F := f.comp (algebraMap K A)
  letI : CharZero F := ⟨fun m n h =>
    Nat.cast_injective (R := K) (f₀.injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨c, d, q, hLoc, hq, hCoords⟩ :=
    branchPoint_exists_principalEtaleRefinement K A f
      (mvPolynomialBasis K (Fin 3)) MvPolynomial.X (mvPolynomialBasis_apply K (Fin 3))
      (hBranchPolynomialSection K i) (hBranchPolynomialSections_span_eq_top K i)
      (hBranchPolynomialSections_differentials K f i)
  have hq₀ : q ≠ 0 := fun e => hq (by rw [e, map_zero])
  have hMem : q ∈ hBranchPrincipalEtaleDenominators K i := ⟨hq₀, c, d, hLoc, hCoords⟩
  exact hq (Ideal.Quotient.eq_zero_iff_mem.mpr (hLe (Ideal.subset_span hMem)))

end

end Uniruledness.AbelianCover
