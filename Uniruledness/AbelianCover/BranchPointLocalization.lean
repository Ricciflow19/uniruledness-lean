import Uniruledness.AbelianCover.BranchDenominatorOpen
import Uniruledness.AbelianCover.BranchDifferentials

/-!
# Pass to a principal neighbourhood with a unit branch denominator
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {F : Type*} [Field F]

set_option maxHeartbeats 1800000 in
/-- At a field-valued point with independent active sections, one principal
localization makes all inactive sections units. The active differentials
remain independent in the transported differential basis. -/
theorem branchPoint_exists_unitDenominator (f : A →+* F)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (s : Fin 4 → A) (hCover : Ideal.span (Set.range s) = ⊤)
    (hInd : LinearIndependent F
      (fun i : {i : Fin 4 // f (s i) = 0} => branchDifferentialAt f b (s i.val))) :
    ∃ (c : A) (g : Localization.Away c →+* F) (π : Equiv.Perm (Fin 4))
      (v : (Localization.Away c)ˣ) (B : Finset (Fin 3)),
      let S := Localization.Away c
      let s' := algebraMap A S ∘ s ∘ π
      g.comp (algebraMap A S) = f ∧ s' 3 = (v : S) ∧
      (∀ i ∈ B, g (s' i.castSucc) = 0) ∧
      (∀ i ∉ B, IsUnit (s' i.castSucc)) ∧
      (letI : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway c
       LinearIndependent F (fun i : (B : Set (Fin 3)) =>
          branchDifferentialAt g (branchDifferentialBasis (S := S) b) (s' i.val.castSucc))) := by
  classical
  let p : PrimeSpectrum A := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  let c := branchNonvanishingProduct s p
  let S := Localization.Away c
  let _ : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway c
  have hc : f c ≠ 0 := branchNonvanishingProduct_notMem s p
  let g : S →+* F := IsLocalization.Away.lift c (isUnit_iff_ne_zero.mpr hc)
  have hg : g.comp (algebraMap A S) = f := IsLocalization.Away.lift_comp c _
  have hEval (q : A) : g (algebraMap A S q) = f q := DFunLike.congr_fun hg q
  obtain ⟨j, v, hj, hv⟩ := branchDenominator_on_nonvanishingOpen s p hCover
  let π := Equiv.swap (3 : Fin 4) j
  let s' := algebraMap A S ∘ s ∘ π
  let B : Finset (Fin 3) := Finset.univ.filter (fun i => f (s (π i.castSucc)) = 0)
  have hB (i : Fin 3) : i ∈ B ↔ f (s (π i.castSucc)) = 0 := by simp [B]
  let ρ (i : (B : Set (Fin 3))) : {j : Fin 4 // f (s j) = 0} :=
    ⟨π i.val.castSucc, (hB i.val).mp i.property⟩
  have hρ : Function.Injective ρ := by
    intro i j h
    exact Subtype.ext (Fin.castSucc_injective 3 (π.injective (congrArg Subtype.val h)))
  refine ⟨c, g, π, v, B, hg, ?_, ?_, ?_, ?_⟩
  · simpa [s', π] using hv
  · intro i hi
    exact (hEval (s (π i.castSucc))).trans ((hB i).mp hi)
  · intro i hi
    exact branchSection_isUnit_on_nonvanishingOpen s p (π i.castSucc) (fun h => hi ((hB i).mpr h))
  · have h := hInd.comp ρ hρ
    convert h using 1
    funext i
    exact (branchDifferentialAt_baseChange g b (s (π i.val.castSucc))).trans
      (congrArg (fun f' => branchDifferentialAt f' b (s (π i.val.castSucc))) hg)

end Uniruledness.AbelianCover
