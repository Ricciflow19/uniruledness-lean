import Uniruledness.AbelianCover.ToricPrimeDivisorSurface

/-!
# Codimension inside an actual prime divisor of the toric threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable {X : Scheme.{u}} (n : ℕ) (hDim : ∀ x : X, coheight x ≤ n)

include hDim in
theorem schemePoint_closed_of_coheight_max (x : X) (hx : coheight x = n) : IsClosed ({x} : Set X) := by
  have he : closure ({x} : Set X) = {x} := by
    apply le_antisymm ?_ subset_closure
    intro y hy
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    have hyx : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    have hlt : y < x := by
      refine ⟨hyx,fun hrev => hne ?_⟩
      exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm
        (Scheme.le_iff_specializes.mp hyx))
    have hle := coheight_add_one_le hlt
    rw [hx] at hle
    have hbad := hle.trans (hDim y)
    exact (not_le_of_gt (by norm_cast; omega : (n : ℕ∞) < (n : ℕ∞) + 1)) hbad
  rw [← he]
  exact isClosed_closure

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (y : toricScheme K) (hy : coheight y = 1)

private abbrev S := toricPrimeDivisorSurface K y hy

local instance primeDivisorIntegral : IsIntegral (S K y hy).toScheme := (S K y hy).integral
local instance primeDivisorNoetherian : IsNoetherian (S K y hy).toScheme := (S K y hy).noetherian
local instance primeDivisorClosed : IsClosedImmersion (S K y hy).inclusion := (S K y hy).closedImmersion

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A point of an actual prime-divisor surface is codimension one
on the surface precisely when its ambient codimension is two. -/
theorem toricPrimeDivisorSurface_codimOne_iff (z : (S K y hy).toScheme) :
    coheight z = 1 ↔ coheight ((S K y hy).inclusion z) = 2 := by
  let D := S K y hy
  let c := D.inclusion
  let t := c z
  have hGeneric : c (genericPoint D.toScheme) = y := toricPrimeDivisorSurface_generic K y hy
  constructor
  · intro hz
    have hNe := D.codimOne_not_generic K z hz
    have hSp : y ⤳ t := by
      rw [← hGeneric]
      exact ((genericPoint_spec D.toScheme).specializes (Set.mem_univ z)).map c.continuous
    have hlt : t < y := by
      refine ⟨Scheme.le_iff_specializes.mpr hSp,fun hr => hNe ?_⟩
      apply c.isClosedEmbedding.injective
      exact (inseparable_iff_eq.mp (hSp.antisymm (Scheme.le_iff_specializes.mp hr))).symm.trans hGeneric.symm
    have hLo := coheight_add_one_le hlt
    rw [hy] at hLo
    have hHi := toricPoint_coheight_le_three K t
    have hNot : coheight t ≠ 3 := by
      intro he
      have htClosed := schemePoint_closed_of_coheight_max 3 (toricPoint_coheight_le_three K) t he
      have hSet : c ⁻¹' {t} = ({z} : Set D.toScheme) := by
        ext w
        exact c.isClosedEmbedding.injective.eq_iff
      exact D.codimOne_not_closed K z hz (hSet ▸ htClosed.preimage c.continuous)
    change coheight t = 2
    have hFin : coheight t ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hHi
    lift coheight t to ℕ using hFin with m
    norm_cast at hLo hHi hNot ⊢
    omega
  · intro ht
    change coheight t = 2 at ht
    have hNe : z ≠ genericPoint D.toScheme := by
      intro he
      have htEq : t = y := (congrArg c he).trans hGeneric
      rw [htEq,hy] at ht
      norm_num at ht
    have hzlt : z < genericPoint D.toScheme := by
      refine ⟨integralScheme_le_genericPoint D.toScheme z, fun hrev => hNe ?_⟩
      exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm
        (Scheme.le_iff_specializes.mp (integralScheme_le_genericPoint D.toScheme z)))
    have hzGeneric0 : coheight (genericPoint D.toScheme) = 0 :=
      coheight_eq_zero.mpr (fun w _ => integralScheme_le_genericPoint D.toScheme w)
    have hLo := coheight_add_one_le hzlt
    rw [hzGeneric0,zero_add] at hLo
    have hHi := D.coheight_le_two K z
    have hNot : coheight z ≠ 2 := by
      intro he
      have hzClosed := schemePoint_closed_of_coheight_max 2 (D.coheight_le_two K) z he
      have htClosed := c.isClosedMap {z} hzClosed
      rw [Set.image_singleton] at htClosed
      have hContra := toricPoint_closed_coheight_three K t htClosed
      rw [ht] at hContra
      norm_num at hContra
    have hFin : coheight z ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hHi
    lift coheight z to ℕ using hFin with m
    norm_cast at hLo hHi hNot ⊢
    omega

end

end Uniruledness.AbelianCover
