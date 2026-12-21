import Uniruledness.AbelianCover.LocalPrincipalIntersection

/-!
# Finiteness of proper two-divisor intersections
-/

namespace Uniruledness.AbelianCover

open Order

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- If two scalars share no height-one prime, the quotient by both
has finite length in a Noetherian domain of dimension at most two. -/
theorem properPrincipalIntersection_length_ne_top
    (b a : R) (hb : b ≠ 0)
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal) :
    Module.length R (R ⧸ Ideal.span ({b,a} : Set R)) ≠ ⊤ := by
  let I := Ideal.span ({b,a} : Set R)
  let A := R ⧸ I
  let f := Ideal.Quotient.mk I
  have hZero : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.mpr (by
    intro q hq
    letI : q.IsPrime := hq
    let p := q.comap f
    letI : p.IsPrime := Ideal.IsPrime.comap f
    have hIp : I ≤ p := by
      have he : RingHom.ker f = I := Ideal.mk_ker
      calc
        I = RingHom.ker f := he.symm
        _ = Ideal.comap f ⊥ := RingHom.ker_eq_comap_bot f
        _ ≤ p := Ideal.comap_mono bot_le
    have hbMem : b ∈ p := hIp (Ideal.subset_span (by simp))
    have haMem : a ∈ p := hIp (Ideal.subset_span (by simp))
    have hNonzero : p ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hbMem))
    have hMax : p.IsMaximal := by
      rcases prime_height_one_or_isMaximal_of_dim_le_two hDim p hNonzero with hp | hm
      · let x : PrimeSpectrum R := ⟨p,inferInstance⟩
        have hx : x ∈ heightOnePrimesContaining b hb :=
          (mem_heightOnePrimesContaining b hb x).mpr ⟨hp,hbMem⟩
        exact (hAvoid x hx haMem).elim
      · exact hm
    letI : p.IsMaximal := hMax
    have hMap : p.map f = q := Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective q
    rw [← hMap]
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact hIp))
  letI : IsArtinianRing A := isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
    ⟨inferInstance,hZero⟩
  have h := Module.length_eq_of_surjective (R := A) (S := R) (M := A) Ideal.Quotient.mk_surjective
  rw [h]
  exact Module.length_ne_top

/-- In dimension at most two, local principal intersection symmetry
only needs the absence of common height-one prime components. -/
theorem localPrincipalIntersection_comm_of_proper
    (b a : R) (hb : b ≠ 0) (ha : a ≠ 0)
    (hDim : ringKrullDim R ≤ (2 : WithBot ℕ∞))
    (hAvoid : ∀ p ∈ heightOnePrimesContaining b hb, a ∉ p.asIdeal) :
    localPrincipalIntersection b a hb = localPrincipalIntersection a b ha :=
  localPrincipalIntersection_comm b a hb ha hDim
    (properPrincipalIntersection_length_ne_top b a hb hDim hAvoid) hAvoid

end

end Uniruledness.AbelianCover
