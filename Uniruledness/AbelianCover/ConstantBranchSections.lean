import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Uniruledness.AbelianCover.SplitBranchAlgebra

/-!
# Splitting for nonzero constant branch sections
-/

namespace Uniruledness.AbelianCover

variable {K R : Type*} [Field K] [IsAlgClosed K] [CommRing R] [IsNoetherianRing R] [Algebra K R]

/-- Over a chart where the four branch sections are nonzero field constants, the cover
is the disjoint union of the 27 sheets indexed by the triples of roots. -/
noncomputable def constantBranchAlgebraEquiv (s : Fin 4 → K) (hs : ∀ i, s i ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (algebraMap K R ∘ s) ≃ₐ[R] (CoverCharacter → R) := by
  let v (i : Fin 3) := s i.castSucc / s 3
  let hExists (i : Fin 3) := IsAlgClosed.exists_pow_nat_eq (v i) (by decide : 0 < (3 : ℕ))
  let a (i : Fin 3) : K := Classical.choose (hExists i)
  have ha (i : Fin 3) : a i ^ 3 = v i := Classical.choose_spec (hExists i)
  have ha₀ (i : Fin 3) : a i ≠ 0 := by
    intro h
    exact div_ne_zero (hs i.castSucc) (hs 3) ((ha i).symm.trans (by simp [h]))
  let u := Units.map (algebraMap K R).toMonoidHom (Units.mk0 (s 3) (hs 3))
  let t (i : Fin 3) (j : ZMod 3) := a i * ζ ^ j.val
  let root (i : Fin 3) (j : ZMod 3) := algebraMap K R (t i j)
  have hRoot (i : Fin 3) (j : ZMod 3) :
      root i j ^ 3 * (algebraMap K R ∘ s) 3 = (algebraMap K R ∘ s) i.castSucc := by
    have hPower : (ζ ^ j.val) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm j.val, pow_mul, hζ.pow_eq_one, one_pow]
    change (algebraMap K R (t i j)) ^ 3 * algebraMap K R (s 3) = algebraMap K R _
    rw [← map_pow, ← map_mul]
    change algebraMap K R ((a i * ζ ^ j.val) ^ 3 * s 3) = _
    rw [mul_pow, hPower, mul_one, ha]
    rw [show v i * s 3 = s i.castSucc from div_mul_cancel₀ _ (hs 3)]
  have hUnit (i : Fin 3) (j j' : ZMod 3) (hne : j ≠ j') :
      IsUnit (root i j - root i j') := by
    have hDistinct : t i j ≠ t i j' := by
      intro h
      have hh := hζ.pow_inj (ZMod.val_lt j) (ZMod.val_lt j')
        (mul_left_cancel₀ (ha₀ i) h)
      exact hne (by simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) hh)
    change IsUnit (algebraMap K R (t i j) - algebraMap K R (t i j'))
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hDistinct)).map (algebraMap K R)
  exact splitBranchAlgebraEquiv (algebraMap K R ∘ s) u rfl root hRoot hUnit

end Uniruledness.AbelianCover
