import Uniruledness.AbelianCover.RationalCotangentDeckBasis
import Mathlib.FieldTheory.Galois.Infinite

/-!
# A rational cotangent character is a base differential times its eigenfunction
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable {K F L : Type*} [CommRing K] [Field F] [Field L]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsGalois F L]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two eigenfunctions for the same character differ by a scalar in
the base field when the chosen eigenfunction is nonzero. -/
theorem galoisEigenfunction_iff_mul_base (w : Gal(L/F) → L) {y : L} (hy : y ≠ 0)
    (hY : ∀ σ, σ y = w σ * y) (x : L) :
    (∀ σ, σ x = w σ * x) ↔ ∃ r : F, x = algebraMap F L r * y := by
  constructor
  · intro hx
    have hFix (σ : Gal(L/F)) : σ (x / y) = x / y := by
      have hw : w σ ≠ 0 := by
        intro hz
        have h := hY σ
        rw [hz, zero_mul] at h
        exact hy (σ.injective (by simpa only [map_zero] using h))
      rw [map_div₀, hx, hY]
      apply (div_eq_div_iff (mul_ne_zero hw hy) hy).mpr
      ring
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x / y)).mpr hFix
    exact ⟨r, (div_eq_iff hy).mp hr.symm⟩
  · rintro ⟨r, rfl⟩ σ
    rw [map_mul, σ.commutes, hY]
    ring

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a separable field extension, a rational cotangent eigenspace is
obtained by multiplying the pulled-back base differentials by any fixed
nonzero eigenfunction of the same character. -/
theorem rationalCotangentEigen_iff_mul_base {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F Ω[F⁄K]) (w : Gal(L/F) → L) {y : L} (hy : y ≠ 0)
    (hY : ∀ σ, σ y = w σ * y) (x : Ω[L⁄K]) :
    (∀ σ, cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x = w σ • x) ↔
      ∃ u : Ω[F⁄K], x = y • KaehlerDifferential.map K K F L u := by
  let B := rationalCotangentBasis (L := L) b
  constructor
  · intro hx
    have hCoord (i : ι) (σ : Gal(L/F)) : σ (B.repr x i) = w σ * B.repr x i := by
      have h := congrArg (fun z : Ω[L⁄K] => B.repr z i) (hx σ)
      rw [rationalCotangentDeck_coordinates, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
      exact h
    choose v hv using fun i => (galoisEigenfunction_iff_mul_base w hy hY (B.repr x i)).mp (hCoord i)
    let u := ∑ i, v i • b i
    let g := KaehlerDifferential.map K K F L
    have hu : g u = ∑ i, algebraMap F L (v i) • B i := by
      rw [show u = ∑ i, v i • b i from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, show B i = g (b i) from rationalCotangentBasis_apply b i]
      exact (IsScalarTower.algebraMap_smul L (v i) (g (b i))).symm
    refine ⟨u, B.ext_elem (fun i => ?_)⟩
    rw [hu, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hEval := congrFun (Module.Basis.repr_sum_self B (fun j => algebraMap F L (v j))) i
    rw [hEval, hv i, mul_comm]
  · rintro ⟨u, rfl⟩ σ
    rw [cotangentOfAlgHom_smul, rationalCotangentDeck_fixes_base]
    change σ y • KaehlerDifferential.map K K F L u = _
    rw [hY, mul_smul]

end

end Uniruledness.AbelianCover
