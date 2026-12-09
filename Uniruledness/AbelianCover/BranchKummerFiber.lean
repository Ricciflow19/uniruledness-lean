import Uniruledness.AbelianCover.BranchAlgebraFiber
import Uniruledness.AbelianCover.KummerField

/-!
# Identifying the generic character algebra with the Kummer splitting field
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [Field K] [CharZero K]

/-- The degree-27 splitting field of the branch ratios is the generic fiber of
the character algebra built from the corresponding sections. -/
noncomputable def branchAlgebraKummerFiberEquiv (s : Fin 4 → K) (hs : s 3 ≠ 0)
    (f : Fin 3 → K) (hf : ∀ i, f i ≠ 0) (hRatio : ∀ i, f i * s 3 = s i.castSucc)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (hDim : Module.finrank K (KummerField f) = 27) :
    BranchAlgebra s ≃ₐ[K] KummerField f := by
  let h := exists_kummerField_radicals f hζ hf
  let t := Classical.choose h
  have ht := Classical.choose_spec h
  have hCube (i : Fin 3) :
      t i ^ 3 * algebraMap K (KummerField f) (s 3) =
        algebraMap K (KummerField f) (s i.castSucc) := by
    rw [ht.1 i, ← map_mul, hRatio i]
  exact branchAlgebraGenericFiberEquiv K (KummerField f) s hs t hCube ht.2 hDim

end Uniruledness.AbelianCover
