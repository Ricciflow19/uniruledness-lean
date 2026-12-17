import Uniruledness.AbelianCover.CotangentAlgebraMaps
import Uniruledness.AbelianCover.MixedChartResidueDifferentials

/-!
# The rational expression of the mixed-chart residue generators
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

variable {K A L : Type*} [CommRing K] [CommRing A] [Field L] [CharZero L]
variable [Algebra K A] [Algebra K L]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After passing to a field, each mixed-chart character form is the
character monomial times the base differential divided by the active
cubic factor and, exactly for nonzero residue, the branch equation. -/
theorem mixedChartCharacterDifferential_rational (a r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = a i) (c : Fin 3 → Fin 3)
    (φ : CubicRootAlgebra a →ₐ[K] L)
    (hn : ∀ i ∈ J, φ (algebraMap A (CubicRootAlgebra a) (r i)) ≠ 0) (i : Fin 3) :
    let P := CubicRootAlgebra a
    let u := φ (algebraMap A P (r i))
    let b := (if i ∈ J then (3 : L) else 1) * (if i ∈ J ∧ c i ≠ 0 then u else 1)
    cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J c i) =
      φ (mixedChartCharacterMonomial a c) • (b⁻¹ • D K L u) := by
  let P := CubicRootAlgebra a
  let u := φ (algebraMap A P (r i))
  let b := (if i ∈ J then (3 : L) else 1) * (if i ∈ J ∧ c i ≠ 0 then u else 1)
  let v := (if i ∈ J then (3 : P) else 1) *
    (if i ∈ J ∧ c i ≠ 0 then algebraMap A P (r i) else 1)
  let x := cotangentOfAlgHom φ (mixedChartCharacterDifferential (K := K) a r J c i)
  let y := φ (mixedChartCharacterMonomial a c)
  have hb : b ≠ 0 := by
    apply mul_ne_zero
    · split <;> norm_num
    · split
      · rename_i hi
        exact hn i hi.1
      · exact one_ne_zero
  have hv : φ v = b := by
    have h3 : φ (3 : P) = (3 : L) := map_ofNat φ 3
    by_cases hi : i ∈ J <;> by_cases hc : c i = 0 <;> simp [v, b, u, hi, hc, h3]
  have hPull := congrArg (cotangentOfAlgHom φ) (mixedChartCharacterDifferential_mul (K := K) a r J hr c i)
  change cotangentOfAlgHom φ (v • mixedChartCharacterDifferential (K := K) a r J c i) =
    cotangentOfAlgHom φ (mixedChartCharacterMonomial a c • D K P (algebraMap A P (r i))) at hPull
  rw [cotangentOfAlgHom_smul, cotangentOfAlgHom_smul, cotangentOfAlgHom_D, hv] at hPull
  change x = y • (b⁻¹ • D K L u)
  calc
    _ = b⁻¹ • (b • x) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    _ = b⁻¹ • (y • D K L u) := by rw [show b • x = y • D K L u from hPull]
    _ = _ := smul_comm _ _ _

end

end Uniruledness.AbelianCover
