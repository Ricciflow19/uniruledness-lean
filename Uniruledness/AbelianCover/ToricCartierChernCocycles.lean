import Uniruledness.AbelianCover.ToricRegularCotangentCechHOne

/-!
# Cartier first Chern cocycles in the ordinary toric cotangent complex
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

/-- The regular logarithmic differential of a unit. -/
def unitDLog {A : Type*} [CommRing A] [Algebra K A] (u : Aˣ) : Ω[A⁄K] :=
  (↑u⁻¹ : A) • D K A (u : A)

@[simp]
theorem unitDLog_one {A : Type*} [CommRing A] [Algebra K A] :
    unitDLog K (1 : Aˣ) = 0 := by
  simp [unitDLog]

set_option backward.isDefEq.respectTransparency false in
theorem unitDLog_mul {A : Type*} [CommRing A] [Algebra K A] (u v : Aˣ) :
    unitDLog K (u * v) = unitDLog K u + unitDLog K v := by
  have hU : (↑(u * v)⁻¹ : A) * (u : A) = (↑v⁻¹ : A) := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hV : (↑(u * v)⁻¹ : A) * (v : A) = (↑u⁻¹ : A) := by
    rw [mul_comm u v, ← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [unitDLog, Units.val_mul, Derivation.leibniz, smul_add, smul_smul, smul_smul, hU, hV]
  exact add_comm _ _

@[simp]
theorem cotangentOfAlgHom_unitDLog {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (u : Aˣ) :
    cotangentOfAlgHom f (unitDLog K u) = unitDLog K (Units.map f.toMonoidHom u) := by
  rw [unitDLog, cotangentOfAlgHom_smul, cotangentOfAlgHom_D]
  rfl

private theorem commonRays_chart_subset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ hx => mem_cechCommonRays.mp hx i hi

private theorem commonRays_restrict_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J := fun _ hx =>
  mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp hx i (h hi))

private theorem cechChangeFrame_untwisted (T : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ T) (hj : j ∈ T) : cechChangeFrame K 0 T i j hi hj = 1 := by
  have h (v : MaximalChart) : divisorLocalCharacter (0 : InvariantDivisor) v = 0 :=
    divisorLocalCharacter_eq_of_zero_on_chart _ v (fun _ _ => rfl)
  unfold cechChangeFrame divisorTransition
  exact characterUnit_eq_one_of_zero K _ (by rw [h, h, sub_self]) _

private theorem dLogCechFrame_restrict (d : InvariantDivisor) {J T : Finset MaximalChart}
    (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J) :
    toricRegularCotangentRes K h (unitDLog K (cechChangeFrame K d J i j hi hj)) =
      unitDLog K (cechChangeFrame K d T i j (h hi) (h hj)) := by
  rw [toricRegularCotangentRes, cotangentOfAlgHom_unitDLog]
  exact congrArg (unitDLog K) (divisorTransition_restrict K d (commonRays_restrict_subset h)
    (commonRays_chart_subset hi) (commonRays_chart_subset hj))

/-- The untwisted cotangent Čech cochain obtained by taking the
logarithmic differential of a Cartier divisor's transition units. -/
def toricCartierChernCochain (d : InvariantDivisor) : ToricCotangentCechOne K :=
  fun i j => unitDLog K (cechChangeFrame K d {i, j} i j (by simp) (by simp))

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricCartierChernCochain_closed (d : InvariantDivisor) :
    toricRegularCotangentCechDOne K 0 (toricCartierChernCochain K d) = 0 := by
  funext i j k
  let J : Finset MaximalChart := {i, j, k}
  have hi : i ∈ J := by simp [J]
  have hj : j ∈ J := by simp [J]
  have hk : k ∈ J := by simp [J]
  have hMul : cechChangeFrame K d J i j hi hj * cechChangeFrame K d J j k hj hk =
      cechChangeFrame K d J i k hi hk :=
    divisorTransition_cocycle K d (commonRays_chart_subset hi) (commonRays_chart_subset hj)
      (commonRays_chart_subset hk)
  have hSum := congrArg (unitDLog K) hMul
  rw [unitDLog_mul] at hSum
  simp only [toricRegularCotangentCechDOne, LinearMap.coe_mk, AddHom.coe_mk,
    toricCartierChernCochain, dLogCechFrame_restrict, cechChangeFrame_untwisted, Units.val_one, one_smul]
  change unitDLog K (cechChangeFrame K d J j k hj hk) -
    unitDLog K (cechChangeFrame K d J i k hi hk) +
    unitDLog K (cechChangeFrame K d J i j hi hj) = 0
  rw [← hSum]
  abel

theorem toricCartierChernCochain_add (d e : InvariantDivisor) :
    toricCartierChernCochain K (d + e) = toricCartierChernCochain K d + toricCartierChernCochain K e := by
  funext i j
  simp only [toricCartierChernCochain, Pi.add_apply, cechChangeFrame, divisorTransition_add, unitDLog_mul]

theorem toricCartierChernCochain_principal (m : Character) :
    toricCartierChernCochain K (principalCharacterCoefficients m) = 0 := by
  funext i j
  unfold toricCartierChernCochain cechChangeFrame divisorTransition
  rw [characterUnit_eq_one_of_zero K _ (by rw [divisorLocalCharacter_principal, divisorLocalCharacter_principal, sub_self])]
  exact unitDLog_one K

/-- The class of the Cartier Chern cocycle in first ordinary cotangent Čech cohomology. -/
def toricCartierChernClass (d : InvariantDivisor) : ToricRegularCotangentCechHOne K 0 :=
  (toricRegularCotangentCechBoundary K 0).range.mkQ
    ⟨toricCartierChernCochain K d, toricCartierChernCochain_closed K d⟩

end

end Uniruledness.AbelianCover
