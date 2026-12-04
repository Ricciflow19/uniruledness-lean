import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Ring.Int
import Uniruledness.AppendixA.CartierTransitions

/-!
# Units on the face charts

Over a domain every unit of a face ring is a coefficient unit times a
character that vanishes on the rays of the face.
-/

namespace Uniruledness.AppendixA

section MonoidAlgebra

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommMonoid M] [TwoUniqueSums M]

/-- A monoid-algebra product equal to one has only one pair of supported exponents. -/
theorem support_card_mul_le_one_of_mul_eq_one {f g : AddMonoidAlgebra R M} (h : f * g = 1) :
    f.coeff.support.card * g.coeff.support.card ≤ 1 := by
  classical
  by_contra! hcard
  obtain ⟨p, hp, q, hq, hne, hpu, hqu⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hcard
  have exponent_zero (ab : M × M) (hab : ab ∈ f.coeff.support ×ˢ g.coeff.support)
      (hu : UniqueAdd f.coeff.support g.coeff.support ab.1 ab.2) : ab.1 + ab.2 = 0 := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hn : (f * g).coeff (ab.1 + ab.2) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    have hm := Finsupp.mem_support_iff.mpr hn
    simpa [h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] using hm
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
  have he := hpu ha hb ((exponent_zero q hq hqu).trans (exponent_zero p hp hpu).symm)
  exact hne (Prod.ext he.1 he.2).symm

theorem support_card_eq_one_of_mul_eq_one {f g : AddMonoidAlgebra R M} (h : f * g = 1) :
    f.coeff.support.card = 1 := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have hg : g ≠ 0 := by rintro rfl; simp at h
  have hf' : 0 < f.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (fun he => hf (AddMonoidAlgebra.coeff_injective he)))
  have hg' : 0 < g.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (fun he => hg (AddMonoidAlgebra.coeff_injective he)))
  apply le_antisymm _ (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hf'))
  have hc : f.coeff.support.card ≤ f.coeff.support.card * g.coeff.support.card := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left f.coeff.support.card hg'
  exact hc.trans (support_card_mul_le_one_of_mul_eq_one h)

omit [IsDomain R] [AddCommMonoid M] [TwoUniqueSums M] in
theorem eq_single_of_support_card_eq_one {f : AddMonoidAlgebra R M} (h : f.coeff.support.card = 1) :
    ∃ m : M, f = AddMonoidAlgebra.single m (f.coeff m) := by
  classical
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h
  refine ⟨m, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)⟩
  change f.coeff n = (Finsupp.single m (f.coeff m)) n
  by_cases he : n = m
  · subst n
    simp
  · have hn : n ∉ f.coeff.support := by simp [hm, he]
    simp [Finsupp.notMem_support_iff.mp hn, he]

theorem monoidAlgebra_unit_monomial (u : (AddMonoidAlgebra R M)ˣ) :
    ∃ (m n : M) (c : Rˣ), m + n = 0 ∧ (u : AddMonoidAlgebra R M) = AddMonoidAlgebra.single m (c : R) := by
  have h : (u : AddMonoidAlgebra R M) * (↑u⁻¹ : AddMonoidAlgebra R M) = 1 := u.val_inv
  obtain ⟨m, hm⟩ := eq_single_of_support_card_eq_one (support_card_eq_one_of_mul_eq_one h)
  have h' : (↑u⁻¹ : AddMonoidAlgebra R M) * (u : AddMonoidAlgebra R M) = 1 := u.inv_val
  obtain ⟨n, hn⟩ := eq_single_of_support_card_eq_one (support_card_eq_one_of_mul_eq_one h')
  have hmul := h
  rw [hm, hn, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def] at hmul
  have he := (AddMonoidAlgebra.single_inj.mp hmul).resolve_right (fun hz => one_ne_zero hz.2)
  exact ⟨m, n, ⟨_, _, he.2, by rw [mul_comm]; exact he.2⟩, he.1, hm⟩

end MonoidAlgebra

universe u

variable (R : Type u) [CommRing R] {s t : Finset (Fin 6)}

instance (s : Finset (Fin 6)) : TwoUniqueSums (characterMonoid s) :=
  TwoUniqueSums.of_injective_addHom (characterMonoid s).subtype.toAddHom Subtype.val_injective inferInstance

theorem chartRing_isDomain [IsDomain R] (s : Finset (Fin 6)) : IsDomain (ChartRing R s) := inferInstance

/-- Exponent and scalar of a unit of the face ring. -/
structure ChartUnitData (s : Finset (Fin 6)) where
  scalar : Rˣ
  exponent : Character
  vanishes : ∀ a ∈ s, rayPairing a exponent = 0

theorem ChartUnitData.ext {p q : ChartUnitData R s} (hs : p.scalar = q.scalar)
    (he : p.exponent = q.exponent) : p = q := by
  rcases p with ⟨a, m, hm⟩
  rcases q with ⟨b, n, hn⟩
  change a = b at hs
  change m = n at he
  subst b
  subst n
  rfl

/-- The unit built from a coefficient and a zero-weight character. -/
noncomputable def chartMonomialUnit (p : ChartUnitData R s) : (ChartRing R s)ˣ :=
  Units.map (AddMonoidAlgebra.singleZeroRingHom : R →+* ChartRing R s).toMonoidHom p.scalar *
    characterUnit R p.exponent p.vanishes

theorem chartMonomialUnit_val (p : ChartUnitData R s) :
    (chartMonomialUnit R p : ChartRing R s) =
      AddMonoidAlgebra.single ⟨p.exponent, fun a ha => le_of_eq (p.vanishes a ha).symm⟩ (p.scalar : R) := by
  change AddMonoidAlgebra.single (0 : characterMonoid s) (p.scalar : R) *
    (characterUnit R p.exponent p.vanishes : ChartRing R s) = _
  rw [characterUnit_val, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem chartMonomialUnit_surjective [IsDomain R] :
    Function.Surjective (chartMonomialUnit R (s := s)) := by
  intro z
  obtain ⟨m, n, c, hmn, hz⟩ := monoidAlgebra_unit_monomial z
  have he : (m : Character) + (n : Character) = 0 := congrArg Subtype.val hmn
  have hm : ∀ a ∈ s, rayPairing a m = 0 := by
    intro a ha
    have h := congrArg (rayPairing a) he
    rw [map_add, map_zero] at h
    have h₁ := m.property a ha
    have h₂ := n.property a ha
    omega
  refine ⟨⟨c, m, hm⟩, Units.ext ?_⟩
  rw [chartMonomialUnit_val, hz]

theorem chartMonomialUnit_injective [IsDomain R] :
    Function.Injective (chartMonomialUnit R (s := s)) := by
  intro ⟨a, m, hm⟩ ⟨b, n, hn⟩ h
  have he := congrArg (fun u : (ChartRing R s)ˣ => (u : ChartRing R s)) h
  rw [chartMonomialUnit_val, chartMonomialUnit_val] at he
  obtain ⟨he₁, he₂⟩ := (AddMonoidAlgebra.single_inj.mp he).resolve_right (fun h0 => a.ne_zero h0.1)
  have hab : a = b := Units.ext he₂
  have hmn : m = n := congrArg Subtype.val he₁
  subst b
  subst n
  rfl

/-- The unique scalar and exponent of any face unit. -/
noncomputable def chartUnitEquiv [IsDomain R] : ChartUnitData R s ≃ (ChartRing R s)ˣ :=
  Equiv.ofBijective (chartMonomialUnit R) ⟨chartMonomialUnit_injective R, chartMonomialUnit_surjective R⟩

noncomputable def chartUnitExponent [IsDomain R] (z : (ChartRing R s)ˣ) : Character :=
  ((chartUnitEquiv R).symm z).exponent

noncomputable def chartUnitScalar [IsDomain R] (z : (ChartRing R s)ˣ) : Rˣ :=
  ((chartUnitEquiv R).symm z).scalar

theorem chartUnitExponent_vanishes [IsDomain R] (z : (ChartRing R s)ˣ) :
    ∀ a ∈ s, rayPairing a (chartUnitExponent R z) = 0 :=
  ((chartUnitEquiv R).symm z).vanishes

@[simp] theorem chartUnitExponent_monomial [IsDomain R] (p : ChartUnitData R s) :
    chartUnitExponent R (chartMonomialUnit R p) = p.exponent :=
  congrArg ChartUnitData.exponent ((chartUnitEquiv R).symm_apply_apply p)

@[simp] theorem chartUnitScalar_monomial [IsDomain R] (p : ChartUnitData R s) :
    chartUnitScalar R (chartMonomialUnit R p) = p.scalar :=
  congrArg ChartUnitData.scalar ((chartUnitEquiv R).symm_apply_apply p)

theorem chartMonomialUnit_reconstruct [IsDomain R] (z : (ChartRing R s)ˣ) :
    chartMonomialUnit R ⟨chartUnitScalar R z, chartUnitExponent R z, chartUnitExponent_vanishes R z⟩ = z :=
  (chartUnitEquiv R).apply_symm_apply z

theorem chartMonomialUnit_mul (p q : ChartUnitData R s) :
    chartMonomialUnit R p * chartMonomialUnit R q =
      chartMonomialUnit R ⟨p.scalar * q.scalar, p.exponent + q.exponent,
        fun a ha => by simp [p.vanishes a ha, q.vanishes a ha]⟩ := by
  apply Units.ext
  simp only [Units.val_mul, chartMonomialUnit_val, AddMonoidAlgebra.single_mul_single]
  rfl

theorem chartMonomialUnit_restrict (h : t ⊆ s) (p : ChartUnitData R s) :
    Units.map (restrictChartRing R h).toMonoidHom (chartMonomialUnit R p) =
      chartMonomialUnit R ⟨p.scalar, p.exponent, fun a ha => p.vanishes a (h ha)⟩ := by
  apply Units.ext
  change restrictChartRing R h (chartMonomialUnit R p : ChartRing R s) = _
  rw [chartMonomialUnit_val, restrictChartRing_single, chartMonomialUnit_val]
  rfl

theorem chartMonomialUnit_one :
    chartMonomialUnit R (s := s) ⟨1, 0, by simp⟩ = 1 := by
  apply Units.ext
  rw [chartMonomialUnit_val]
  change AddMonoidAlgebra.single (0 : characterMonoid s) (1 : R) = (1 : ChartRing R s)
  exact AddMonoidAlgebra.one_def.symm

@[simp] theorem chartUnitExponent_one [IsDomain R] :
    chartUnitExponent R (1 : (ChartRing R s)ˣ) = 0 := by
  rw [← chartMonomialUnit_one R, chartUnitExponent_monomial]

@[simp] theorem chartUnitScalar_one [IsDomain R] :
    chartUnitScalar R (1 : (ChartRing R s)ˣ) = 1 := by
  rw [← chartMonomialUnit_one R, chartUnitScalar_monomial]

@[simp] theorem chartUnitExponent_mul [IsDomain R] (z w : (ChartRing R s)ˣ) :
    chartUnitExponent R (z * w) = chartUnitExponent R z + chartUnitExponent R w := by
  conv_lhs => rw [← chartMonomialUnit_reconstruct R z, ← chartMonomialUnit_reconstruct R w]
  rw [chartMonomialUnit_mul, chartUnitExponent_monomial]

@[simp] theorem chartUnitExponent_inv [IsDomain R] (z : (ChartRing R s)ˣ) :
    chartUnitExponent R z⁻¹ = -chartUnitExponent R z := by
  have h : chartUnitExponent R z⁻¹ + chartUnitExponent R z = 0 := by
    rw [← chartUnitExponent_mul, inv_mul_cancel, chartUnitExponent_one]
  calc
    _ = chartUnitExponent R z⁻¹ + chartUnitExponent R z + (-chartUnitExponent R z) := by simp
    _ = _ := by rw [h, zero_add]

@[simp] theorem chartUnitScalar_mul [IsDomain R] (z w : (ChartRing R s)ˣ) :
    chartUnitScalar R (z * w) = chartUnitScalar R z * chartUnitScalar R w := by
  conv_lhs => rw [← chartMonomialUnit_reconstruct R z, ← chartMonomialUnit_reconstruct R w]
  rw [chartMonomialUnit_mul, chartUnitScalar_monomial]

@[simp] theorem chartUnitExponent_restrict [IsDomain R] (h : t ⊆ s) (z : (ChartRing R s)ˣ) :
    chartUnitExponent R (Units.map (restrictChartRing R h).toMonoidHom z) = chartUnitExponent R z := by
  conv_lhs => rw [← chartMonomialUnit_reconstruct R z]
  rw [chartMonomialUnit_restrict, chartUnitExponent_monomial]

@[simp] theorem chartUnitScalar_restrict [IsDomain R] (h : t ⊆ s) (z : (ChartRing R s)ˣ) :
    chartUnitScalar R (Units.map (restrictChartRing R h).toMonoidHom z) = chartUnitScalar R z := by
  conv_lhs => rw [← chartMonomialUnit_reconstruct R z]
  rw [chartMonomialUnit_restrict, chartUnitScalar_monomial]

theorem chartMonomialUnit_scalar_one (p : Character) (hp : ∀ a ∈ s, rayPairing a p = 0) :
    chartMonomialUnit R ⟨1, p, hp⟩ = characterUnit R p hp := by
  unfold chartMonomialUnit
  rw [map_one, one_mul]

@[simp] theorem chartUnitExponent_characterUnit [IsDomain R] (p : Character)
    (hp : ∀ a ∈ s, rayPairing a p = 0) :
    chartUnitExponent R (characterUnit R p hp) = p := by
  rw [← chartMonomialUnit_scalar_one R, chartUnitExponent_monomial]

@[simp] theorem chartUnitScalar_characterUnit [IsDomain R] (p : Character)
    (hp : ∀ a ∈ s, rayPairing a p = 0) :
    chartUnitScalar R (characterUnit R p hp) = 1 := by
  rw [← chartMonomialUnit_scalar_one R, chartUnitScalar_monomial]

end Uniruledness.AppendixA
