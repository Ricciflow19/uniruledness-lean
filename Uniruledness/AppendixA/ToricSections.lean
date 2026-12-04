import Uniruledness.AppendixA.CartierTransitions

/-!
# Sections in the toric Cartier frames

A section is a family of regular functions in the eight local frames,
related by the transition units on the overlaps. The common Laurent
expansion has weights satisfying the six inequalities of the divisor.
-/

namespace Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]
variable {s t : Finset (Fin 6)} {i j : MaximalChart}

abbrev TorusRing := AddMonoidAlgebra R Character

/-- Change the exponent in a local frame to its exponent on the torus. -/
def sectionWeight (d : InvariantDivisor) (i : MaximalChart) (s : Finset (Fin 6)) :
    characterMonoid s ↪ Character where
  toFun m := (m : Character) - divisorLocalCharacter d i
  inj' a b h := Subtype.ext (sub_left_inj.mp h)

theorem mem_range_sectionWeight_iff (d : InvariantDivisor) (hi : s ⊆ chartFacets i) (m : Character) :
    m ∈ Set.range (sectionWeight d i s) ↔ ∀ a ∈ s, 0 ≤ rayPairing a m + d a := by
  constructor
  · rintro ⟨p, rfl⟩ a ha
    change 0 ≤ rayPairing a ((p : Character) - divisorLocalCharacter d i) + d a
    simpa [map_sub, divisorLocalCharacter_pairing _ i (hi ha)] using p.property a ha
  · intro hm
    refine ⟨⟨m + divisorLocalCharacter d i, ?_⟩, ?_⟩
    · intro a ha
      simpa [map_add, divisorLocalCharacter_pairing _ i (hi ha)] using hm a ha
    · change m + divisorLocalCharacter d i - divisorLocalCharacter d i = m
      abel

/-- The expansion of a regular function in a local frame as a Laurent polynomial. -/
noncomputable def sectionOnTorus (d : InvariantDivisor) (i : MaximalChart) (s : Finset (Fin 6)) :
    ChartRing R s →+ TorusRing R where
  toFun := AddMonoidAlgebra.mapDomain (sectionWeight d i s)
  map_zero' := AddMonoidAlgebra.mapDomain_zero _
  map_add' := AddMonoidAlgebra.mapDomain_add _

theorem sectionOnTorus_injective (d : InvariantDivisor) (i : MaximalChart) (s : Finset (Fin 6)) :
    Function.Injective (sectionOnTorus R d i s) :=
  AddMonoidAlgebra.mapDomain_injective (sectionWeight d i s).injective

@[simp] theorem sectionOnTorus_single (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (m : characterMonoid s) (c : R) :
    sectionOnTorus R d i s (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (sectionWeight d i s m) c :=
  AddMonoidAlgebra.mapDomain_single

theorem sectionOnTorus_restrict (d : InvariantDivisor) (i : MaximalChart) (h : t ⊆ s)
    (f : ChartRing R s) :
    sectionOnTorus R d i t (restrictChartRing R h f) = sectionOnTorus R d i s f := by
  apply AddMonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (sectionWeight d i t)
      (Finsupp.mapDomain (restrictCharacter h) f.coeff) = Finsupp.mapDomain (sectionWeight d i s) f.coeff
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext m
  rfl

theorem sectionOnTorus_transition (d : InvariantDivisor) (hi : s ⊆ chartFacets i)
    (hj : s ⊆ chartFacets j) (f : ChartRing R s) :
    sectionOnTorus R d i s ((divisorTransition R d hi hj : ChartRing R s) * f) =
      sectionOnTorus R d j s f := by
  let u : ChartRing R s := ↑(divisorTransition R d hi hj)
  change sectionOnTorus R d i s (u * AddMonoidAlgebra.ofCoeff f.coeff) =
    sectionOnTorus R d j s (AddMonoidAlgebra.ofCoeff f.coeff)
  refine Finsupp.induction_linear (motive := fun x =>
    sectionOnTorus R d i s (u * AddMonoidAlgebra.ofCoeff x) =
      sectionOnTorus R d j s (AddMonoidAlgebra.ofCoeff x)) f.coeff ?_ ?_ ?_
  · simp
  · intro a b ha hb
    change sectionOnTorus R d i s (u * (AddMonoidAlgebra.ofCoeff a + AddMonoidAlgebra.ofCoeff b)) =
      sectionOnTorus R d j s (AddMonoidAlgebra.ofCoeff a + AddMonoidAlgebra.ofCoeff b)
    rw [mul_add, map_add, map_add, ha, hb]
  · intro m c
    change sectionOnTorus R d i s (u * AddMonoidAlgebra.single m c) =
      sectionOnTorus R d j s (AddMonoidAlgebra.single m c)
    dsimp only [u]
    rw [divisorTransition, characterUnit_val, AddMonoidAlgebra.single_mul_single, one_mul,
      sectionOnTorus_single, sectionOnTorus_single]
    congr 1
    change divisorLocalCharacter d i - divisorLocalCharacter d j + (m : Character) -
      divisorLocalCharacter d i = (m : Character) - divisorLocalCharacter d j
    abel

theorem mem_range_sectionOnTorus_iff (d : InvariantDivisor) (hi : s ⊆ chartFacets i) (f : TorusRing R) :
    f ∈ Set.range (sectionOnTorus R d i s) ↔
      ∀ m ∈ f.coeff.support, ∀ a ∈ s, 0 ≤ rayPairing a m + d a := by
  let e := sectionWeight d i s
  constructor
  · rintro ⟨x, rfl⟩ m hm
    change m ∈ (Finsupp.mapDomain e x.coeff).support at hm
    rw [Finsupp.support_mapDomain_embedding] at hm
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
    exact (mem_range_sectionWeight_iff d hi m).mp ⟨v, hv⟩
  · intro hf
    have hs : ↑f.coeff.support ⊆ Set.range e := fun m hm =>
      (mem_range_sectionWeight_iff d hi m).mpr (hf m hm)
    exact ⟨AddMonoidAlgebra.comapDomain e e.injective f,
      AddMonoidAlgebra.mapDomain_comapDomain hs e.injective⟩

theorem exists_maximalChart_ray (a : Fin 6) : ∃ i, a ∈ chartFacets i := by
  fin_cases a <;> decide

/-- A section of the invariant Cartier data, in the local frames of the chart cover. -/
structure ToricSection (d : InvariantDivisor) where
  onChart (i : MaximalChart) : ChartRing R (chartFacets i)
  compatible (i j : MaximalChart) :
    (divisorTransition R d (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ chartFacets i)
      Finset.inter_subset_right : ChartRing R (chartFacets i ∩ chartFacets j)) *
        restrictChartRing R Finset.inter_subset_right (onChart j) =
      restrictChartRing R Finset.inter_subset_left (onChart i)

namespace ToricSection

variable {R} {d : InvariantDivisor}

/-- The Laurent expansion, initially computed in the first chart. -/
noncomputable def toTorus (σ : ToricSection R d) : TorusRing R :=
  sectionOnTorus R d 0 (chartFacets 0) (σ.onChart 0)

theorem toTorus_onChart (σ : ToricSection R d) (i : MaximalChart) :
    sectionOnTorus R d i (chartFacets i) (σ.onChart i) = σ.toTorus := by
  let s := chartFacets i ∩ chartFacets 0
  have hi : s ⊆ chartFacets i := Finset.inter_subset_left
  have hj : s ⊆ chartFacets 0 := Finset.inter_subset_right
  have h := congrArg (sectionOnTorus R d i s) (σ.compatible i 0)
  rw [sectionOnTorus_transition R d hi hj, sectionOnTorus_restrict, sectionOnTorus_restrict] at h
  exact h.symm

theorem toTorus_injective : Function.Injective (toTorus (R := R) (d := d)) := by
  intro σ τ h
  cases σ with
  | mk f hf =>
    cases τ with
    | mk g hg =>
      congr 1
      funext i
      apply sectionOnTorus_injective R d i (chartFacets i)
      exact (toTorus_onChart ⟨f, hf⟩ i).trans (h.trans (toTorus_onChart ⟨g, hg⟩ i).symm)

theorem weight_nonneg (σ : ToricSection R d) (m : Character) (hm : m ∈ σ.toTorus.coeff.support)
    (a : Fin 6) : 0 ≤ rayPairing a m + d a := by
  obtain ⟨i, hi⟩ := exists_maximalChart_ray a
  exact (mem_range_sectionOnTorus_iff R d (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) _).mp
    ⟨σ.onChart i, σ.toTorus_onChart i⟩ m hm a hi

theorem mem_range_toTorus_iff (f : TorusRing R) :
    f ∈ Set.range (toTorus (R := R) (d := d)) ↔
      ∀ m ∈ f.coeff.support, ∀ a, 0 ≤ rayPairing a m + d a := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact σ.weight_nonneg
  · intro hf
    classical
    have h (i : MaximalChart) : f ∈ Set.range (sectionOnTorus R d i (chartFacets i)) :=
      (mem_range_sectionOnTorus_iff R d Finset.Subset.rfl f).mpr (fun m hm a _ => hf m hm a)
    let p (i : MaximalChart) : ChartRing R (chartFacets i) := (h i).choose
    have hp (i : MaximalChart) : sectionOnTorus R d i (chartFacets i) (p i) = f := (h i).choose_spec
    refine ⟨⟨p, fun i j => ?_⟩, hp 0⟩
    let s := chartFacets i ∩ chartFacets j
    have hi : s ⊆ chartFacets i := Finset.inter_subset_left
    have hj : s ⊆ chartFacets j := Finset.inter_subset_right
    apply sectionOnTorus_injective R d i s
    rw [sectionOnTorus_transition R d hi hj, sectionOnTorus_restrict, sectionOnTorus_restrict, hp, hp]

/-- A nonzero section exists precisely when a single character is a regular section. -/
theorem exists_nonzero_iff [Nontrivial R] :
    (∃ σ : ToricSection R d, σ.toTorus ≠ 0) ↔ ∃ m : Character, ∀ a, 0 ≤ rayPairing a m + d a := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hn : σ.toTorus.coeff.support.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      exact hσ (AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp h))
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, σ.weight_nonneg m hm⟩
  · rintro ⟨m, hm⟩
    have hn : AddMonoidAlgebra.single m (1 : R) ≠ 0 :=
      AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
    obtain ⟨σ, hσ⟩ := (mem_range_toTorus_iff (d := d) (AddMonoidAlgebra.single m (1 : R))).mpr (by
      intro a ha
      have he : a = m := by simpa [AddMonoidAlgebra.coeff_single] using ha
      simpa [he] using hm)
    exact ⟨σ, by rwa [hσ]⟩

end ToricSection

end Uniruledness.AppendixA
