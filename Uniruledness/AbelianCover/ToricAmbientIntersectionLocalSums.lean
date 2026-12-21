import Uniruledness.AbelianCover.ToricAmbientIntersectionLocalTerms
import Uniruledness.AbelianCover.FiniteSupportIntersectionSum

/-!
# Compare actual component cycle coefficients with the local sums
-/ 

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]


local instance ambientSumIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance ambientSumProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance ambientSumNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

variable (v : (toricScheme K).functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0)
    (hAvoid : ∀ y : (toricScheme K), coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)

private abbrev ambientSectionDivisorForSum := toricPulledBackSectionCartier K (𝟙 (toricScheme K)) b s hs

/-- Intersect the actual principal divisor with the common section. -/
def toricAmbientPrincipalSectionIntersection : AlgebraicCycle (toricScheme K) ℤ :=
  ∑ y : ToricAmbientPrincipalSupport K v,
    Scheme.ord v y.val • toricAmbientPrincipalComponent_cycle K v b s hAvoid y

/-- Intersect in the opposite order using the principal cycles of the
restricted rational function on the common section components. -/
def toricAmbientSectionPrincipalIntersection : AlgebraicCycle (toricScheme K) ℤ :=
  ∑ y : ToricAmbientSectionSupport K b s hs,
    (ambientSectionDivisorForSum K b s hs).toCycle y.val • toricAmbientSectionComponent_cycle K v b s hs hAvoid y

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of the geometric intersection with the principal
cycle is the local sum over height-one primes containing the
numerator or denominator of the rational function. -/
theorem toricAmbientPrincipalSectionIntersection_apply_localSum
    (x : (toricScheme K)) (hx : coheight x = 2)
    (f g : (toricScheme K).presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField f /
      algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField g = v) :
    toricAmbientPrincipalSectionIntersection K v b s hAvoid x =
      ∑ p ∈ heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg,
        Scheme.ord v ((toricScheme K).fromSpecStalk x p) *
          primeQuotientElementOrder p (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x) := by
  let R := (toricScheme K).presheaf.stalk x
  let j : PrimeSpectrum R → (toricScheme K) := fun p => (toricScheme K).fromSpecStalk x p
  letI := schemeLocalSpectrum_isPreimmersion x
  have hj : Function.Injective j := (IsPreimmersion.isEmbedding ((toricScheme K).fromSpecStalk x)).injective
  let T := heightOnePrimesContaining f hf ∪ heightOnePrimesContaining g hg
  let m (y : (toricScheme K)) := Scheme.ord v y
  let L (y : ToricAmbientPrincipalSupport K v) :=
    m y.val * toricAmbientPrincipalComponent_cycle K v b s hAvoid y x
  let F (p : PrimeSpectrum R) :=
    m (j p) * primeQuotientElementOrder p (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x)
  have hCycle : toricAmbientPrincipalSectionIntersection K v b s hAvoid x =
      ∑ y : ToricAmbientPrincipalSupport K v, L y := by
    simp only [toricAmbientPrincipalSectionIntersection,Function.locallyFinsuppWithin.coe_sum,
      Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul,L,m]
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hCycle]
  apply finiteSupport_sum_eq_local_sum j hj T m L F
  · intro p hp h
    change m (j p) * primeQuotientElementOrder p (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x) =
      m (j p) * toricAmbientPrincipalComponent_cycle K v b s hAvoid ⟨j p,h⟩ x
    rw [toricAmbientPrincipalComponent_localTerm K v b s hAvoid ⟨j p,h⟩ x hx p rfl]
  · intro p hp h
    dsimp [F]
    rw [h,zero_mul]
  · intro y hy
    let hy1 := toricAmbientPrincipalSupport_codimOne K v y
    let S := toricAmbientPrincipalComponent K v y
    let c := S.inclusion
    letI := S.integral
    letI := S.noetherian
    letI := S.closedImmersion
    by_cases hRange : x ∈ Set.range c
    · have hSpec : y.val ⤳ x := (toricPrimeDivisorSurface_mem_range_iff K y.val hy1 x).mp hRange
      have hY : y.val ∈ Set.range j := by
        change y.val ∈ Set.range ((toricScheme K).fromSpecStalk x)
        rw [Scheme.range_fromSpecStalk]
        exact hSpec
      obtain ⟨p,hp⟩ := hY
      have hp1 : p.asIdeal.height = 1 := by
        rw [schemeLocalSpectrum_height]
        change coheight (j p) = 1
        rw [hp]
        exact hy1
      have hpT : p ∈ T := by
        by_contra hNot
        have hf' : f ∉ p.asIdeal := fun h => hNot (Finset.mem_union_left _
          ((mem_heightOnePrimesContaining f hf p).mpr ⟨hp1,h⟩))
        have hg' : g ∉ p.asIdeal := fun h => hNot (Finset.mem_union_right _
          ((mem_heightOnePrimesContaining g hg p).mpr ⟨hp1,h⟩))
        have hZero := schemeLocalSpectrum_fraction_order_eq_zero_of_notMem x p hp1 f g hf hg hf' hg'
        rw [hRatio] at hZero
        change Scheme.ord v (j p) = 0 at hZero
        exact y.property ((congrArg (Scheme.ord v) hp).symm.trans hZero)
      exact (hy ⟨p,hpT,hp⟩).elim
    · change m y.val * AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
        (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y).val x = 0
      rw [closedImmersion_cycle_map_apply_outside c _ x hRange,mul_zero]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of the reversed geometric intersection equals
the local sum over the components of the common section divisor. -/
theorem toricAmbientSectionPrincipalIntersection_apply_localSum
    (x : (toricScheme K)) (hx : coheight x = 2)
    (f g : (toricScheme K).presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField f /
      algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField g = v)
    (hAvoidLocal : ∀ p ∈ heightOnePrimesContaining (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x)
      (toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x), f ∉ p.asIdeal ∧ g ∉ p.asIdeal) :
    toricAmbientSectionPrincipalIntersection K v b s hs hAvoid x =
      ∑ p ∈ heightOnePrimesContaining (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x)
        (toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x),
        (ambientSectionDivisorForSum K b s hs).toCycle ((toricScheme K).fromSpecStalk x p) *
          (primeQuotientElementOrder p f - primeQuotientElementOrder p g) := by
  let R := (toricScheme K).presheaf.stalk x
  let j : PrimeSpectrum R → (toricScheme K) := fun p => (toricScheme K).fromSpecStalk x p
  letI := schemeLocalSpectrum_isPreimmersion x
  have hj : Function.Injective j := (IsPreimmersion.isEmbedding ((toricScheme K).fromSpecStalk x)).injective
  let a := toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x
  have ha : a ≠ 0 := toricSectionLocalEquation_ne_zero K (𝟙 (toricScheme K)) b s hs x
  let T := heightOnePrimesContaining a ha
  let m (y : (toricScheme K)) := (ambientSectionDivisorForSum K b s hs).toCycle y
  let L (y : ToricAmbientSectionSupport K b s hs) :=
    m y.val * toricAmbientSectionComponent_cycle K v b s hs hAvoid y x
  let F (p : PrimeSpectrum R) :=
    m (j p) * (primeQuotientElementOrder p f - primeQuotientElementOrder p g)
  have hCycle : toricAmbientSectionPrincipalIntersection K v b s hs hAvoid x =
      ∑ y : ToricAmbientSectionSupport K b s hs, L y := by
    simp only [toricAmbientSectionPrincipalIntersection,Function.locallyFinsuppWithin.coe_sum,
      Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul,L,m]
    apply Finset.sum_congr rfl
    intro y _
    rfl
  rw [hCycle]
  apply finiteSupport_sum_eq_local_sum j hj T m L F
  · intro p hp h
    obtain ⟨hf',hg'⟩ := hAvoidLocal p hp
    change m (j p) * (primeQuotientElementOrder p f - primeQuotientElementOrder p g) =
      m (j p) * toricAmbientSectionComponent_cycle K v b s hs hAvoid ⟨j p,h⟩ x
    rw [toricAmbientSectionComponent_localTerm K v b s hs hAvoid ⟨j p,h⟩ x hx p rfl f g hf hg hRatio hf' hg']
  · intro p hp h
    dsimp [F]
    rw [h,zero_mul]
  · intro y hy
    let hy1 := toricAmbientSectionSupport_codimOne K b s hs y
    let S := toricAmbientSectionComponent K b s hs y
    let c := S.inclusion
    letI := S.integral
    letI := S.noetherian
    letI := S.closedImmersion
    by_cases hRange : x ∈ Set.range c
    · have hSpec : y.val ⤳ x := (toricPrimeDivisorSurface_mem_range_iff K y.val hy1 x).mp hRange
      have hY : y.val ∈ Set.range j := by
        change y.val ∈ Set.range ((toricScheme K).fromSpecStalk x)
        rw [Scheme.range_fromSpecStalk]
        exact hSpec
      obtain ⟨p,hp⟩ := hY
      have hp1 : p.asIdeal.height = 1 := by
        rw [schemeLocalSpectrum_height]
        change coheight (j p) = 1
        rw [hp]
        exact hy1
      have hD : (ambientSectionDivisorForSum K b s hs).toCycle (j p) ≠ 0 := by
        rw [hp]
        exact y.property
      change (ambientSectionDivisorForSum K b s hs).toCycle ((toricScheme K).fromSpecStalk x p) ≠ 0 at hD
      rw [toricAmbientSection_cycle_generalization K b s hs x p] at hD
      have hMem : a ∈ p.asIdeal :=
        (schemeLocalSpectrum_element_order_ne_zero_iff_mem x p hp1 a ha).mp hD
      have hpT : p ∈ T := (mem_heightOnePrimesContaining a ha p).mpr ⟨hp1,hMem⟩
      exact (hy ⟨p,hpT,hp⟩).elim
    · change m y.val * AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
        (rationalFunctionCycle (toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y)) x = 0
      rw [closedImmersion_cycle_map_apply_outside c _ x hRange,mul_zero]

end

end Uniruledness.AbelianCover
