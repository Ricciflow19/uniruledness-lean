import Uniruledness.AbelianCover.ToricAmbientLocalIntersection

/-!
# Coefficients of the two geometric intersection cycles on the actual threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance ambientTermIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance ambientTermProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance ambientTermNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The points of the genuine prime-divisor surface are precisely the
specializations of the corresponding codimension-one point. -/
theorem toricPrimeDivisorSurface_mem_range_iff (y : toricScheme K) (hy : coheight y = 1)
    (x : toricScheme K) : x ∈ Set.range (toricPrimeDivisorSurface K y hy).inclusion ↔ y ⤳ x := by
  let S := toricPrimeDivisorSurface K y hy
  letI := S.integral
  letI := S.closedImmersion
  change x ∈ Set.range S.inclusion ↔ y ⤳ x
  have hη : S.inclusion (genericPoint S.toScheme) = y := toricPrimeDivisorSurface_generic K y hy
  rw [closedImmersion_range_eq_genericClosure S.inclusion,hη]
  exact specializes_iff_mem_closure.symm

variable (v : (toricScheme K).functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0)
    (hAvoid : ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)

/-- The actual cycle of the common section on a principal component,
pushed forward by its genuine closed immersion. -/
def toricAmbientPrincipalComponent_cycle (y : ToricAmbientPrincipalSupport K v) :
    AlgebraicCycle (toricScheme K) ℤ :=
  (toricSurfaceWeilCycleMap K (toricAmbientPrincipalComponent K v y)
    (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y)).val

/-- The actual principal cycle of the restricted function on a
section component, pushed forward by its genuine closed immersion. -/
def toricAmbientSectionComponent_cycle (y : ToricAmbientSectionSupport K b s hs) :
    AlgebraicCycle (toricScheme K) ℤ :=
  toricSurfacePrincipalCycle K (toricAmbientSectionComponent K b s hs y)
    (toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y)

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAmbientPrincipalComponent_localTerm
    (y : ToricAmbientPrincipalSupport K v) (x : toricScheme K) (hx : coheight x = 2)
    (p : PrimeSpectrum ((toricScheme K).presheaf.stalk x))
    (hp : (toricScheme K).fromSpecStalk x p = y.val) :
    toricAmbientPrincipalComponent_cycle K v b s hAvoid y x =
      primeQuotientElementOrder p (toricSectionLocalEquation K (𝟙 (toricScheme K)) b s x) := by
  let hy := toricAmbientPrincipalSupport_codimOne K v y
  let S := toricAmbientPrincipalComponent K v y
  let c := S.inclusion
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  have hSpec : y.val ⤳ x := hp ▸ schemeLocalSpectrum_specializes x p
  have hRange : x ∈ Set.range c := (toricPrimeDivisorSurface_mem_range_iff K y.val hy x).mpr hSpec
  obtain ⟨z,hz⟩ := hRange
  subst x
  have hzOne : coheight z = 1 := (toricPrimeDivisorSurface_codimOne_iff K y.val hy z).mpr hx
  have hGeneric : c (genericPoint S.toScheme) = y.val := toricPrimeDivisorSurface_generic K y.val hy
  have hpEq : p = closedImmersionStalkPrime c z :=
    closedImmersionStalkPrime_eq_of_genericImage c z p (hp.trans hGeneric.symm)
  rw [hpEq]
  change AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
    (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y).val (c z) = _
  rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
  have hComp : c ≫ 𝟙 (toricScheme K) = c := Category.comp_id c
  have hBase : schemeGlobalSectionPullback c b.toModule s ≠ 0 :=
    toricAmbientPrincipalComponent_section_ne_zero K v b s hAvoid y
  have hSection : schemeGlobalSectionPullback (c ≫ 𝟙 (toricScheme K)) b.toModule s ≠ 0 :=
    hComp.symm ▸ hBase
  have hEq (d : S.toScheme ⟶ toricScheme K) (hd : d = c)
      (hd0 : schemeGlobalSectionPullback d b.toModule s ≠ 0) :
      (toricPulledBackSectionCartier K d b s hd0).toCycle z =
        (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y).val z := by
    subst d
    rfl
  rw [← hEq (c ≫ 𝟙 (toricScheme K)) hComp hSection]
  exact toricSectionLocalEquation_closedCurve_order K (𝟙 (toricScheme K)) b s c hSection z hzOne

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAmbientSectionComponent_localTerm
    (y : ToricAmbientSectionSupport K b s hs) (x : toricScheme K) (hx : coheight x = 2)
    (p : PrimeSpectrum ((toricScheme K).presheaf.stalk x))
    (hp : (toricScheme K).fromSpecStalk x p = y.val)
    (f g : (toricScheme K).presheaf.stalk x) (hf : f ≠ 0) (hg : g ≠ 0)
    (hRatio : algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField f /
      algebraMap ((toricScheme K).presheaf.stalk x) (toricScheme K).functionField g = v)
    (hf' : f ∉ p.asIdeal) (hg' : g ∉ p.asIdeal) :
    toricAmbientSectionComponent_cycle K v b s hs hAvoid y x =
      primeQuotientElementOrder p f - primeQuotientElementOrder p g := by
  let hy := toricAmbientSectionSupport_codimOne K b s hs y
  let S := toricAmbientSectionComponent K b s hs y
  let c := S.inclusion
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  have hSpec : y.val ⤳ x := hp ▸ schemeLocalSpectrum_specializes x p
  have hRange : x ∈ Set.range c := (toricPrimeDivisorSurface_mem_range_iff K y.val hy x).mpr hSpec
  obtain ⟨z,hz⟩ := hRange
  subst x
  have hzOne : coheight z = 1 := (toricPrimeDivisorSurface_codimOne_iff K y.val hy z).mpr hx
  have hGeneric : c (genericPoint S.toScheme) = y.val := toricPrimeDivisorSurface_generic K y.val hy
  have hpEq : p = closedImmersionStalkPrime c z :=
    closedImmersionStalkPrime_eq_of_genericImage c z p (hp.trans hGeneric.symm)
  rw [hpEq] at hf' hg' ⊢
  change AlgebraicCycle.map c (fun _ => ()) (fun _ => ())
    (rationalFunctionCycle (toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y)) (c z) = _
  rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
  change Scheme.ord (toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y) z = _
  exact rationalFunctionClosedRestriction_order c v
    (by rw [hGeneric]; exact toricAmbientSectionSupport_unit K v b s hs hAvoid y)
    z hzOne f g hf hg hRatio hf' hg'

end

end Uniruledness.AbelianCover
