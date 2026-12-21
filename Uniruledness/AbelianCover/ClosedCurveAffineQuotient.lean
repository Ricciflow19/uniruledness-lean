import Uniruledness.AbelianCover.ToricCurveChowGroup
import Uniruledness.AbelianCover.IntegralClosedCurveTranscendence
import Uniruledness.AbelianCover.IntegralOpenChartCompletion

/-!
# The affine quotient ring of a genuine closed integral curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable {X C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ X) [IsClosedImmersion c]

/-- The image of an integral closed subscheme is the closure of
its generic image. -/
theorem closedImmersion_range_eq_genericClosure :
    Set.range c = closure ({c (genericPoint C)} : Set X) := by
  have h := (genericPoint_spec C).image c.continuous
  rw [Set.image_univ,c.isClosedEmbedding.isClosed_range.closure_eq] at h
  exact h.def.symm

/-- An integral closed subscheme is isomorphic to the reduced closure of
its generic image with the isomorphism respecting its ambient immersion. -/
theorem integralClosedImmersion_exists_reducedClosureIso :
    let z := c (genericPoint C)
    ∃ e : reducedPointClosure X z ⟶ C,
      IsIso e ∧ e ≫ c = reducedPointClosureInclusion X z := by
  let z := c (genericPoint C)
  let D := reducedPointClosure X z
  let d := reducedPointClosureInclusion X z
  letI : IsIntegral D := reducedPointClosure_isIntegral X z
  have hRange : Set.range d = Set.range c :=
    (reducedPointClosure_range X z).trans (closedImmersion_range_eq_genericClosure c).symm
  obtain ⟨e,he⟩ := closedImmersion_exists_lift_of_range_subset c d hRange.le
  letI : IsClosedImmersion (e ≫ c) := he.symm ▸ inferInstanceAs (IsClosedImmersion d)
  letI : IsClosedImmersion e := IsClosedImmersion.of_comp e c
  letI : Surjective e := ⟨fun x => by
    obtain ⟨y,hy⟩ := hRange.symm ▸ Set.mem_range_self (f := c) x
    refine ⟨y,c.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : D ⟶ X => f y) he).trans hy⟩
  exact ⟨e,isIso_of_isClosedImmersion_of_surjective e,he⟩

variable {A : CommRingCat.{u}} (p : Spec A)

/-- The actual closed immersion associated with the quotient by a prime. -/
def affinePrimeQuotientInclusion : Spec (CommRingCat.of (A ⧸ p.asIdeal)) ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.asIdeal))

instance affinePrimeQuotientInclusion_isClosedImmersion :
    IsClosedImmersion (affinePrimeQuotientInclusion p) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

local instance affinePrimeQuotientDomain : IsDomain (A ⧸ p.asIdeal) := by
  letI : p.asIdeal.IsPrime := p.isPrime
  infer_instance

/-- The generic point of the prime quotient maps to that prime. -/
theorem affinePrimeQuotientInclusion_genericPoint :
    affinePrimeQuotientInclusion p (genericPoint (Spec (CommRingCat.of (A ⧸ p.asIdeal)))) = p := by
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap (Ideal.Quotient.mk p.asIdeal) ⊥ = p.asIdeal
  rw [← RingHom.ker_eq_comap_bot,Ideal.mk_ker]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the generic point of an integral closed subscheme meets an
ambient affine chart, that chart cuts out the spectrum of the quotient
by its corresponding prime ideal. -/
theorem exists_integralClosedImmersion_affinePrimeQuotientChart
    [IsNoetherian X] (j : Spec A ⟶ X) [IsOpenImmersion j]
    (hp : j p = c (genericPoint C)) :
    ∃ l : Spec (CommRingCat.of (A ⧸ p.asIdeal)) ⟶ C, IsOpenImmersion l ∧
      l ≫ c = affinePrimeQuotientInclusion p ≫ j := by
  let i := affinePrimeQuotientInclusion p
  have hGeneric : j (i (genericPoint (Spec (CommRingCat.of (A ⧸ p.asIdeal))))) =
      c (genericPoint C) := by rw [affinePrimeQuotientInclusion_genericPoint,hp]
  obtain ⟨l,hl,he⟩ := exists_integralOpenChartCompletion j i
  have H := integralClosedImmersion_exists_reducedClosureIso c
  change ∃ e : reducedPointClosure X (c (genericPoint C)) ⟶ C, IsIso e ∧
    e ≫ c = reducedPointClosureInclusion X (c (genericPoint C)) at H
  rw [← hGeneric] at H
  obtain ⟨e,heIso,hec⟩ := H
  letI : IsOpenImmersion l := hl
  letI : IsIso e := heIso
  exact ⟨l ≫ e,inferInstance,by rw [Category.assoc,hec,he]⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance curveQuotientIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance curveQuotientProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance curveQuotientNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine quotient corresponding to an actual closed integral
curve has transcendence degree one over the ground field. -/
theorem toricCurvePoint_affineQuotient_trdeg_one
    (j : Spec A ⟶ toricScheme K) [IsOpenImmersion j]
    (h : toricCurvePoint K (j p)) :
    letI : Algebra K (A ⧸ p.asIdeal) :=
      (Spec.preimage ((affinePrimeQuotientInclusion p ≫ j) ≫ toricStructureMap K)).hom.toAlgebra
    Algebra.trdeg K (A ⧸ p.asIdeal) = 1 := by
  obtain ⟨D,hD⟩ := h
  letI := D.integral
  letI := D.noetherian
  letI := D.closedImmersion
  obtain ⟨l,hl,hComp⟩ :=
    exists_integralClosedImmersion_affinePrimeQuotientChart D.inclusion p j hD.symm
  letI : IsOpenImmersion l := hl
  letI : Nonempty (Spec (CommRingCat.of (A ⧸ p.asIdeal))) :=
    ⟨genericPoint (Spec (CommRingCat.of (A ⧸ p.asIdeal)))⟩
  have hMap : l ≫ (D.inclusion ≫ toricStructureMap K) =
      (affinePrimeQuotientInclusion p ≫ j) ≫ toricStructureMap K := by
    rw [← Category.assoc,hComp]
  have hTr := affineChart_trdeg_eq_functionField K (D.inclusion ≫ toricStructureMap K) l
  rw [hMap] at hTr
  exact hTr.trans (D.trdeg_eq_one K)

end

end Uniruledness.AbelianCover
