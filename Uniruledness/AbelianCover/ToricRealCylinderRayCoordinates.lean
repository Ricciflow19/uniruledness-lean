import Uniruledness.AbelianCover.ToricRealCylinderInvolution
import Uniruledness.AbelianCover.ToricRealRayNormalizedTransitions
import Uniruledness.AbelianCover.ComplexSquareInvolutionQuotient
import Uniruledness.AbelianCover.InvolutionOrbitCoordinateChart
import Uniruledness.AbelianCover.ToricRealCylinderManifold
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Square quotient coordinates near the real fixed divisors in the toric cylinder
-/

namespace Uniruledness.AbelianCover

open Set Function Topology TopologicalSpace Uniruledness.AppendixA
open scoped Topology ContDiff

noncomputable section

private abbrev W := Fin 2 → ℝ
private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

/-- The invariant cylinder patch over a vertex chart containing a fixed ray,
using only the open interval in the time direction. -/
def toricRealCylinderRayDomain {r : Fin 6} (a : RayChart r) : Opens X :=
  ⟨{p | p.1 ∈ (toricRealVertexChart a.val.1).source ∧ p.2.val ∈ Ioo (-1 : ℝ) 1}, by
    exact ((toricRealVertexChart a.val.1).open_source.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))⟩

private def rayDomainPoint {r : Fin 6} (a : RayChart r) (x : toricRealCylinderRayDomain a) : N r := by
  let i := a.val.1
  refine ⟨x.val.1, i, a.val.2, toricRealVertexChart i x.val.1, a.property, ?_⟩
  exact (toricRealVertexChart i).left_inv x.property.1

private theorem rayDomainPoint_continuous {r : Fin 6} (a : RayChart r) : Continuous (rayDomainPoint a) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

private theorem rayDomainPoint_mem_normalizedChart {r : Fin 6} (A : ToricRealRayNormData r)
    (a : RayChart r) (x : toricRealCylinderRayDomain a) : rayDomainPoint a x ∈ (A.normalizedChart a).source := by
  rw [A.normalizedChart_source]
  exact x.property.1

def toricRealCylinderRayRawTarget : Opens (W × ℂ) :=
  ⟨{p | p.2.re ∈ Ioo (-1 : ℝ) 1}, isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_snd)⟩

/-- The base coordinates and complex combination of the time and unit-normal
coordinates give ordinary coordinates on the real cylinder patch. -/
def toricRealCylinderRayRawCoordinates {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (x : toricRealCylinderRayDomain a) : W × ℂ :=
  let p := A.normalizedChart a (rayDomainPoint a x)
  ((toricRealRayDivisorChart r a) p.1, Complex.equivRealProdCLM.symm (x.val.2.val, p.2))

private theorem rawCoordinates_mem_target {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (x : toricRealCylinderRayDomain a) : toricRealCylinderRayRawCoordinates A a x ∈ toricRealCylinderRayRawTarget :=
  x.property.2

private def rawInverse {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (u : toricRealCylinderRayRawTarget) : toricRealCylinderRayDomain a := by
  let p := (toricRealRayDivisorChart r a).symm u.val.1
  let c := A.normalizedChart a
  have hP : p ∈ (toricRealRayDivisorChart r a).source :=
    (toricRealRayDivisorChart r a).map_target (by simp)
  have hT : (p, u.val.2.im) ∈ c.target := by rw [A.normalizedChart_target]; exact hP
  let q := c.symm (p, u.val.2.im)
  have hS : q ∈ c.source := c.map_target hT
  have hq : q.val ∈ (toricRealVertexChart a.val.1).source := by rwa [A.normalizedChart_source] at hS
  have hTime : u.val.2.re ∈ Ioo (-1 : ℝ) 1 := u.property
  exact ⟨(q.val, ⟨u.val.2.re, ⟨hTime.1.le, hTime.2.le⟩⟩), hq, hTime⟩

private theorem rawCoordinates_continuous {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    Continuous (toricRealCylinderRayRawCoordinates A a) := by
  let c := A.normalizedChart a
  let d := toricRealRayDivisorChart r a
  let f (x : toricRealCylinderRayDomain a) := c (rayDomainPoint a x)
  have hf : Continuous f := continuousOn_univ.mp (c.continuousOn.comp
    (rayDomainPoint_continuous a).continuousOn (fun x _ => rayDomainPoint_mem_normalizedChart A a x))
  have hD (x : toricRealCylinderRayDomain a) : (f x).1 ∈ d.source := by
    have h := c.map_source (rayDomainPoint_mem_normalizedChart A a x)
    rwa [A.normalizedChart_target] at h
  have hBase : Continuous (fun x : toricRealCylinderRayDomain a => d (f x).1) :=
    continuousOn_univ.mp (d.continuousOn.comp (continuous_fst.comp hf).continuousOn (fun x _ => hD x))
  have hTime : Continuous (fun x : toricRealCylinderRayDomain a => x.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hComplex : Continuous (fun x : toricRealCylinderRayDomain a =>
      Complex.equivRealProdCLM.symm (x.val.2.val, (f x).2)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hTime.prodMk (continuous_snd.comp hf))
  exact hBase.prodMk hComplex

private theorem rawInverse_continuous {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    Continuous (rawInverse A a) := by
  let c := A.normalizedChart a
  let d := toricRealRayDivisorChart r a
  let p (u : toricRealCylinderRayRawTarget) := d.symm u.val.1
  have hD : Continuous d.symm := continuousOn_univ.mp (by
    have h := d.symm.continuousOn
    change ContinuousOn d.symm d.target at h
    rw [show d.target = univ from rfl] at h
    exact h)
  have hp : Continuous p := hD.comp (continuous_fst.comp continuous_subtype_val)
  let f (u : toricRealCylinderRayRawTarget) : D r × ℝ := (p u, u.val.2.im)
  have hf : Continuous f := hp.prodMk (Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val))
  have hT (u : toricRealCylinderRayRawTarget) : f u ∈ c.target := by
    rw [A.normalizedChart_target]
    exact d.map_target (by simp [d])
  have hQ : Continuous (fun u : toricRealCylinderRayRawTarget => c.symm (f u)) :=
    continuousOn_univ.mp (c.symm.continuousOn.comp hf.continuousOn (fun u _ => hT u))
  have hBase : Continuous (fun u : toricRealCylinderRayRawTarget => (c.symm (f u)).val) := continuous_subtype_val.comp hQ
  have hTime : Continuous (fun u : toricRealCylinderRayRawTarget => (rawInverse A a u).val.2) :=
    (Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact (hBase.prodMk hTime).subtype_mk _

set_option maxHeartbeats 7500000 in
/-- The cylinder patch before quotienting is homeomorphic to the product of
an ordinary divisor chart with the open complex strip. -/
def toricRealCylinderRayRawHomeomorph {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    toricRealCylinderRayDomain a ≃ₜ toricRealCylinderRayRawTarget := by
  let f (x : toricRealCylinderRayDomain a) : toricRealCylinderRayRawTarget :=
    ⟨toricRealCylinderRayRawCoordinates A a x, rawCoordinates_mem_target A a x⟩
  let g := rawInverse A a
  let c := A.normalizedChart a
  let d := toricRealRayDivisorChart r a
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (rawCoordinates_continuous A a).subtype_mk _
      continuous_invFun := rawInverse_continuous A a }
  · intro x
    let p := c (rayDomainPoint a x)
    have hP : p ∈ c.target := c.map_source (rayDomainPoint_mem_normalizedChart A a x)
    have hD : p.1 ∈ d.source := by rwa [A.normalizedChart_target] at hP
    have hBack : c.symm (d.symm (d p.1), p.2) = rayDomainPoint a x := by
      rw [d.left_inv hD]
      exact c.left_inv (rayDomainPoint_mem_normalizedChart A a x)
    apply Subtype.ext
    apply Prod.ext
    · change (c.symm (d.symm (d p.1), p.2)).val = x.val.1
      rw [hBack]
      rfl
    · apply Subtype.ext
      rfl
  · intro u
    let p := d.symm u.val.1
    have hT : (p, u.val.2.im) ∈ c.target := by
      rw [A.normalizedChart_target]
      exact d.map_target (by simp [d])
    have hQ : rayDomainPoint a (g u) = c.symm (p, u.val.2.im) := rfl
    have hP : c (rayDomainPoint a (g u)) = (p, u.val.2.im) := by rw [hQ, c.right_inv hT]
    apply Subtype.ext
    apply Prod.ext
    · change d (c (rayDomainPoint a (g u))).1 = u.val.1
      rw [hP]
      exact d.right_inv (by simp [d])
    · change Complex.equivRealProdCLM.symm (u.val.2.re, (c (rayDomainPoint a (g u))).2) = u.val.2
      rw [hP]
      apply Complex.ext <;> rfl

/-- The raw cylinder coordinates are an open embedding into ordinary real
divisor coordinates times one complex normal coordinate. -/
theorem toricRealCylinderRayRawCoordinates_openEmbedding {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    IsOpenEmbedding (toricRealCylinderRayRawCoordinates A a) :=
  toricRealCylinderRayRawTarget.isOpen.isOpenEmbedding_subtypeVal.comp (toricRealCylinderRayRawHomeomorph A a).isOpenEmbedding

/-- The reflection of a point in a fixed-ray cylinder patch remains in that same patch. -/
theorem toricRealCylinderRayDomain_sign {r : Fin 6} (a : RayChart r)
    (x : toricRealCylinderRayDomain a) : toricRealCylinderSign x.val ∈ toricRealCylinderRayDomain a := by
  let i := a.val.1
  let z := toricRealVertexChart i x.val.1
  have h : toricRealVertexMap i z = x.val.1 := (toricRealVertexChart i).left_inv x.property.1
  refine ⟨?_, ?_⟩
  · change toricRealSignInvolution x.val.1 ∈ (toricRealVertexChart i).source
    rw [← h, toricRealSignInvolution_vertexMap]
    exact (toricRealVertexChart i).map_target (by simp)
  · change -x.val.2.val ∈ Ioo (-1 : ℝ) 1
    exact ⟨by linarith [x.property.2.2], by linarith [x.property.2.1]⟩

private def rayDomainSign {r : Fin 6} (a : RayChart r)
    (x : toricRealCylinderRayDomain a) : toricRealCylinderRayDomain a :=
  ⟨toricRealCylinderSign x.val, toricRealCylinderRayDomain_sign a x⟩

/-- The sign reflection in the raw cylinder coordinates is exactly the
simultaneous sign of the two real normal coordinates, or complex negation. -/
theorem toricRealCylinderRayRawCoordinates_sign {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) :
    toricRealCylinderRayRawCoordinates A a (rayDomainSign a x) =
      ((toricRealCylinderRayRawCoordinates A a x).1, -(toricRealCylinderRayRawCoordinates A a x).2) := by
  have hSign : rayDomainPoint a (rayDomainSign a x) = toricRealRayScale r (-1) (rayDomainPoint a x) :=
    Subtype.ext (toricRealSignInvolution_fixedRay_scale r hr (rayDomainPoint a x))
  have hNorm := A.normalizedChart_sign hr a (rayDomainPoint a x) (rayDomainPoint_mem_normalizedChart A a x)
  unfold toricRealCylinderRayRawCoordinates
  rw [hSign, hNorm]
  apply Prod.ext
  · rfl
  · apply Complex.ext <;> rfl

/-- On a fixed-ray cylinder chart the branched square coordinates
identify precisely the actual sign-reflection orbits. -/
def toricRealCylinderRaySquareCoordinates {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (x : toricRealCylinderRayDomain a) : W × ℂ :=
  let p := toricRealCylinderRayRawCoordinates A a x
  (p.1, p.2 ^ 2)

theorem toricRealCylinderRaySquareCoordinates_continuous {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    Continuous (toricRealCylinderRaySquareCoordinates A a) :=
  (continuous_fst.comp (rawCoordinates_continuous A a)).prodMk
    ((continuous_snd.comp (rawCoordinates_continuous A a)).pow 2)

theorem toricRealCylinderRaySquareCoordinates_isOpenMap {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    IsOpenMap (toricRealCylinderRaySquareCoordinates A a) := by
  have hOpen : IsOpenMap (Prod.map (id : W → W) (fun z : ℂ => z ^ 2)) :=
    (Homeomorph.refl W).isOpenMap.prodMap complexSquare_isOpenQuotientMap.isOpenMap
  exact hOpen.comp (toricRealCylinderRayRawCoordinates_openEmbedding A a).isOpenMap

theorem toricRealCylinderRaySquareCoordinates_fibers {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x y : toricRealCylinderRayDomain a) :
    toricRealCylinderRaySquareCoordinates A a x = toricRealCylinderRaySquareCoordinates A a y ↔
      toricRealCylinderOrbitProjection x.val = toricRealCylinderOrbitProjection y.val := by
  let f := toricRealCylinderRayRawCoordinates A a
  rw [show toricRealCylinderOrbitProjection x.val = toricRealCylinderOrbitProjection y.val ↔
    y.val = x.val ∨ y.val = toricRealCylinderSign x.val from
    involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _]
  constructor
  · intro h
    have hBase0 := congrArg (fun p : W × ℂ => p.1) h
    have hBase : (f x).1 = (f y).1 := hBase0
    have hSq : (f x).2 ^ 2 = (f y).2 ^ 2 := congrArg Prod.snd h
    rcases (complexSquare_eq_iff_signOrbit (f x).2 (f y).2).mp hSq with hz | hz
    · have hF : f y = f x := Prod.ext hBase.symm hz
      exact Or.inl (congrArg Subtype.val ((toricRealCylinderRayRawCoordinates_openEmbedding A a).injective hF))
    · have hF : f y = f (rayDomainSign a x) := by
        change toricRealCylinderRayRawCoordinates A a y = toricRealCylinderRayRawCoordinates A a (rayDomainSign a x)
        rw [toricRealCylinderRayRawCoordinates_sign A hr a x]
        exact Prod.ext hBase.symm hz
      exact Or.inr (congrArg Subtype.val ((toricRealCylinderRayRawCoordinates_openEmbedding A a).injective hF))
  · rintro (hy | hy)
    · have h : y = x := Subtype.ext hy
      rw [h]
    · have h : y = rayDomainSign a x := Subtype.ext hy
      rw [h]
      unfold toricRealCylinderRaySquareCoordinates
      rw [toricRealCylinderRayRawCoordinates_sign A hr a x]
      simp

/-- The square coordinates define open orbit charts including the real
fixed divisor. In these charts the sign quotient has no singularity. -/
def toricRealCylinderRayOrbitCoordinateData {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) :
    InvolutionOrbitCoordinateData (V := W × ℂ) toricRealCylinderSign toricRealCylinderSign_involutive :=
  { domain := toricRealCylinderRayDomain a
    coordinates := toricRealCylinderRaySquareCoordinates A a
    continuous := toricRealCylinderRaySquareCoordinates_continuous A a
    isOpenMap := toricRealCylinderRaySquareCoordinates_isOpenMap A a
    fibers := toricRealCylinderRaySquareCoordinates_fibers A hr a }

/-- Actual open partial homeomorphism on the quotient near a fixed ray. -/
def toricRealCylinderRayOrbitChart {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) : OpenPartialHomeomorph Q (W × ℂ) :=
  (toricRealCylinderRayOrbitCoordinateData A hr a).chart toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x

theorem toricRealCylinderRayOrbitChart_source {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) :
    (toricRealCylinderRayOrbitChart A hr a x).source =
      toricRealCylinderOrbitProjection '' toricRealCylinderRayDomain a :=
  (toricRealCylinderRayOrbitCoordinateData A hr a).chart_source toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x

theorem toricRealCylinderRayOrbitChart_apply {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x y : toricRealCylinderRayDomain a) :
    toricRealCylinderRayOrbitChart A hr a x (toricRealCylinderOrbitProjection y.val) =
      toricRealCylinderRaySquareCoordinates A a y :=
  (toricRealCylinderRayOrbitCoordinateData A hr a).chart_apply toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x y

private theorem orbitChart_overlap_lift {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a b : RayChart r)
    (x : toricRealCylinderRayDomain a) (y : toricRealCylinderRayDomain b)
    (v : W × ℂ) (hv : v ∈ ((toricRealCylinderRayOrbitChart A hr a x).symm.trans
      (toricRealCylinderRayOrbitChart A hr b y)).source) :
    ∃ u : X, u ∈ toricRealCylinderRayDomain a ∧ u ∈ toricRealCylinderRayDomain b ∧
      toricRealCylinderOrbitProjection u = (toricRealCylinderRayOrbitChart A hr a x).symm v := by
  let c := toricRealCylinderRayOrbitChart A hr a x
  let d := toricRealCylinderRayOrbitChart A hr b y
  have hA : c.symm v ∈ c.source := c.map_target hv.1
  have hB : c.symm v ∈ d.source := hv.2
  rw [toricRealCylinderRayOrbitChart_source A hr a x] at hA
  rw [toricRealCylinderRayOrbitChart_source A hr b y] at hB
  obtain ⟨u, hu, he⟩ := hA
  obtain ⟨w, hw, he'⟩ := hB
  refine ⟨u, hu, ?_, he⟩
  have hEq := (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive u w).mp (he.trans he'.symm)
  rcases hEq with heq | heq
  · exact heq ▸ hw
  · have h := toricRealCylinderRayDomain_sign b ⟨w, hw⟩
    change toricRealCylinderSign w ∈ toricRealCylinderRayDomain b at h
    rw [heq, toricRealCylinderSign_involutive] at h
    exact h

set_option maxHeartbeats 10000000 in
/-- Overlapping square quotient charts of the same fixed divisor change
the base by its usual smooth divisor transition and the square coordinate
by the locally constant choice of identity or complex conjugation. -/
theorem toricRealCylinderRayOrbitChart_transition_formula {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a b : RayChart r)
    (x : toricRealCylinderRayDomain a) (y : toricRealCylinderRayDomain b)
    (v : W × ℂ) (hv : v ∈ ((toricRealCylinderRayOrbitChart A hr a x).symm.trans
      (toricRealCylinderRayOrbitChart A hr b y)).source) :
    let p := (toricRealRayDivisorChart r a).symm v.1
    p ∈ (toricRealRayDivisorChart r a).source ∧ p ∈ (toricRealRayDivisorChart r b).source ∧
      ((toricRealCylinderRayOrbitChart A hr a x).symm.trans (toricRealCylinderRayOrbitChart A hr b y)) v =
        ((toricRealRayDivisorChart r b) p,
          if A.normalizedTransition a b p = 1 then v.2 else star v.2) := by
  let c := toricRealCylinderRayOrbitChart A hr a x
  let d := toricRealCylinderRayOrbitChart A hr b y
  let ca := A.normalizedChart a
  let cb := A.normalizedChart b
  let da := toricRealRayDivisorChart r a
  let db := toricRealRayDivisorChart r b
  obtain ⟨u, hu, hu', he⟩ := orbitChart_overlap_lift A hr a b x y v hv
  let xa : toricRealCylinderRayDomain a := ⟨u, hu⟩
  let xb : toricRealCylinderRayDomain b := ⟨u, hu'⟩
  let q := rayDomainPoint a xa
  have hQ : rayDomainPoint b xb = q := rfl
  let p := toricRealRayProjection r q
  have hca : q ∈ ca.source := rayDomainPoint_mem_normalizedChart A a xa
  have hcb : q ∈ cb.source := hQ ▸ rayDomainPoint_mem_normalizedChart A b xb
  have hpa : p ∈ da.source := by
    have h := ca.map_source hca
    rw [A.normalizedChart_target] at h
    exact h
  have hpb : p ∈ db.source := by
    have h := cb.map_source hcb
    rw [A.normalizedChart_target] at h
    exact h
  have hCoordA : toricRealCylinderRaySquareCoordinates A a xa = v := by
    rw [← toricRealCylinderRayOrbitChart_apply A hr a x xa]
    change c (toricRealCylinderOrbitProjection u) = v
    rw [he]
    exact c.right_inv hv.1
  have hCoordB : toricRealCylinderRaySquareCoordinates A b xb = (c.symm.trans d) v := by
    rw [← toricRealCylinderRayOrbitChart_apply A hr b y xb]
    change d (toricRealCylinderOrbitProjection u) = d (c.symm v)
    rw [he]
  have hBaseA : da p = v.1 := congrArg (fun z : W × ℂ => z.1) hCoordA
  have hBaseB : db p = ((c.symm.trans d) v).1 := by
    have hB := congrArg (fun z : W × ℂ => z.1) hCoordB
    change db (toricRealRayProjection r (rayDomainPoint b xb)) = _ at hB
    rwa [hQ] at hB
  have hP : da.symm v.1 = p := by rw [← hBaseA, da.left_inv hpa]
  have hTransition := A.normalizedTransition_formula a b q hca hcb
  let za := Complex.equivRealProdCLM.symm (u.2.val, (ca q).2)
  let zb := Complex.equivRealProdCLM.symm (u.2.val, (cb q).2)
  have hZa : za ^ 2 = v.2 := congrArg (fun z : W × ℂ => z.2) hCoordA
  have hZb : zb ^ 2 = ((c.symm.trans d) v).2 := by
    have hB := congrArg (fun z : W × ℂ => z.2) hCoordB
    change (Complex.equivRealProdCLM.symm (u.2.val, (cb (rayDomainPoint b xb)).2)) ^ 2 = _ at hB
    rwa [hQ] at hB
  change da.symm v.1 ∈ da.source ∧ da.symm v.1 ∈ db.source ∧
    (c.symm.trans d) v = (db (da.symm v.1), if A.normalizedTransition a b (da.symm v.1) = 1 then v.2 else star v.2)
  rw [hP]
  refine ⟨hpa, hpb, Prod.ext hBaseB.symm ?_⟩
  rcases A.normalizedTransition_eq_one_or_neg_one a b p hpa hpb with hSign | hSign
  · have hNorm : (cb q).2 = (ca q).2 := by
      change (cb q).2 = A.normalizedTransition a b p * (ca q).2 at hTransition
      rwa [hSign, one_mul] at hTransition
    have hEq : zb = za := by change Complex.equivRealProdCLM.symm (_, (cb q).2) = _; rw [hNorm]
    rw [hSign, if_pos rfl, ← hZb, hEq, hZa]
  · have hNorm : (cb q).2 = -(ca q).2 := by
      change (cb q).2 = A.normalizedTransition a b p * (ca q).2 at hTransition
      rwa [hSign, neg_one_mul] at hTransition
    have hEq : zb = star za := by
      apply Complex.ext
      · rfl
      · change (cb q).2 = -(ca q).2
        exact hNorm
    rw [hSign, if_neg (by norm_num : (-1 : ℝ) ≠ 1), ← hZb, hEq, complexSquare_conj_equivariant, hZa]

set_option maxHeartbeats 8000000 in
/-- The square quotient charts along each of the fixed divisors have
smooth coordinate transitions across their branch locus. -/
theorem toricRealCylinderRayOrbitChart_transition_contDiffOn {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a b : RayChart r)
    (x : toricRealCylinderRayDomain a) (y : toricRealCylinderRayDomain b) :
    ContDiffOn ℝ ∞ ((toricRealCylinderRayOrbitChart A hr a x).symm.trans
      (toricRealCylinderRayOrbitChart A hr b y))
      ((toricRealCylinderRayOrbitChart A hr a x).symm.trans
      (toricRealCylinderRayOrbitChart A hr b y)).source := by
  let c := toricRealCylinderRayOrbitChart A hr a x
  let d := toricRealCylinderRayOrbitChart A hr b y
  let da := toricRealRayDivisorChart r a
  let db := toricRealRayDivisorChart r b
  let S := (c.symm.trans d).source
  intro v hv
  have hvS : v ∈ S := hv
  let p := da.symm v.1
  obtain ⟨hpa, hpb, hFormula⟩ := toricRealCylinderRayOrbitChart_transition_formula A hr a b x y v hv
  have hBase : ContDiffAt ℝ ∞ (fun w : W × ℂ => db (da.symm w.1)) v :=
    (toricRealRayDivisorChart_transition_contDiffAt r a b v.1 hpb).comp v contDiff_fst.contDiffAt
  let F (w : W × ℂ) := (db (da.symm w.1), if A.normalizedTransition a b p = 1 then w.2 else star w.2)
  have hF : ContDiffAt ℝ ∞ F v := by
    by_cases h : A.normalizedTransition a b p = 1
    · exact hBase.prodMk (by simpa only [h, if_true] using (contDiff_snd.contDiffAt :
        ContDiffAt ℝ ∞ (Prod.snd : W × ℂ → ℂ) v))
    · have hC : ContDiffAt ℝ ∞ (fun w : W × ℂ => star w.2) v :=
        Complex.conjCLE.contDiff.contDiffAt.comp v contDiff_snd.contDiffAt
      have h' : ContDiffAt ℝ ∞ (fun w : W × ℂ => if A.normalizedTransition a b p = 1 then w.2 else star w.2) v := by
        simp only [h, if_false]
        exact hC
      exact hBase.prodMk h'
  have hDa : Continuous da.symm := continuousOn_univ.mp (by
    have h := da.symm.continuousOn
    change ContinuousOn da.symm da.target at h
    rw [show da.target = univ from rfl] at h
    exact h)
  have hNear := (hDa.comp continuous_fst).continuousAt.eventually
    (A.normalizedTransition_eventually_const a b p hpa hpb)
  have hEq : (c.symm.trans d) =ᶠ[𝓝[S] v] F := by
    filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with w hw hW
    have h := (toricRealCylinderRayOrbitChart_transition_formula A hr a b x y w hw).2.2
    change (c.symm.trans d) w = (db (da.symm w.1),
      if A.normalizedTransition a b (da.symm w.1) = 1 then w.2 else star w.2) at h
    have hSign : A.normalizedTransition a b (da.symm w.1) = A.normalizedTransition a b p := hW.2.2
    rw [h, hSign]
  exact hF.contDiffWithinAt.congr_of_eventuallyEq hEq hFormula

private abbrev U := Fin 3 → ℝ

private def rayRawBaseCoordinates {r : Fin 6} (a : RayChart r) (z : U) : W :=
  (realRayCoordinateSplit a.val.2 (realRayScaleCoordinates a.val.2 0 z)).2

private theorem rayRawBaseCoordinates_contDiff {r : Fin 6} (a : RayChart r) :
    ContDiff ℝ ∞ (rayRawBaseCoordinates a) := by
  have hScale : ContDiff ℝ ∞ (realRayScaleCoordinates a.val.2 0) := by
    apply contDiff_pi.mpr
    intro j
    by_cases h : j = a.val.2
    · simp only [realRayScaleCoordinates, h, ite_true, zero_mul]
      exact contDiff_const
    · simp only [realRayScaleCoordinates, h, ite_false]
      exact (ContinuousLinearMap.proj j : U →L[ℝ] ℝ).contDiff
  exact contDiff_snd.comp ((realRayCoordinateSplit a.val.2).contDiff.comp hScale)

private theorem rayFactor_chart_contDiff {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContDiff ℝ ∞ (fun z => A.factor a ((toricRealRayDivisorChart r a).symm z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hp : (toricRealRayDivisorChart r a).symm z ∈ (toricRealRayDivisorChart r a).source :=
    (toricRealRayDivisorChart r a).map_target (by simp)
  have hPos := A.coefficient_pos a _ hp
  have hSmooth := (A.coefficient_contDiff a).contDiffAt (x := z)
  exact (Real.contDiffAt_sqrt (ne_of_gt hPos)).comp z hSmooth

/-- The raw ray coordinates are given by a smooth expression in the
ordinary real vertex coordinates and the real cylinder time. -/
def toricRealCylinderRayAffineCoordinates {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (v : ℝ × U) : W × ℂ :=
  let b := rayRawBaseCoordinates a v.2
  let p := (toricRealRayDivisorChart r a).symm b
  (b, Complex.equivRealProdCLM.symm (v.1, A.factor a p * v.2 a.val.2))

theorem toricRealCylinderRayAffineCoordinates_contDiff {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContDiff ℝ ∞ (toricRealCylinderRayAffineCoordinates A a) := by
  have hb : ContDiff ℝ ∞ (fun v : ℝ × U => rayRawBaseCoordinates a v.2) :=
    (rayRawBaseCoordinates_contDiff a).comp contDiff_snd
  have hF : ContDiff ℝ ∞ (fun v : ℝ × U =>
      A.factor a ((toricRealRayDivisorChart r a).symm (rayRawBaseCoordinates a v.2))) :=
    (rayFactor_chart_contDiff A a).comp hb
  have hNormal : ContDiff ℝ ∞ (fun v : ℝ × U => v.2 a.val.2) :=
    (ContinuousLinearMap.proj a.val.2 : U →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact hb.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_fst.prodMk (hF.mul hNormal)))

/-- The explicit smooth affine formula agrees with the raw cylinder coordinates on their actual open domain. -/
theorem toricRealCylinderRayAffineCoordinates_eq {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (x : toricRealCylinderRayDomain a) :
    toricRealCylinderRayRawCoordinates A a x =
      toricRealCylinderRayAffineCoordinates A a (x.val.2.val, toricRealVertexChart a.val.1 x.val.1) := by
  let q := rayDomainPoint a x
  let p := toricRealRayProjection r q
  let z := toricRealVertexChart a.val.1 x.val.1
  let d := toricRealRayDivisorChart r a
  have hp : p ∈ d.source :=
    (toricRealRayProjection_mem_chart_iff r a.val.1 a.val.2 a.property q).mpr x.property.1
  have hP : p.val = toricRealVertexMap a.val.1 (realRayScaleCoordinates a.val.2 0 z) :=
    toricRealRayProjection_chart r a.val.1 a.val.2 a.property q x.property.1
  have hCoords : d p = rayRawBaseCoordinates a z := by
    rw [toricRealRayDivisorChart_apply]
    change (realRayCoordinateSplit a.val.2 (toricRealVertexChart a.val.1 p.val)).2 = _
    rw [hP]
    have hC : toricRealVertexChart a.val.1 (toricRealVertexMap a.val.1
        (realRayScaleCoordinates a.val.2 0 z)) = realRayScaleCoordinates a.val.2 0 z :=
      (toricRealVertexChart a.val.1).right_inv (by simp)
    rw [hC]
    rfl
  have hBack : d.symm (rayRawBaseCoordinates a z) = p := by rw [← hCoords, d.left_inv hp]
  change (d (A.normalizedChart a q).1, Complex.equivRealProdCLM.symm (x.val.2.val, (A.normalizedChart a q).2)) = _
  rw [A.normalizedChart_apply]
  change (d p, Complex.equivRealProdCLM.symm (x.val.2.val, A.factor a p * z a.val.2)) =
    (rayRawBaseCoordinates a z, Complex.equivRealProdCLM.symm (x.val.2.val,
      A.factor a (d.symm (rayRawBaseCoordinates a z)) * z a.val.2))
  rw [hCoords, hBack]

private def rayInsertNormal (k : Fin 3) (z : U) (t : ℝ) : U := fun j => if j = k then t else z j

private theorem rayInsertNormal_contDiff (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : U × ℝ => rayInsertNormal k p.1 p.2) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = k
  · simp only [rayInsertNormal, h, ite_true]
    exact contDiff_snd
  · simp only [rayInsertNormal, h, ite_false]
    exact (ContinuousLinearMap.proj j : U →L[ℝ] ℝ).contDiff.comp contDiff_fst

/-- The inverse raw chart, written in ordinary time and toric affine coordinates.
It extends smoothly to all pairs of real base coordinates and complex normals. -/
def toricRealCylinderRayAffineInverse {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (u : W × ℂ) : ℝ × U :=
  (u.2.re, rayInsertNormal a.val.2 (realRayDivisorCoordinateInclusion a.val.2 u.1)
    (u.2.im / A.factor a ((toricRealRayDivisorChart r a).symm u.1)))

theorem toricRealCylinderRayAffineInverse_contDiff {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContDiff ℝ ∞ (toricRealCylinderRayAffineInverse A a) := by
  have hBase : ContDiff ℝ ∞ (fun u : W × ℂ => realRayDivisorCoordinateInclusion a.val.2 u.1) :=
    ((realRayCoordinateSplit a.val.2).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).comp contDiff_fst
  have hFactor : ContDiff ℝ ∞ (fun u : W × ℂ => A.factor a ((toricRealRayDivisorChart r a).symm u.1)) :=
    (rayFactor_chart_contDiff A a).comp contDiff_fst
  have hNZ (u : W × ℂ) : A.factor a ((toricRealRayDivisorChart r a).symm u.1) ≠ 0 :=
    ne_of_gt (A.factor_pos a _ ((toricRealRayDivisorChart r a).map_target (by simp)))
  have hNormal := (Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : W × ℂ → ℂ))).div hFactor hNZ
  exact (Complex.reCLM.contDiff.comp contDiff_snd).prodMk
    ((rayInsertNormal_contDiff a.val.2).comp (hBase.prodMk hNormal))

/-- The actual inverse of the raw cylinder chart has exactly the advertised
ordinary real time and affine toric coordinates. -/
theorem toricRealCylinderRayRawInverse_affineCoordinates {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (u : toricRealCylinderRayRawTarget) :
    let p := (toricRealCylinderRayRawHomeomorph A a).symm u
    (p.val.2.val, toricRealVertexChart a.val.1 p.val.1) = toricRealCylinderRayAffineInverse A a u.val := by
  let p := (toricRealRayDivisorChart r a).symm u.val.1
  let z := realRayDivisorCoordinateInclusion a.val.2 u.val.1
  have h : p.val = toricRealVertexMap a.val.1 z := toricRealRayDivisorChart_inverse_coe r a u.val.1
  have hC : toricRealVertexChart a.val.1 p.val = z := by
    rw [h]
    exact (toricRealVertexChart a.val.1).right_inv (by simp)
  let t := u.val.2.im / A.factor a p
  change (u.val.2.re, toricRealVertexChart a.val.1 (toricRealVertexMap a.val.1
    (rayInsertNormal a.val.2 (toricRealVertexChart a.val.1 p.val) t))) =
      (u.val.2.re, rayInsertNormal a.val.2 z t)
  rw [hC]
  exact Prod.ext rfl ((toricRealVertexChart a.val.1).right_inv (by simp))

/-- Zero complex normal coordinate in a fixed-ray patch means the
point is actually fixed by the full cylinder involution. -/
theorem toricRealCylinderRayRawCoordinates_zero_normal_fixed {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a)
    (h : (toricRealCylinderRayRawCoordinates A a x).2 = 0) : toricRealCylinderSign x.val = x.val := by
  let q := rayDomainPoint a x
  have hT : x.val.2.val = 0 := congrArg Complex.re h
  have hN : (A.normalizedChart a q).2 = 0 := congrArg Complex.im h
  have hSq := A.normalizedChart_squared a q (rayDomainPoint_mem_normalizedChart A a x)
  rw [hN, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hSq
  have hD := (A.squared_eq_zero_iff q).mp hSq
  apply Prod.ext
  · exact toricRealSignInvolution_fixedRay r hr ⟨q.val, hD⟩
  · apply Subtype.ext
    change -x.val.2.val = x.val.2.val
    rw [hT, neg_zero]

end

end Uniruledness.AbelianCover
