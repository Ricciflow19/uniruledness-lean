import Uniruledness.AbelianCover.AffineFieldPoints
import Uniruledness.AppendixA.AffineSheafLocalization
import Uniruledness.AppendixA.ComplexPolynomialCoordinates

/-!
# Holomorphic evaluation of regular functions on affine opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

variable {R : Type} [CommRing R]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex point of an affine open has a neighborhood in any
holomorphic family of base evaluations that lifts uniquely to the open.
Each regular function of the open admits a holomorphic evaluation germ. -/
theorem affineOpen_evaluation_has_analyticGerm_and_lifts (B : CommRingCat)
    (f : R →+* B) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    (v : E → R →+* ℂ) (z : E) (hv : ∀ r, AnalyticAt ℂ (fun y => v y r) z)
    (q : B →+* ℂ) (hq : q.comp f = v z) (b : B) :
    ∃ F : E → ℂ, AnalyticAt ℂ F z ∧
      ∀ᶠ y in 𝓝 z, (∃! e : B →+* ℂ, e.comp f = v y) ∧
        ∀ e : B →+* ℂ, e.comp f = v y → F y = e b := by
  let j := Spec.map (CommRingCat.ofHom f)
  have hIn : affineFieldPoint (v z) ∈ j.opensRange := by
    refine ⟨affineFieldPoint q, ?_⟩
    change j (affineFieldPoint q) = affineFieldPoint (v z)
    rw [affineFieldPoint_comp, hq]
  obtain ⟨_, ⟨a, rfl⟩, ha, hSub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (j.opensRange.isOpen.mem_nhds hIn)
  let D := Localization.Away a
  let loc := principalOpenInclusion (CommRingCat.of R) a
  have hRange : range loc ⊆ range j := by
    have hLoc : range loc = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
      rw [← Scheme.Hom.coe_opensRange loc, Scheme.Hom.opensRange_localizationAway]
    rw [hLoc]
    exact hSub
  let l := IsOpenImmersion.lift j loc hRange
  have hl : l ≫ j = loc := IsOpenImmersion.lift_fac _ _ _
  let g : B →+* D := (Spec.preimage l).hom
  have hG : g.comp f = algebraMap R D := by
    have h := congrArg Spec.preimage hl
    change Spec.preimage (l ≫ Spec.map (CommRingCat.ofHom f)) =
      Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap R D))) at h
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
    exact congrArg CommRingCat.Hom.hom h
  obtain ⟨n, u, hFrac⟩ := IsLocalization.Away.surj a (g b)
  let den (y : E) : ℂ := v y a
  let num (y : E) : ℂ := v y u
  have ha' : affineFieldPoint (v z) ∈ PrimeSpectrum.basicOpen a := ha
  have hDen : den z ≠ 0 := (affineFieldPoint_mem_basicOpen (v z) a).mp ha'
  have hA : AnalyticAt ℂ den z := hv a
  have hU : AnalyticAt ℂ num z := hv u
  refine ⟨fun y => num y / den y ^ n, hU.div (hA.pow n) (pow_ne_zero n hDen), ?_⟩
  filter_upwards [hA.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hDen)] with y hy
  let ev : R →+* ℂ := v y
  have hu : IsUnit (ev a) := isUnit_iff_ne_zero.mpr hy
  let evD : D →+* ℂ := IsLocalization.Away.lift a (g := ev) hu
  have hLift (r : R) : evD (algebraMap R D r) = ev r :=
    IsLocalization.Away.lift_eq a hu r
  have hRestriction : (evD.comp g).comp f = v y := by
    rw [RingHom.comp_assoc, hG]
    exact RingHom.ext hLift
  have hUnique (e : B →+* ℂ) (he : e.comp f = v y) : evD.comp g = e := by
    have hMap : Spec.map (CommRingCat.ofHom (evD.comp g)) ≫ j =
        Spec.map (CommRingCat.ofHom e) ≫ j := by
      change Spec.map (CommRingCat.ofHom (evD.comp g)) ≫ Spec.map (CommRingCat.ofHom f) =
        Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom f)
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, hRestriction, he]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp hMap))
  refine ⟨⟨evD.comp g, hRestriction, fun e he => (hUnique e he).symm⟩, ?_⟩
  intro e he
  have hEval : evD (g b) = e b := DFunLike.congr_fun (hUnique e he) b
  have hFrac' := congrArg evD hFrac
  rw [map_mul, map_pow, hLift a, hLift u, hEval] at hFrac'
  exact (div_eq_iff (pow_ne_zero n hy)).mpr hFrac'.symm

/-- Evaluation of regular functions on an affine open is holomorphic
wherever the evaluations of the affine base ring are holomorphic. -/
theorem affineOpen_evaluation_has_analyticGerm (B : CommRingCat)
    (f : R →+* B) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    (v : E → R →+* ℂ) (z : E) (hv : ∀ r, AnalyticAt ℂ (fun y => v y r) z)
    (q : B →+* ℂ) (hq : q.comp f = v z) (b : B) :
    ∃ F : E → ℂ, AnalyticAt ℂ F z ∧
      ∀ᶠ y in 𝓝 z, ∀ e : B →+* ℂ, e.comp f = v y → F y = e b := by
  obtain ⟨F, hF, hLift⟩ := affineOpen_evaluation_has_analyticGerm_and_lifts B f v z hv q hq b
  exact ⟨F, hF, hLift.mono (fun _ h => h.2)⟩

/-- The evaluation of a regular function on an affine open of complex
affine space is holomorphic in the ordinary affine coordinates. -/
theorem complexAffineOpen_evaluation_has_analyticGerm {I : Type} [Fintype I] [DecidableEq I]
    (B : CommRingCat) (f : MvPolynomial I ℂ →+* B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    (q : B →+* ℂ) (z : I → ℂ) (hq : q.comp f = (MvPolynomial.aeval z).toRingHom) (b : B) :
    ∃ F : (I → ℂ) → ℂ, AnalyticAt ℂ F z ∧
      ∀ᶠ y in 𝓝 z, ∀ e : B →+* ℂ, e.comp f = (MvPolynomial.aeval y).toRingHom → F y = e b :=
  affineOpen_evaluation_has_analyticGerm B f (fun y => (MvPolynomial.aeval y).toRingHom)
    z (fun r => complexPolynomial_analyticAt r z) q hq b

end

end Uniruledness.AbelianCover
