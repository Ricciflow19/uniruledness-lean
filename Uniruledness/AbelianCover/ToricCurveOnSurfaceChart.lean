import Uniruledness.AbelianCover.ToricRaySurfaceAffineChart

/-!
# A genuine closed integral curve meeting an affine surface chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- In a finite-type domain of transcendence degree two, a prime
quotient of transcendence degree one has height one. -/
theorem finiteTypeDomain_prime_height_one_of_trdeg_two_one
    (A : Type u) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (hA : Algebra.trdeg K A = (2 : Cardinal.{u})) (p : Ideal A) [p.IsPrime]
    (hTr : Algebra.trdeg K (A ⧸ p) = 1) : p.height = 1 := by
  have hp : p ≠ ⊥ := by
    intro he
    let f := Ideal.Quotient.mkₐ K p
    have hf : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr (by
      rw [show RingHom.ker f = p from Ideal.mk_ker,he])
    have h := trdeg_le_of_injective f hf
    rw [hA,hTr] at h
    norm_num at h
  have hMax : ¬p.IsMaximal := by
    intro h
    letI : p.IsMaximal := h
    have h0 := finiteType_maximalPrimeQuotient_trdeg_zero K A p
    rw [hTr] at h0
    norm_num at h0
  obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p (show p ≠ ⊤ from Ideal.IsPrime.ne_top ‹p.IsPrime›)
  letI : q.IsPrime := hq.isPrime
  have hqDim : q.height = 2 := by
    let x : Spec (CommRingCat.of A) := ⟨q,inferInstance⟩
    have hc : IsClosed ({x} : Set (Spec (CommRingCat.of A))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hq
    exact (idealHeight_eq_coheight _ x).trans (finiteTypeDomain_closedPoint_coheight_eq_trdeg K A 2 hA x hc)
  have hlt : p < q := lt_of_le_of_ne hpq (fun h => hMax (h.symm ▸ hq))
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hqDim] at h
  have h' : p.height + 1 ≤ 1 + 1 := h.trans (by norm_num)
  exact prime_height_one_of_nonzero_le_one p hp ((ENat.add_le_add_iff_right (by simp)).mp h')

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine curve with generic point on a specified integral
surface factors as an actual closed immersion into that surface. Its
prime in a ground-compatible affine surface chart has transcendence
degree one as a quotient algebra. -/
theorem toricCurvePoint_surfaceChart_quotient_trdeg_one
    (S : ToricIntegralClosedSurface K)
    {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    (l : Spec (CommRingCat.of A) ⟶ S.toScheme) [IsOpenImmersion l]
    (hGround : l ≫ (S.inclusion ≫ toricStructureMap K) =
      Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (q : Spec (CommRingCat.of A)) (C : ToricIntegralClosedCurve K)
    (hC : S.inclusion (l q) = C.genericImage K) :
    Algebra.trdeg K (A ⧸ q.asIdeal) = 1 := by
  letI := S.integral
  letI := S.closedImmersion
  letI := S.noetherian
  letI := C.integral
  letI := C.closedImmersion
  have hRange : Set.range C.inclusion ⊆ Set.range S.inclusion := by
    rw [closedImmersion_range_eq_genericClosure C.inclusion]
    exact closure_minimal (Set.singleton_subset_iff.mpr ⟨l q,hC⟩)
      S.inclusion.isClosedEmbedding.isClosed_range
  obtain ⟨c,hc⟩ := closedImmersion_exists_lift_of_range_subset S.inclusion C.inclusion hRange
  letI : IsClosedImmersion (c ≫ S.inclusion) := hc.symm ▸ inferInstanceAs (IsClosedImmersion C.inclusion)
  letI : IsClosedImmersion c := IsClosedImmersion.of_comp c S.inclusion
  have hq : l q = c (genericPoint C.toScheme) := by
    apply S.inclusion.isClosedEmbedding.injective
    exact hC.trans (congrArg (fun f : C.toScheme ⟶ toricScheme K => f (genericPoint C.toScheme)) hc).symm
  obtain ⟨d,hd,hComp⟩ := exists_integralClosedImmersion_affinePrimeQuotientChart c q l hq
  letI : IsOpenImmersion d := hd
  letI : Nonempty (Spec (CommRingCat.of (A ⧸ q.asIdeal))) :=
    ⟨genericPoint (Spec (CommRingCat.of (A ⧸ q.asIdeal)))⟩
  have hMap : d ≫ (C.inclusion ≫ toricStructureMap K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (A ⧸ q.asIdeal))) := by
    rw [← hc,Category.assoc c,← Category.assoc d,hComp,Category.assoc,hGround]
    exact specMap_algHom_comp_ground K (Ideal.Quotient.mkₐ K q.asIdeal)
  have hTr := affineChart_trdeg_eq_functionField K (C.inclusion ≫ toricStructureMap K) d
  rw [hMap,Spec.preimage_map] at hTr
  exact hTr.trans (C.trdeg_eq_one K)

end

end Uniruledness.AbelianCover
