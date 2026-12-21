import Uniruledness.AbelianCover.ToricGeometricChowRing

/-!
# All codimension-two points and exactly those points represent genuine integral curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance curveCodimIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance curveCodimProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance curveCodimNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The only codimension-zero point of the actual integral threefold
is its generic point. -/
theorem toricPoint_coheight_zero_iff (x : toricScheme K) : coheight x = 0 ↔ x = genericPoint (toricScheme K) := by
  constructor
  · intro h
    have hle := integralScheme_le_genericPoint (toricScheme K) x
    exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp ((coheight_eq_zero.mp h) hle)).antisymm
      (Scheme.le_iff_specializes.mp hle))
  · rintro rfl
    exact coheight_eq_zero.mpr (fun y _ => integralScheme_le_genericPoint (toricScheme K) y)

set_option maxHeartbeats 12000000 in
/-- A point of codimension two has a generalization of exactly
codimension one. -/
theorem schemePoint_exists_codimOne_generalization {X : Scheme.{u}} (x : X) (hx : coheight x = 2) :
    ∃ y : X, coheight y = 1 ∧ y ⤳ x := by
  classical
  have hn : ¬coheight x ≤ 1 := by rw [hx]; decide
  have hSeries := mt coheight_le_iff.mpr hn
  push Not at hSeries
  obtain ⟨p,hp,hLen⟩ := hSeries
  have hLenNat : 1 < p.length := by exact_mod_cast hLen
  let i : Fin p.length := ⟨0,by omega⟩
  let j : Fin p.length := ⟨1,by omega⟩
  let y := p.toFun i.succ
  have h0 : p.head < y := p.step i
  have h1 : y < p.toFun j.succ := p.step j
  have hxy : x < y := lt_of_le_of_lt hp h0
  have hHi := coheight_add_one_le hxy
  rw [hx] at hHi
  have hLo : 1 ≤ coheight y := by
    have h := coheight_add_one_le h1
    exact (show (1 : ℕ∞) ≤ coheight (p.toFun j.succ) + 1 by exact le_add_left le_rfl).trans h
  have hFin : coheight y ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (2 : ℕ∞) ≠ ⊤)
    (le_trans le_self_add hHi)
  have hy : coheight y = 1 := by
    lift coheight y to ℕ using hFin with n
    norm_cast at hHi hLo ⊢
    omega
  exact ⟨y,hy,Scheme.le_iff_specializes.mp hxy.le⟩

/-- On the toric threefold the generalization is the generic point
of an actual prime-divisor surface. -/
theorem toricPoint_exists_primeDivisorGeneralization (x : toricScheme K) (hx : coheight x = 2) :
    ∃ y : toricScheme K, coheight y = 1 ∧ y ⤳ x := schemePoint_exists_codimOne_generalization x hx

/-- Every genuine codimension-two point gives an actual integral
closed curve, independently of the orbit stratum it belongs to. -/
theorem toricCurvePoint_of_coheight_two (x : toricScheme K) (hx : coheight x = 2) : toricCurvePoint K x := by
  obtain ⟨y,hy,hSp⟩ := toricPoint_exists_primeDivisorGeneralization K x hx
  let S := toricPrimeDivisorSurface K y hy
  have hRange : x ∈ Set.range S.inclusion := (toricPrimeDivisorSurface_mem_range_iff K y hy x).mpr hSp
  obtain ⟨z,rfl⟩ := hRange
  have hz : coheight z = 1 := (toricPrimeDivisorSurface_codimOne_iff K y hy z).mpr hx
  exact ⟨S.pointCurve K z hz,S.pointCurve_genericImage K z hz⟩

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic image of every actual integral one-dimensional
closed subscheme of the threefold has ambient codimension two. -/
theorem toricIntegralClosedCurve_genericImage_coheight_two (C : ToricIntegralClosedCurve K) :
    coheight (C.genericImage K) = 2 := by
  letI := C.integral
  letI := C.noetherian
  letI := C.closedImmersion
  let y := C.genericImage K
  obtain ⟨z,hz⟩ := C.hasNonGenericPoint
  have hzClosed : IsClosed ({z} : Set C.toScheme) := integralCurve_nonGeneric_isClosed C.toScheme C.coheight_le_one z hz
  have hClosed := C.inclusion.isClosedMap {z} hzClosed
  rw [Set.image_singleton] at hClosed
  have hZ : coheight (C.inclusion z) = 3 := toricPoint_closed_coheight_three K _ hClosed
  have hSp : y ⤳ C.inclusion z := ((genericPoint_spec C.toScheme).specializes (Set.mem_univ z)).map C.inclusion.continuous
  have hlt : C.inclusion z < y := by
    refine ⟨Scheme.le_iff_specializes.mpr hSp,fun hrev => hz ?_⟩
    apply C.inclusion.isClosedEmbedding.injective
    exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm hSp)
  have hHi := coheight_add_one_le hlt
  rw [hZ] at hHi
  have hNoZero : coheight y ≠ 0 := by
    intro h
    have hη := (toricPoint_coheight_zero_iff K y).mp h
    have hr : Set.range C.inclusion = Set.univ := by
      rw [closedImmersion_range_eq_genericClosure C.inclusion]
      change closure ({y} : Set (toricScheme K)) = Set.univ
      rw [hη,(genericPoint_spec (toricScheme K)).def]
    letI : Surjective C.inclusion := ⟨fun x => by
      have hx : x ∈ Set.range C.inclusion := hr.symm ▸ Set.mem_univ x
      exact hx⟩
    letI : IsIso C.inclusion := isIso_of_isClosedImmersion_of_surjective _
    have he : coheight (C.inclusion z) = coheight z := coheight_eq_of_isOpenImmersion C.inclusion
    rw [hZ] at he
    have hb := C.coheight_le_one z
    rw [← he] at hb
    norm_num at hb
  have hNoOne : coheight y ≠ 1 := by
    intro hy
    let S := toricPrimeDivisorSurface K y hy
    letI := S.integral
    letI := S.closedImmersion
    have hGen : S.inclusion (genericPoint S.toScheme) = y := toricPrimeDivisorSurface_generic K y hy
    have hr : Set.range C.inclusion = Set.range S.inclusion := by
      rw [closedImmersion_range_eq_genericClosure C.inclusion,closedImmersion_range_eq_genericClosure S.inclusion,hGen]
      rfl
    obtain ⟨i,hi⟩ := closedImmersion_exists_lift_of_range_subset S.inclusion C.inclusion hr.le
    letI : IsClosedImmersion (i ≫ S.inclusion) := hi.symm ▸ inferInstanceAs (IsClosedImmersion C.inclusion)
    letI : IsClosedImmersion i := IsClosedImmersion.of_comp i S.inclusion
    letI : Surjective i := ⟨fun q => by
      obtain ⟨p,hp⟩ := hr.symm ▸ Set.mem_range_self (f := S.inclusion) q
      refine ⟨p,S.inclusion.isClosedEmbedding.injective ?_⟩
      exact (congrArg (fun f : C.toScheme ⟶ toricScheme K => f p) hi).trans hp⟩
    letI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    have hI := i.isClosedMap {z} hzClosed
    rw [Set.image_singleton] at hI
    have hI2 := S.closedPoint_coheight_two K (i z) hI
    rw [coheight_eq_of_isOpenImmersion i] at hI2
    have hb := C.coheight_le_one z
    rw [hI2] at hb
    norm_num at hb
  have hFin : coheight y ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (toricPoint_coheight_le_three K y)
  change coheight y = 2
  lift coheight y to ℕ using hFin with n
  norm_cast at hHi hNoZero hNoOne ⊢
  omega

/-- The actual cycle group used for curves is the full codimension-two
cycle group. -/
theorem toricCurvePoint_iff_coheight_two (x : toricScheme K) : toricCurvePoint K x ↔ coheight x = 2 := by
  constructor
  · rintro ⟨C,rfl⟩
    exact toricIntegralClosedCurve_genericImage_coheight_two K C
  · exact toricCurvePoint_of_coheight_two K x

end

end Uniruledness.AbelianCover
