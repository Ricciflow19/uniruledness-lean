import Uniruledness.AbelianCover.ToricCurveCodimensionCompleteness

/-!
# The geometric Chow groups exhaust the genuine codimension cycle groups of the threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance codimensionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance codimensionProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance codimensionNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The specialization order of the actual toric scheme has Krull
dimension exactly three. -/
theorem toricScheme_orderKrullDim_three : Order.krullDim (toricScheme K) = 3 := by
  rw [Order.krullDim_eq_iSup_coheight]
  apply le_antisymm
  · apply iSup_le
    intro x
    exact WithBot.coe_le_coe.mpr (toricPoint_coheight_le_three K x)
  · have h := le_iSup (fun x : toricScheme K => (coheight x : WithBot ℕ∞)) (toricFixedPoint K 0)
    rw [toricPoint_closed_coheight_three K _ (toricFixedPoint_isClosed K 0)] at h
    exact h

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An actual integral closed surface has a point of codimension
two, by a maximal ideal of a nonempty affine chart. -/
theorem toricIntegralClosedSurface_exists_coheight_two (S : ToricIntegralClosedSurface K) :
    ∃ x : S.toScheme, coheight x = 2 := by
  letI := S.integral
  letI := S.noetherian
  letI := S.proper K
  let g := S.inclusion ≫ toricStructureMap K
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    S.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint S.toScheme)) isOpen_univ
  have hRange : genericPoint S.toScheme ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨p,hp⟩ := hRange
  let A := Γ(S.toScheme,U)
  let j := hU.fromSpec
  letI : Nonempty U := ⟨⟨genericPoint S.toScheme,hx⟩⟩
  letI : Nonempty (Spec A) := ⟨p⟩
  letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
  have hLoc : LocallyOfFiniteType (Spec.map (Spec.preimage (j ≫ g))) := by
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLoc)
  have hA : Algebra.trdeg K A = (2 : Cardinal.{u}) := (affineChart_trdeg_eq_functionField K g j).trans S.trdeg_eq_two
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let q : Spec A := ⟨m,hm.isPrime⟩
  have hq : IsClosed ({q} : Set (Spec A)) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hm
  exact ⟨j q,(coheight_eq_of_isOpenImmersion j).trans
    (finiteTypeDomain_closedPoint_coheight_eq_trdeg K A 2 hA q hq)⟩

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generic image of every genuine integral closed surface is
an ambient codimension-one point. -/
theorem toricIntegralClosedSurface_genericImage_coheight_one (S : ToricIntegralClosedSurface K) :
    letI := S.integral
    coheight (S.inclusion (genericPoint S.toScheme)) = 1 := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  let y := S.inclusion (genericPoint S.toScheme)
  obtain ⟨x,hx⟩ := toricIntegralClosedSurface_exists_coheight_two K S
  obtain ⟨v,hv,hSp⟩ := schemePoint_exists_codimOne_generalization x hx
  have hxlt : x < v := by
    refine ⟨Scheme.le_iff_specializes.mpr hSp,fun hrev => ?_⟩
    have he := inseparable_iff_eq.mp (hSp.antisymm (Scheme.le_iff_specializes.mp hrev))
    rw [he,hx] at hv
    norm_num at hv
  have hvlt : v < genericPoint S.toScheme := by
    have hle := integralScheme_le_genericPoint S.toScheme v
    refine ⟨hle,fun hrev => S.codimOne_not_generic K v hv ?_⟩
    exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm (Scheme.le_iff_specializes.mp hle))
  have hmono : StrictMono S.inclusion := finiteSchemeMap_strictMono S.inclusion
  have h1 := coheight_add_one_le (hmono hvlt)
  have h2 := coheight_add_one_le (hmono hxlt)
  have hBound : coheight y + 1 + 1 ≤ 3 := by
    calc
      _ ≤ coheight (S.inclusion v) + 1 := add_le_add_left h1 1
      _ ≤ 3 := h2.trans (toricPoint_coheight_le_three K (S.inclusion x))
  have hNoZero : coheight y ≠ 0 := by
    intro he
    have hGen := (toricPoint_coheight_zero_iff K y).mp he
    have hr : Set.range S.inclusion = Set.univ := by
      rw [closedImmersion_range_eq_genericClosure S.inclusion]
      change closure ({y} : Set (toricScheme K)) = Set.univ
      rw [hGen,(genericPoint_spec (toricScheme K)).def]
    letI : Surjective S.inclusion := ⟨fun z => by
      have hz : z ∈ Set.range S.inclusion := hr.symm ▸ Set.mem_univ z
      exact hz⟩
    letI : IsIso S.inclusion := isIso_of_isClosedImmersion_of_surjective _
    have hFixed : toricFixedPoint K 0 ∈ Set.range S.inclusion := hr.symm ▸ Set.mem_univ _
    obtain ⟨q,hq⟩ := hFixed
    have hq3 := toricPoint_closed_coheight_three K _ (toricFixedPoint_isClosed K 0)
    rw [← hq,coheight_eq_of_isOpenImmersion S.inclusion] at hq3
    have hb := S.coheight_le_two K q
    rw [hq3] at hb
    norm_num at hb
  have hFin : coheight y ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (toricPoint_coheight_le_three K y)
  change coheight y = 1
  change coheight y + 1 + 1 ≤ 3 at hBound
  lift coheight y to ℕ using hFin with n
  norm_cast at hBound hNoZero ⊢
  omega

/-- Algebraic cycles supported at all points of the indicated
codimension, with arbitrary integer coefficients. -/
def toricCodimensionCycles (k : ℕ) : AddSubgroup (AlgebraicCycle (toricScheme K) ℤ) where
  carrier := {D | ∀ x : toricScheme K, D x ≠ 0 → coheight x = k}
  zero_mem' := by intro x hx; exact (hx rfl).elim
  add_mem' := by
    intro D E hD hE x hx
    by_cases h : D x = 0
    · apply hE x
      intro he
      apply hx
      change D x + E x = 0
      rw [h,he,add_zero]
    · exact hD x h
  neg_mem' := by
    intro D hD x hx
    apply hD x
    intro he
    apply hx
    change -D x = 0
    rw [he,neg_zero]

/-- The one-cycle group is exactly the group of all codimension-two
cycles on the actual threefold. -/
theorem toricGeometricCurveCycles_eq_codimension :
    toricGeometricCurveCycles K = toricCodimensionCycles K 2 := by
  ext D
  change (∀ x, D x ≠ 0 → toricCurvePoint K x) ↔ (∀ x, D x ≠ 0 → coheight x = 2)
  simp_rw [toricCurvePoint_iff_coheight_two K]

/-- The full zero-cycle group is exactly the codimension-three
cycle group. -/
theorem toricGeometricZeroCycles_eq_codimension :
    geometricZeroCycles (toricScheme K) = toricCodimensionCycles K 3 := by
  ext D
  change (∀ x, D x ≠ 0 → IsClosed ({x} : Set (toricScheme K))) ↔ (∀ x, D x ≠ 0 → coheight x = 3)
  constructor
  · intro h x hx
    exact toricPoint_closed_coheight_three K x (h x hx)
  · intro h x hx
    exact schemePoint_closed_of_coheight_max 3 (toricPoint_coheight_le_three K) x (h x hx)

/-- Codimension-one cycles are the actual Weil divisors. -/
theorem toricWeilCycles_eq_codimension :
    AlgebraicCycle.weilDivisors (toricScheme K) ℤ = toricCodimensionCycles K 1 := by
  ext D
  rw [AlgebraicCycle.mem_weilDivisors]
  rfl

/-- The fundamental cycle is the single generic point with coefficient one. -/
def toricFundamentalCycle : toricCodimensionCycles K 0 := by
  classical
  refine ⟨Function.locallyFinsuppWithin.single (genericPoint (toricScheme K)) 1,?_⟩
  intro y hy
  by_cases h : y = genericPoint (toricScheme K)
  · exact (toricPoint_coheight_zero_iff K y).mpr h
  · exact (hy (by simp [Function.locallyFinsuppWithin.single_apply,h])).elim

/-- The entire top-dimensional cycle group is generated freely by
the actual fundamental cycle, with no additional components. -/
def toricFundamentalCycleEquiv : toricCodimensionCycles K 0 ≃+ ℤ where
  toFun D := D.val (genericPoint (toricScheme K))
  invFun n := n • toricFundamentalCycle K
  left_inv D := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    by_cases h : x = genericPoint (toricScheme K)
    · subst x
      simp [toricFundamentalCycle,Function.locallyFinsuppWithin.coe_zsmul,Function.locallyFinsuppWithin.single_apply]
    · have h0 : D.val x = 0 := by
        by_contra hne
        exact h ((toricPoint_coheight_zero_iff K x).mp (D.property x hne))
      simp [toricFundamentalCycle,Function.locallyFinsuppWithin.coe_zsmul,Function.locallyFinsuppWithin.single_apply,h,h0]
  right_inv n := by simp [toricFundamentalCycle,Function.locallyFinsuppWithin.coe_zsmul,Function.locallyFinsuppWithin.single_apply]
  map_add' D E := rfl

/-- There are no nonzero cycles of codimension greater than three. -/
theorem toricCodimensionCycles_eq_bot_of_gt_three (k : ℕ) (hk : 3 < k) :
    toricCodimensionCycles K k = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro D hD
  change D = 0
  apply Function.locallyFinsuppWithin.ext
  intro x
  change D x = 0
  by_contra h
  have he := hD x h
  have hLe := toricPoint_coheight_le_three K x
  rw [he] at hLe
  exact (not_le_of_gt (show (3 : ℕ∞) < k by exact_mod_cast hk)) hLe

end

end Uniruledness.AbelianCover
