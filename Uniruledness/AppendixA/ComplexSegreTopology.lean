import Uniruledness.AppendixA.ComplexProjectiveCompactness
import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology

/-!
# The complex Segre coordinate map in projective quotient topologies
-/

namespace Uniruledness.AppendixA

open Filter Set Topology
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

variable {I J : Type}

private abbrev P (I : Type) := ℙ ℂ (I → ℂ)
private abbrev V (I : Type) := {v : I → ℂ // v ≠ 0}

/-- The homogeneous products used by the Segre map. -/
def complexSegreCoordinates (v : I → ℂ) (w : J → ℂ) (a : I × J) : ℂ :=
  v a.1 * w a.2

private theorem exists_coordinate_ne_zero {T : Type} {v : T → ℂ} (hv : v ≠ 0) :
    ∃ i : T, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

theorem complexSegreCoordinates_ne_zero {v : I → ℂ} {w : J → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    complexSegreCoordinates v w ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero hv
  obtain ⟨j, hj⟩ := exists_coordinate_ne_zero hw
  intro h
  exact mul_ne_zero hi hj (congrFun h (i, j))

/-- The Segre map on ordinary complex projective spaces. -/
def complexSegreMap (p : P I × P J) : P (I × J) :=
  Projectivization.mk ℂ (complexSegreCoordinates p.1.rep p.2.rep)
    (complexSegreCoordinates_ne_zero p.1.rep_ne_zero p.2.rep_ne_zero)

set_option backward.isDefEq.respectTransparency false in
/-- The Segre coordinates can be computed using any nonzero
representatives of the two projective points. -/
theorem complexSegreMap_mk (v : I → ℂ) (w : J → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    complexSegreMap (Projectivization.mk ℂ v hv, Projectivization.mk ℂ w hw) =
      Projectivization.mk ℂ (complexSegreCoordinates v w) (complexSegreCoordinates_ne_zero hv hw) := by
  let q := Projectivization.mk ℂ v hv
  let r := Projectivization.mk ℂ w hw
  have hq : Projectivization.mk ℂ q.rep q.rep_ne_zero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep q
  have hr : Projectivization.mk ℂ r.rep r.rep_ne_zero = Projectivization.mk ℂ w hw :=
    Projectivization.mk_rep r
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hq
  obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hr
  have hA (i : I) : q.rep i = (a : ℂ) * v i := (congrFun ha i).symm
  have hB (j : J) : r.rep j = (b : ℂ) * w j := (congrFun hb j).symm
  change Projectivization.mk ℂ (complexSegreCoordinates q.rep r.rep) _ =
    Projectivization.mk ℂ (complexSegreCoordinates v w) _
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(a : ℂ) * (b : ℂ), ?_⟩
  funext k
  change (a : ℂ) * (b : ℂ) * (v k.1 * w k.2) = q.rep k.1 * r.rep k.2
  rw [hA, hB]
  ring

private theorem complexProjectivization_prodQuotient :
    IsQuotientMap (Prod.map (Projectivization.mk' ℂ : V I → P I)
      (Projectivization.mk' ℂ : V J → P J)) := by
  let q : V I → P I := Projectivization.mk' ℂ
  let r : V J → P J := Projectivization.mk' ℂ
  have hQ : IsOpenQuotientMap q := Projectivization.isOpenQuotientMap_mk'
  have hR : IsOpenQuotientMap r := Projectivization.isOpenQuotientMap_mk'
  have hOpen : IsOpenMap (Prod.map q r) := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    change 𝓝 (q x.1, r x.2) ≤ map (Prod.map q r) (𝓝 x)
    rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq']
    exact Filter.prod_mono ((isOpenMap_iff_nhds_le.mp hQ.isOpenMap) x.1)
      ((isOpenMap_iff_nhds_le.mp hR.isOpenMap) x.2)
  exact hOpen.isQuotientMap
    (hQ.continuous.prodMap hR.continuous) (hQ.surjective.prodMap hR.surjective)

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Segre coordinate map is continuous for the ordinary
projective quotient topologies. -/
theorem complexSegreMap_continuous : Continuous (complexSegreMap (I := I) (J := J)) := by
  apply (complexProjectivization_prodQuotient (I := I) (J := J)).continuous_iff.mpr
  have hT : Continuous (fun p : V I × V J => complexSegreCoordinates p.1.val p.2.val) := by
    apply continuous_pi
    intro k
    exact ((continuous_apply k.1).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply k.2).comp (continuous_subtype_val.comp continuous_snd))
  have hC := Projectivization.continuous_mk (K := ℂ) hT
    (fun p => complexSegreCoordinates_ne_zero p.1.property p.2.property)
  convert hC using 1
  funext p
  exact complexSegreMap_mk p.1.val p.2.val p.1.property p.2.property

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero row and column recover the two projective factors
of a Segre point. -/
theorem complexSegreMap_injective : Function.Injective (complexSegreMap (I := I) (J := J)) := by
  rintro ⟨q, r⟩ ⟨q', r'⟩ h
  unfold complexSegreMap at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have hEq (i : I) (j : J) : q.rep i * r.rep j = (a : ℂ) * (q'.rep i * r'.rep j) :=
    (congrFun ha (i, j)).symm
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero q.rep_ne_zero
  obtain ⟨j, hj⟩ := exists_coordinate_ne_zero r.rep_ne_zero
  apply Prod.ext
  · change q = q'
    rw [← Projectivization.mk_rep q, ← Projectivization.mk_rep q']
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(a : ℂ) * r'.rep j / r.rep j, ?_⟩
    funext k
    change ((a : ℂ) * r'.rep j / r.rep j) * q'.rep k = q.rep k
    field_simp [hj]
    linear_combination -hEq k j
  · change r = r'
    rw [← Projectivization.mk_rep r, ← Projectivization.mk_rep r']
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨(a : ℂ) * q'.rep i / q.rep i, ?_⟩
    funext k
    change ((a : ℂ) * q'.rep i / q.rep i) * r'.rep k = r.rep k
    field_simp [hi]
    linear_combination -hEq i k

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary complex projective space is Hausdorff. The inverse
image of its diagonal is given by the vanishing of all two-by-two
minors of the two representative vectors. -/
theorem complexProjectivization_t2Space (I : Type) : T2Space (P I) := by
  let q : V I → P I := Projectivization.mk' ℂ
  let Q := Prod.map q q
  have hQ : IsQuotientMap Q := complexProjectivization_prodQuotient
  apply t2_iff_isClosed_diagonal.mpr
  apply ((isQuotientMap_iff_isClosed.mp hQ).2 _).mpr
  have hSet : Q ⁻¹' diagonal (P I) =
      ⋂ i : I, ⋂ j : I, {p : V I × V I | p.1.val i * p.2.val j = p.2.val i * p.1.val j} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
    change q p.1 = q p.2 ↔ ∀ i j, p.1.val i * p.2.val j = p.2.val i * p.1.val j
    constructor
    · intro h i j
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
      have hA (k : I) : p.1.val k = (a : ℂ) * p.2.val k := (congrFun ha k).symm
      rw [hA i, hA j]
      ring
    · intro h
      obtain ⟨j, hj⟩ := exists_coordinate_ne_zero p.2.property
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨p.1.val j / p.2.val j, ?_⟩
      funext i
      change (p.1.val j / p.2.val j) * p.2.val i = p.1.val i
      field_simp [hj]
      linear_combination -h i j
  rw [hSet]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  have h₁ (k : I) : Continuous (fun p : V I × V I => p.1.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ (k : I) : Continuous (fun p : V I × V I => p.2.val k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_eq ((h₁ i).mul (h₂ j)) ((h₂ i).mul (h₁ j))

/-- In finite coordinates the complex Segre map is a closed
topological embedding. -/
theorem complexSegreMap_isClosedEmbedding [Fintype I] [Fintype J] :
    IsClosedEmbedding (complexSegreMap (I := I) (J := J)) := by
  letI := complexProjectivization_compactSpace I
  letI := complexProjectivization_compactSpace J
  letI := complexProjectivization_t2Space (I × J)
  exact complexSegreMap_continuous.isClosedEmbedding complexSegreMap_injective

end

end Uniruledness.AppendixA
