import Uniruledness.AbelianCover.ToricRealCylinderManifold
import Uniruledness.AbelianCover.ComplexQuadraticResolutionPuncturedQuotient

/-!
# Ordinary complex-pair coordinates at the isolated real toric fixed vertex
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped Topology ContDiff LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev U := Fin 3 → ℝ
private abbrev W := ℂ × ℂ

/-- The actual isolated fixed point of the cylinder, at its central time. -/
def toricRealCylinderIsolatedPoint : X := (toricRealSignIsolatedPoint, ⟨0, by norm_num⟩)

/-- The sign orbit of the isolated fixed vertex. -/
def toricRealCylinderIsolatedOrbit : Q := toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint

@[simp] theorem toricRealCylinderIsolatedPoint_fixed :
    toricRealCylinderSign toricRealCylinderIsolatedPoint = toricRealCylinderIsolatedPoint := by
  apply Prod.ext
  · exact toricRealSignIsolatedPoint_fixed
  · apply Subtype.ext
    exact neg_zero

/-- The last toric vertex chart, with time in the open cylinder interval. -/
def toricRealCylinderIsolatedDomain : Opens X :=
  ⟨{p | p.1 ∈ (toricRealVertexChart 7).source ∧ p.2.val ∈ Ioo (-1 : ℝ) 1},
    ((toricRealVertexChart 7).open_source.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))⟩

private def isolatedStrip : Opens W :=
  ⟨{w | w.1.re ∈ Ioo (-1 : ℝ) 1}, isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)⟩

/-- The four ordinary real normal coordinates at the isolated fixed vertex,
written as two complex coordinates for its sign quotient. -/
def toricRealCylinderIsolatedRawCoordinates (p : toricRealCylinderIsolatedDomain) : W :=
  let z := toricRealVertexChart 7 p.val.1
  (Complex.equivRealProdCLM.symm (p.val.2.val, z 0), Complex.equivRealProdCLM.symm (z 1, z 2))

private def isolatedRawInverse (v : isolatedStrip) : toricRealCylinderIsolatedDomain := by
  let z : U := ![v.val.1.im, v.val.2.re, v.val.2.im]
  let t := v.val.1.re
  have ht : t ∈ Ioo (-1 : ℝ) 1 := v.property
  exact ⟨(toricRealVertexMap 7 z, ⟨t, ⟨ht.1.le, ht.2.le⟩⟩),
    (toricRealVertexChart 7).map_target (by simp), ht⟩

theorem toricRealCylinderIsolatedRawCoordinates_continuous : Continuous toricRealCylinderIsolatedRawCoordinates := by
  let c := toricRealVertexChart 7
  have hZ : Continuous (fun p : toricRealCylinderIsolatedDomain => c p.val.1) :=
    continuousOn_univ.mp (c.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      (fun x _ => x.property.1))
  have hT : Continuous (fun p : toricRealCylinderIsolatedDomain => p.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h0 := (continuous_apply (0 : Fin 3)).comp hZ
  have h1 := (continuous_apply (1 : Fin 3)).comp hZ
  have h2 := (continuous_apply (2 : Fin 3)).comp hZ
  exact (Complex.equivRealProdCLM.symm.continuous.comp (hT.prodMk h0)).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2))

private theorem isolatedRawInverse_continuous : Continuous isolatedRawInverse := by
  have h0 : Continuous (fun v : isolatedStrip => v.val.1.im) :=
    Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
  have h1 : Continuous (fun v : isolatedStrip => v.val.2.re) :=
    Complex.continuous_re.comp (continuous_snd.comp continuous_subtype_val)
  have h2 : Continuous (fun v : isolatedStrip => v.val.2.im) :=
    Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val)
  have hZ : Continuous (fun v : isolatedStrip => (![v.val.1.im, v.val.2.re, v.val.2.im] : U)) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hMap : Continuous (toricRealVertexMap 7) :=
    ((toricComplexVertexMap_openEmbedding 7).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
  have hY : Continuous (fun v : isolatedStrip => (isolatedRawInverse v).val.1) := hMap.comp hZ
  have hT : Continuous (fun v : isolatedStrip => (isolatedRawInverse v).val.2) :=
    (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  exact (hY.prodMk hT).subtype_mk _

/-- The actual isolated-vertex cylinder patch is homeomorphic to the open
time strip in ordinary complex two-space. -/
def toricRealCylinderIsolatedRawHomeomorph : toricRealCylinderIsolatedDomain ≃ₜ isolatedStrip := by
  let f (p : toricRealCylinderIsolatedDomain) : isolatedStrip :=
    ⟨toricRealCylinderIsolatedRawCoordinates p, p.property.2⟩
  refine
    { toFun := f
      invFun := isolatedRawInverse
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := toricRealCylinderIsolatedRawCoordinates_continuous.subtype_mk _
      continuous_invFun := isolatedRawInverse_continuous }
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · let z := toricRealVertexChart 7 p.val.1
      have hZ : (![z 0, z 1, z 2] : U) = z := by
        funext j
        fin_cases j <;> rfl
      change toricRealVertexMap 7 (![z 0, z 1, z 2] : U) = p.val.1
      rw [hZ]
      exact (toricRealVertexChart 7).left_inv p.property.1
    · apply Subtype.ext
      rfl
  · intro v
    let z : U := ![v.val.1.im, v.val.2.re, v.val.2.im]
    have hZ : toricRealVertexChart 7 (toricRealVertexMap 7 z) = z :=
      (toricRealVertexChart 7).right_inv (by simp)
    apply Subtype.ext
    apply Prod.ext <;> apply Complex.ext
    · rfl
    · change toricRealVertexChart 7 (toricRealVertexMap 7 z) 0 = v.val.1.im
      rw [hZ]
      rfl
    · change toricRealVertexChart 7 (toricRealVertexMap 7 z) 1 = v.val.2.re
      rw [hZ]
      rfl
    · change toricRealVertexChart 7 (toricRealVertexMap 7 z) 2 = v.val.2.im
      rw [hZ]
      rfl

theorem toricRealCylinderIsolatedRawCoordinates_openEmbedding :
    IsOpenEmbedding toricRealCylinderIsolatedRawCoordinates :=
  isolatedStrip.isOpen.isOpenEmbedding_subtypeVal.comp toricRealCylinderIsolatedRawHomeomorph.isOpenEmbedding

/-- The isolated fixed point is represented by the origin. -/
theorem toricRealCylinderIsolatedRawCoordinates_center :
    ∃ p : toricRealCylinderIsolatedDomain, p.val = toricRealCylinderIsolatedPoint ∧
      toricRealCylinderIsolatedRawCoordinates p = 0 := by
  have hT : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  let p : toricRealCylinderIsolatedDomain := ⟨toricRealCylinderIsolatedPoint,
    (toricRealVertexChart 7).map_target (by simp), hT⟩
  refine ⟨p, rfl, ?_⟩
  have hZ : toricRealVertexChart 7 toricRealSignIsolatedPoint = 0 :=
    (toricRealVertexChart 7).right_inv (by simp)
  change (Complex.equivRealProdCLM.symm (0, toricRealVertexChart 7 toricRealSignIsolatedPoint 0),
    Complex.equivRealProdCLM.symm (toricRealVertexChart 7 toricRealSignIsolatedPoint 1,
      toricRealVertexChart 7 toricRealSignIsolatedPoint 2)) = 0
  rw [hZ]
  apply Prod.ext <;> apply Complex.ext <;> rfl

private theorem isolatedDomain_sign (p : toricRealCylinderIsolatedDomain) :
    toricRealCylinderSign p.val ∈ toricRealCylinderIsolatedDomain := by
  let z := toricRealVertexChart 7 p.val.1
  have h : toricRealVertexMap 7 z = p.val.1 := (toricRealVertexChart 7).left_inv p.property.1
  refine ⟨?_, ?_⟩
  · change toricRealSignInvolution p.val.1 ∈ (toricRealVertexChart 7).source
    rw [← h, toricRealSignInvolution_vertexMap]
    exact (toricRealVertexChart 7).map_target (by simp)
  · change -p.val.2.val ∈ Ioo (-1 : ℝ) 1
    exact ⟨by linarith [p.property.2.2], by linarith [p.property.2.1]⟩

/-- In the normal complex-pair coordinates the actual isolated-vertex
cylinder involution is simultaneous multiplication by minus one. -/
theorem toricRealCylinderIsolatedRawCoordinates_sign (p : toricRealCylinderIsolatedDomain) :
    toricRealCylinderIsolatedRawCoordinates ⟨toricRealCylinderSign p.val, isolatedDomain_sign p⟩ =
      complexQuadraticNeg (toricRealCylinderIsolatedRawCoordinates p) := by
  let z := toricRealVertexChart 7 p.val.1
  have h : toricRealVertexMap 7 z = p.val.1 := (toricRealVertexChart 7).left_inv p.property.1
  have hSig : toricRealSignInvolution p.val.1 = toricRealVertexMap 7 (-z) := by
    rw [← h, toricRealSignInvolution_vertexMap, toricRealVertexSignMap_table]
    simp
  have hZ : toricRealVertexChart 7 (toricRealSignInvolution p.val.1) = -z := by
    rw [hSig]
    exact (toricRealVertexChart 7).right_inv (by simp)
  unfold toricRealCylinderIsolatedRawCoordinates complexQuadraticNeg
  change (Complex.equivRealProdCLM.symm (-p.val.2.val, toricRealVertexChart 7 (toricRealSignInvolution p.val.1) 0),
    Complex.equivRealProdCLM.symm (toricRealVertexChart 7 (toricRealSignInvolution p.val.1) 1,
      toricRealVertexChart 7 (toricRealSignInvolution p.val.1) 2)) = _
  rw [hZ]
  apply Prod.ext <;> apply Complex.ext <;> rfl

/-- Ordinary squared radial norm in the complex normal pair. -/
def complexPairRadiusSquared (v : W) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

theorem complexPairRadiusSquared_continuous : Continuous complexPairRadiusSquared :=
  (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)

theorem complexPairRadiusSquared_nonneg (v : W) : 0 ≤ complexPairRadiusSquared v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem complexPairRadiusSquared_neg (v : W) :
    complexPairRadiusSquared (complexQuadraticNeg v) = complexPairRadiusSquared v := by
  simp [complexPairRadiusSquared, complexQuadraticNeg]

/-- A radial open ball in the actual isolated cylinder chart. -/
def toricRealCylinderIsolatedBall (s : ℝ) : Opens X := by
  let U : Set toricRealCylinderIsolatedDomain :=
    {p | complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) < s ^ 2}
  have hU : IsOpen U := isOpen_lt
    (complexPairRadiusSquared_continuous.comp toricRealCylinderIsolatedRawCoordinates_continuous) continuous_const
  exact ⟨Subtype.val '' U, toricRealCylinderIsolatedDomain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hU⟩

/-- The corresponding closed radial ball in the same actual toric chart. -/
def toricRealCylinderIsolatedClosedBall (s : ℝ) : Set X :=
  Subtype.val '' {p : toricRealCylinderIsolatedDomain |
    complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) ≤ s ^ 2}

theorem toricRealCylinderIsolatedPoint_mem_ball (s : ℝ) (hs : 0 < s) :
    toricRealCylinderIsolatedPoint ∈ toricRealCylinderIsolatedBall s := by
  obtain ⟨p, hp, hz⟩ := toricRealCylinderIsolatedRawCoordinates_center
  refine ⟨p, ?_, hp⟩
  change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) < s ^ 2
  rw [hz]
  simpa [complexPairRadiusSquared] using (sq_pos_of_pos hs)

theorem toricRealCylinderIsolatedBall_subset_closedBall (s : ℝ) :
    (toricRealCylinderIsolatedBall s : Set X) ⊆ toricRealCylinderIsolatedClosedBall s := by
  rintro x ⟨p, hp, rfl⟩
  change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) < s ^ 2 at hp
  exact ⟨p, hp.le, rfl⟩

theorem toricRealCylinderIsolatedClosedBall_subset_ball (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    toricRealCylinderIsolatedClosedBall s ⊆ toricRealCylinderIsolatedBall t := by
  rintro x ⟨p, hp, rfl⟩
  refine ⟨p, ?_, rfl⟩
  change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) < t ^ 2
  exact lt_of_le_of_lt hp (by nlinarith [mul_pos (sub_pos.mpr hst) (show 0 < t + s by linarith)])

private theorem complexPairClosedBall_isCompact (s : ℝ) (hs : 0 ≤ s) :
    IsCompact {v : W | complexPairRadiusSquared v ≤ s ^ 2} := by
  have hClosed : IsClosed {v : W | complexPairRadiusSquared v ≤ s ^ 2} :=
    isClosed_le complexPairRadiusSquared_continuous continuous_const
  apply (isCompact_closedBall (0 : W) s).of_isClosed_subset hClosed
  intro v hv
  have h0 : ‖v.1‖ ^ 2 ≤ s ^ 2 := by
    have h : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 ≤ s ^ 2 := hv
    nlinarith [sq_nonneg ‖v.2‖]
  have h1 : ‖v.2‖ ^ 2 ≤ s ^ 2 := by
    have h : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 ≤ s ^ 2 := hv
    nlinarith [sq_nonneg ‖v.1‖]
  have hAbs0 := sq_le_sq.mp h0
  have hAbs1 := sq_le_sq.mp h1
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hs] at hAbs0 hAbs1
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_iff.mpr ⟨hAbs0, hAbs1⟩

private theorem radialClosedBall_mem_strip (s : ℝ) (hs : 0 ≤ s) (hsmall : s < 1)
    (v : W) (hv : complexPairRadiusSquared v ≤ s ^ 2) : v ∈ isolatedStrip := by
  have hn : ‖v.1‖ ^ 2 ≤ s ^ 2 := by
    unfold complexPairRadiusSquared at hv
    nlinarith [sq_nonneg ‖v.2‖]
  have hAbs := sq_le_sq.mp hn
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hs] at hAbs
  have hRe := Complex.abs_re_le_norm v.1
  have hBound : |v.1.re| < 1 := lt_of_le_of_lt (hRe.trans hAbs) hsmall
  exact abs_lt.mp hBound

/-- The closed isolated normal-coordinate balls of radius less than one
are compact inside the actual compact toric cylinder. -/
theorem toricRealCylinderIsolatedClosedBall_isCompact (s : ℝ) (hs : 0 ≤ s) (hsmall : s < 1) :
    IsCompact (toricRealCylinderIsolatedClosedBall s) := by
  let K : Set W := {v | complexPairRadiusSquared v ≤ s ^ 2}
  let L : Set isolatedStrip := Subtype.val ⁻¹' K
  have hImage : Subtype.val '' L = K := by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hv
      exact ⟨⟨v, radialClosedBall_mem_strip s hs hsmall v hv⟩, hv, rfl⟩
  have hL : IsCompact L := (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
    (hImage.symm ▸ complexPairClosedBall_isCompact s hs)
  have hK : IsCompact (toricRealCylinderIsolatedRawHomeomorph.symm '' L) :=
    hL.image toricRealCylinderIsolatedRawHomeomorph.symm.continuous
  have hEq : toricRealCylinderIsolatedRawHomeomorph.symm '' L =
      {p : toricRealCylinderIsolatedDomain | complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) ≤ s ^ 2} := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := toricRealCylinderIsolatedRawHomeomorph.apply_symm_apply v
      change (toricRealCylinderIsolatedRawHomeomorph (toricRealCylinderIsolatedRawHomeomorph.symm v)).val ∈ K
      rw [h]
      exact hv
    · intro hp
      exact ⟨toricRealCylinderIsolatedRawHomeomorph p, hp,
        toricRealCylinderIsolatedRawHomeomorph.symm_apply_apply p⟩
  rw [hEq] at hK
  exact hK.image continuous_subtype_val

/-- The punctured isolated radial ball is an open cylinder domain. -/
def toricRealCylinderIsolatedPuncturedBall (s : ℝ) : Opens X :=
  ⟨(toricRealCylinderIsolatedBall s : Set X) ∩ {toricRealCylinderIsolatedPoint}ᶜ, by
    letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
    exact (toricRealCylinderIsolatedBall s).isOpen.inter isOpen_compl_singleton⟩

private def puncturedBallRawPoint (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderIsolatedDomain := by
  refine ⟨p.val, ?_⟩
  obtain ⟨x, hx, he⟩ := p.property.1
  exact he ▸ x.property

private theorem puncturedBallRawPoint_continuous (s : ℝ) : Continuous (puncturedBallRawPoint s) :=
  continuous_subtype_val.subtype_mk _

private theorem puncturedBallRawPoint_openEmbedding (s : ℝ) : IsOpenEmbedding (puncturedBallRawPoint s) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (puncturedBallRawPoint_continuous s)
  · intro a b h
    exact Subtype.ext (congrArg (fun p : toricRealCylinderIsolatedDomain => p.val) h)
  · intro S hS
    have hOpen : IsOpen ((Subtype.val : toricRealCylinderIsolatedPuncturedBall s → X) '' S) :=
      (toricRealCylinderIsolatedPuncturedBall s).isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hEq : puncturedBallRawPoint s '' S = Subtype.val ⁻¹'
        ((Subtype.val : toricRealCylinderIsolatedPuncturedBall s → X) '' S) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [hEq]
    exact hOpen.preimage continuous_subtype_val

/-- The isolated punctured-ball coordinates as a nonzero complex pair. -/
def toricRealCylinderIsolatedPuncturedCoordinates (s : ℝ)
    (p : toricRealCylinderIsolatedPuncturedBall s) : complexQuadraticPunctured := by
  let v := toricRealCylinderIsolatedRawCoordinates (puncturedBallRawPoint s p)
  refine ⟨v, ?_⟩
  intro hv
  obtain ⟨q, hq, hz⟩ := toricRealCylinderIsolatedRawCoordinates_center
  have he := toricRealCylinderIsolatedRawCoordinates_openEmbedding.injective (hv.trans hz.symm)
  exact p.property.2 ((congrArg Subtype.val he).trans hq)

theorem toricRealCylinderIsolatedPuncturedCoordinates_openEmbedding (s : ℝ) :
    IsOpenEmbedding (toricRealCylinderIsolatedPuncturedCoordinates s) := by
  have hEmb := toricRealCylinderIsolatedRawCoordinates_openEmbedding.comp (puncturedBallRawPoint_openEmbedding s)
  have hC : Continuous (toricRealCylinderIsolatedPuncturedCoordinates s) := hEmb.continuous.subtype_mk _
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hC
  · intro p q h
    exact hEmb.injective (congrArg Subtype.val h)
  · intro S hS
    have hOpen := hEmb.isOpenMap S hS
    have hEq : toricRealCylinderIsolatedPuncturedCoordinates s '' S =
      Subtype.val ⁻¹' ((toricRealCylinderIsolatedRawCoordinates ∘ puncturedBallRawPoint s) '' S) := by
      ext u
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, Subtype.ext h⟩
    rw [hEq]
    exact hOpen.preimage continuous_subtype_val

private theorem puncturedCoordinates_radius (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    complexPairRadiusSquared (toricRealCylinderIsolatedPuncturedCoordinates s p).val < s ^ 2 := by
  obtain ⟨q, hq, he⟩ := p.property.1
  have h : puncturedBallRawPoint s p = q := Subtype.ext he.symm
  change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates (puncturedBallRawPoint s p)) < s ^ 2
  rw [h]
  exact hq

private theorem puncturedBall_sign (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderSign p.val ∈ toricRealCylinderIsolatedPuncturedBall s := by
  let q := puncturedBallRawPoint s p
  let q' : toricRealCylinderIsolatedDomain := ⟨toricRealCylinderSign q.val, isolatedDomain_sign q⟩
  refine ⟨⟨q', ?_, rfl⟩, ?_⟩
  · change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q') < s ^ 2
    have h := toricRealCylinderIsolatedRawCoordinates_sign q
    change toricRealCylinderIsolatedRawCoordinates q' =
      complexQuadraticNeg (toricRealCylinderIsolatedRawCoordinates q) at h
    rw [h, complexPairRadiusSquared_neg]
    exact puncturedCoordinates_radius s p
  · intro h
    have he : toricRealCylinderSign p.val = toricRealCylinderIsolatedPoint := h
    apply p.property.2
    change p.val = toricRealCylinderIsolatedPoint
    rw [← toricRealCylinderSign_involutive p.val, he, toricRealCylinderIsolatedPoint_fixed]

private def puncturedBallSign (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderIsolatedPuncturedBall s := ⟨toricRealCylinderSign p.val, puncturedBall_sign s p⟩

private theorem puncturedCoordinates_sign (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    (toricRealCylinderIsolatedPuncturedCoordinates s (puncturedBallSign s p)).val =
      complexQuadraticNeg (toricRealCylinderIsolatedPuncturedCoordinates s p).val := by
  exact toricRealCylinderIsolatedRawCoordinates_sign (puncturedBallRawPoint s p)

/-- The branched isolated sign orbit is resolved by the quadratic
line-bundle chart of the punctured normal coordinates. -/
def toricRealCylinderIsolatedResolutionCoordinates (s : ℝ) (p : toricRealCylinderIsolatedPuncturedBall s) :
    complexQuadraticResolution :=
  complexQuadraticResolutionLift (toricRealCylinderIsolatedPuncturedCoordinates s p)

theorem toricRealCylinderIsolatedResolutionCoordinates_continuous (s : ℝ) :
    Continuous (toricRealCylinderIsolatedResolutionCoordinates s) :=
  complexQuadraticResolutionLift_continuous.comp (toricRealCylinderIsolatedPuncturedCoordinates_openEmbedding s).continuous

theorem toricRealCylinderIsolatedResolutionCoordinates_isOpenMap (s : ℝ) :
    IsOpenMap (toricRealCylinderIsolatedResolutionCoordinates s) :=
  complexQuadraticResolutionLift_isOpenMap.comp (toricRealCylinderIsolatedPuncturedCoordinates_openEmbedding s).isOpenMap

theorem toricRealCylinderIsolatedResolutionCoordinates_fibers (s : ℝ)
    (p q : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderIsolatedResolutionCoordinates s p = toricRealCylinderIsolatedResolutionCoordinates s q ↔
      toricRealCylinderOrbitProjection p.val = toricRealCylinderOrbitProjection q.val := by
  let f := toricRealCylinderIsolatedPuncturedCoordinates s
  have h := complexQuadraticResolutionLift_fibers (f p) (f q)
  change toricRealCylinderIsolatedResolutionCoordinates s p = toricRealCylinderIsolatedResolutionCoordinates s q ↔ _ at h
  rw [involutionOrbitMap_eq_iff] at h
  rw [h]
  rw [show toricRealCylinderOrbitProjection p.val = toricRealCylinderOrbitProjection q.val ↔
    q.val = p.val ∨ q.val = toricRealCylinderSign p.val from
    involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _]
  constructor
  · rintro (he | he)
    · have h' : f q = f p := Subtype.ext he
      exact Or.inl (congrArg Subtype.val ((toricRealCylinderIsolatedPuncturedCoordinates_openEmbedding s).injective h'))
    · have h' : f q = f (puncturedBallSign s p) := Subtype.ext (he.trans (puncturedCoordinates_sign s p).symm)
      exact Or.inr (congrArg Subtype.val ((toricRealCylinderIsolatedPuncturedCoordinates_openEmbedding s).injective h'))
  · rintro (he | he)
    · exact Or.inl (congrArg (fun x => (f x).val) (Subtype.ext he))
    · have h' : q = puncturedBallSign s p := Subtype.ext he
      exact Or.inr ((congrArg (fun x => (f x).val) h').trans (puncturedCoordinates_sign s p))

/-- Local orbit coordinate data for the replacement of the isolated singular point. -/
def toricRealCylinderIsolatedResolutionOrbitData (s : ℝ) :
    InvolutionOrbitCoordinateData (V := ↥complexQuadraticResolution)
      toricRealCylinderSign toricRealCylinderSign_involutive :=
  { domain := toricRealCylinderIsolatedPuncturedBall s
    coordinates := toricRealCylinderIsolatedResolutionCoordinates s
    continuous := toricRealCylinderIsolatedResolutionCoordinates_continuous s
    isOpenMap := toricRealCylinderIsolatedResolutionCoordinates_isOpenMap s
    fibers := toricRealCylinderIsolatedResolutionCoordinates_fibers s }

/-- The open disk in the smooth quadratic resolution, with radial parameter matching
the fourth power of the original normal-ball radius. -/
def toricRealCylinderResolutionOpen (s : ℝ) : Opens (↥complexQuadraticResolution) :=
  ⟨{p | complexQuadraticResolutionNormSquared p.val < s ^ 4},
    isOpen_lt (complexQuadraticResolutionNormSquared_continuous.comp continuous_subtype_val) continuous_const⟩

/-- The punctured radial ball maps onto exactly the nonexceptional part of
the corresponding open disk of the quadratic resolution. -/
theorem toricRealCylinderIsolatedResolutionCoordinates_range (s : ℝ) (hs : 0 < s) (hsmall : s < 1) :
    range (toricRealCylinderIsolatedResolutionCoordinates s) =
      (toricRealCylinderResolutionOpen s : Set (↥complexQuadraticResolution)) ∩ complexQuadraticResolutionExceptionalᶜ := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, complexQuadraticResolutionLift_nonexceptional _⟩
    change complexQuadraticResolutionNormSquared (complexQuadraticResolutionLift
      (toricRealCylinderIsolatedPuncturedCoordinates s u)).val < s ^ 4
    rw [complexQuadraticResolutionLift_norm]
    have hRad := puncturedCoordinates_radius s u
    have hNonneg := complexPairRadiusSquared_nonneg (toricRealCylinderIsolatedPuncturedCoordinates s u).val
    change _ ^ 2 < s ^ 4
    change ‖(toricRealCylinderIsolatedPuncturedCoordinates s u).val.1‖ ^ 2 +
      ‖(toricRealCylinderIsolatedPuncturedCoordinates s u).val.2‖ ^ 2 < s ^ 2 at hRad
    nlinarith [sq_nonneg s, mul_pos (sub_pos.mpr hRad) (show 0 <
      s ^ 2 + complexPairRadiusSquared (toricRealCylinderIsolatedPuncturedCoordinates s u).val by nlinarith [sq_pos_of_pos hs])]
  · rintro ⟨hp, hExc⟩
    obtain ⟨u, hu⟩ := (show p ∈ range complexQuadraticResolutionLift from
      complexQuadraticResolutionLift_range.symm ▸ hExc)
    have hNorm : complexQuadraticResolutionNormSquared (complexQuadraticResolutionLift u).val < s ^ 4 := hu ▸ hp
    rw [complexQuadraticResolutionLift_norm] at hNorm
    have hRad : complexPairRadiusSquared u.val < s ^ 2 := by
      have hNonneg := complexPairRadiusSquared_nonneg u.val
      change complexPairRadiusSquared u.val ^ 2 < s ^ 4 at hNorm
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ complexPairRadiusSquared u.val + s ^ 2 by positivity)]
    have hStrip := radialClosedBall_mem_strip s hs.le hsmall u.val hRad.le
    let q := toricRealCylinderIsolatedRawHomeomorph.symm ⟨u.val, hStrip⟩
    have hQ : toricRealCylinderIsolatedRawCoordinates q = u.val :=
      congrArg Subtype.val (toricRealCylinderIsolatedRawHomeomorph.apply_symm_apply ⟨u.val, hStrip⟩)
    have hNot : q.val ≠ toricRealCylinderIsolatedPoint := by
      intro h
      obtain ⟨q₀, hq₀, hz⟩ := toricRealCylinderIsolatedRawCoordinates_center
      have hE : q = q₀ := Subtype.ext (h.trans hq₀.symm)
      apply u.property
      change u.val = 0
      rw [← hQ, hE, hz]
    let x : toricRealCylinderIsolatedPuncturedBall s :=
      ⟨q.val, ⟨q, by
        change complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) < s ^ 2
        rw [hQ]; exact hRad, rfl⟩, hNot⟩
    refine ⟨x, ?_⟩
    have hX : toricRealCylinderIsolatedPuncturedCoordinates s x = u := Subtype.ext hQ
    change complexQuadraticResolutionLift (toricRealCylinderIsolatedPuncturedCoordinates s x) = p
    rw [hX, hu]

/-- The actual isolated-resolution coordinate chart of the cylinder orbit space. -/
def toricRealCylinderIsolatedResolutionOrbitChart (s : ℝ) (x : toricRealCylinderIsolatedPuncturedBall s) :
    OpenPartialHomeomorph Q (↥complexQuadraticResolution) :=
  (toricRealCylinderIsolatedResolutionOrbitData s).chart toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x

theorem toricRealCylinderIsolatedResolutionOrbitChart_source (s : ℝ) (x : toricRealCylinderIsolatedPuncturedBall s) :
    (toricRealCylinderIsolatedResolutionOrbitChart s x).source =
      toricRealCylinderOrbitProjection '' toricRealCylinderIsolatedPuncturedBall s :=
  (toricRealCylinderIsolatedResolutionOrbitData s).chart_source toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x

theorem toricRealCylinderIsolatedResolutionOrbitChart_target (s : ℝ) (hs : 0 < s) (hsmall : s < 1)
    (x : toricRealCylinderIsolatedPuncturedBall s) :
    (toricRealCylinderIsolatedResolutionOrbitChart s x).target =
      (toricRealCylinderResolutionOpen s : Set (↥complexQuadraticResolution)) ∩ complexQuadraticResolutionExceptionalᶜ :=
  ((toricRealCylinderIsolatedResolutionOrbitData s).chart_target toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous x).trans
    (toricRealCylinderIsolatedResolutionCoordinates_range s hs hsmall)

/-- A continuous capped radial invariant on the entire compact cylinder.
Inside the isolated chart it agrees with the quadratic resolution norm for
small radius, and outside a compact normal ball it is constant. -/
def toricRealCylinderResolutionRadial (p : X) : ℝ := by
  classical
  exact if hp : p ∈ toricRealCylinderIsolatedDomain then
    min ((1 / 2 : ℝ) ^ 4) (complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates ⟨p, hp⟩) ^ 2)
  else (1 / 2 : ℝ) ^ 4

private theorem radial_eq_local (p : toricRealCylinderIsolatedDomain) :
    toricRealCylinderResolutionRadial p.val =
      min ((1 / 2 : ℝ) ^ 4) (complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates p) ^ 2) := by
  classical
  unfold toricRealCylinderResolutionRadial
  rw [dif_pos p.property]

private theorem radial_eq_cap_of_not_mem_closedBall (p : X)
    (hp : p ∉ toricRealCylinderIsolatedClosedBall (1 / 2)) :
    toricRealCylinderResolutionRadial p = (1 / 2 : ℝ) ^ 4 := by
  classical
  by_cases h : p ∈ toricRealCylinderIsolatedDomain
  · let q : toricRealCylinderIsolatedDomain := ⟨p, h⟩
    have hR : (1 / 2 : ℝ) ^ 2 < complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) :=
      lt_of_not_ge (fun he => hp ⟨q, he, rfl⟩)
    rw [show p = q.val from rfl, radial_eq_local]
    apply min_eq_left
    nlinarith [sq_nonneg (complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) - (1 / 2 : ℝ) ^ 2)]
  · simp [toricRealCylinderResolutionRadial, h]

/-- The capped radial invariant is continuous even across the outer edge
of the isolated affine chart. -/
theorem toricRealCylinderResolutionRadial_continuous : Continuous toricRealCylinderResolutionRadial := by
  letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ toricRealCylinderIsolatedDomain
  · have hC : Continuous (fun q : toricRealCylinderIsolatedDomain =>
        min ((1 / 2 : ℝ) ^ 4) (complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) ^ 2)) :=
      continuous_const.min ((complexPairRadiusSquared_continuous.comp toricRealCylinderIsolatedRawCoordinates_continuous).pow 2)
    have hOn : ContinuousOn toricRealCylinderResolutionRadial toricRealCylinderIsolatedDomain := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have he : (fun q : toricRealCylinderIsolatedDomain => toricRealCylinderResolutionRadial q.val) =
        (fun q : toricRealCylinderIsolatedDomain =>
          min ((1 / 2 : ℝ) ^ 4) (complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) ^ 2)) :=
        funext radial_eq_local
      change Continuous (fun q : toricRealCylinderIsolatedDomain => toricRealCylinderResolutionRadial q.val)
      rw [he]
      exact hC
    exact hOn.continuousAt (toricRealCylinderIsolatedDomain.isOpen.mem_nhds hp)
  · have hOutside : p ∉ toricRealCylinderIsolatedClosedBall (1 / 2) := by
      rintro ⟨q, _, rfl⟩
      exact hp q.property
    have hClosed := (toricRealCylinderIsolatedClosedBall_isCompact (1 / 2) (by norm_num) (by norm_num)).isClosed
    have hNear : toricRealCylinderResolutionRadial =ᶠ[𝓝 p] (fun _ => (1 / 2 : ℝ) ^ 4) := by
      filter_upwards [hClosed.isOpen_compl.eventually_mem hOutside] with q hq
      exact radial_eq_cap_of_not_mem_closedBall q hq
    exact (continuous_const : Continuous (fun _ : X => (1 / 2 : ℝ) ^ 4)).continuousAt.congr_of_eventuallyEq hNear

/-- The radial invariant is unchanged by the actual cylinder involution. -/
theorem toricRealCylinderResolutionRadial_sign (p : X) :
    toricRealCylinderResolutionRadial (toricRealCylinderSign p) = toricRealCylinderResolutionRadial p := by
  by_cases hp : p ∈ toricRealCylinderIsolatedDomain
  · let q : toricRealCylinderIsolatedDomain := ⟨p, hp⟩
    let q' : toricRealCylinderIsolatedDomain := ⟨toricRealCylinderSign p, isolatedDomain_sign q⟩
    change toricRealCylinderResolutionRadial q'.val = toricRealCylinderResolutionRadial q.val
    rw [radial_eq_local q', radial_eq_local q]
    have he : toricRealCylinderIsolatedRawCoordinates q' =
      complexQuadraticNeg (toricRealCylinderIsolatedRawCoordinates q) :=
      toricRealCylinderIsolatedRawCoordinates_sign q
    rw [he, complexPairRadiusSquared_neg]
  · have hP : toricRealCylinderSign p ∉ toricRealCylinderIsolatedDomain := by
      intro h
      have h' := isolatedDomain_sign ⟨toricRealCylinderSign p, h⟩
      change toricRealCylinderSign (toricRealCylinderSign p) ∈ toricRealCylinderIsolatedDomain at h'
      exact hp (toricRealCylinderSign_involutive p ▸ h')
    classical
    simp [toricRealCylinderResolutionRadial, hp, hP]

/-- The radial invariant descends to the actual compact orbit space. -/
def toricRealCylinderOrbitRadial : Q → ℝ :=
  Quotient.lift toricRealCylinderResolutionRadial (by
    intro p q h
    change q = p ∨ q = toricRealCylinderSign p at h
    rcases h with rfl | rfl
    · rfl
    · exact (toricRealCylinderResolutionRadial_sign p).symm)

@[simp] theorem toricRealCylinderOrbitRadial_projection (p : X) :
    toricRealCylinderOrbitRadial (toricRealCylinderOrbitProjection p) = toricRealCylinderResolutionRadial p := rfl

theorem toricRealCylinderOrbitRadial_continuous : Continuous toricRealCylinderOrbitRadial :=
  (involutionOrbitMap_isQuotientMap toricRealCylinderSign toricRealCylinderSign_involutive).continuous_iff.mpr
    toricRealCylinderResolutionRadial_continuous

/-- The capped radius vanishes at the isolated center. -/
theorem toricRealCylinderOrbitRadial_center :
    toricRealCylinderOrbitRadial toricRealCylinderIsolatedOrbit = 0 := by
  obtain ⟨p, hp, hz⟩ := toricRealCylinderIsolatedRawCoordinates_center
  change toricRealCylinderResolutionRadial toricRealCylinderIsolatedPoint = 0
  rw [← hp, radial_eq_local p, hz]
  norm_num [complexPairRadiusSquared]

/-- Below the cap, strict sublevels of the global radial coordinate agree
with the actual radial balls in the cylinder chart. -/
theorem toricRealCylinderResolutionRadial_lt_iff (s : ℝ) (hs : 0 < s) (hsmall : s < 1 / 2) (p : X) :
    toricRealCylinderResolutionRadial p < s ^ 4 ↔ p ∈ toricRealCylinderIsolatedBall s := by
  have hCap : s ^ 4 < (1 / 2 : ℝ) ^ 4 := by
    exact pow_lt_pow_left₀ hsmall hs.le (by decide)
  by_cases hp : p ∈ toricRealCylinderIsolatedDomain
  · let q : toricRealCylinderIsolatedDomain := ⟨p, hp⟩
    let t := complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q)
    have hNonneg := complexPairRadiusSquared_nonneg (toricRealCylinderIsolatedRawCoordinates q)
    rw [show p = q.val from rfl, radial_eq_local q]
    change min ((1 / 2 : ℝ) ^ 4) (t ^ 2) < s ^ 4 ↔ _
    have hlt : min ((1 / 2 : ℝ) ^ 4) (t ^ 2) < s ^ 4 ↔ t < s ^ 2 := by
      rw [min_lt_iff, or_iff_right (not_lt_of_ge hCap.le)]
      constructor
      · intro h
        by_contra! h'
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ t + s ^ 2 by positivity)]
      · intro h
        have ht := pow_lt_pow_left₀ h hNonneg (by decide : (2 : ℕ) ≠ 0)
        nlinarith
    rw [hlt]
    constructor
    · exact fun h => ⟨q, h, rfl⟩
    · rintro ⟨v, hv, he⟩
      have hq : v = q := Subtype.ext he
      rw [hq] at hv
      exact hv
  · classical
    rw [show toricRealCylinderResolutionRadial p = (1 / 2 : ℝ) ^ 4 by simp [toricRealCylinderResolutionRadial, hp]]
    constructor
    · exact fun h => (not_lt_of_ge hCap.le h).elim
    · rintro ⟨q, _, rfl⟩
      exact (hp q.property).elim

/-- The corresponding strict sublevels in the compact orbit space are its
actual isolated coordinate-ball images. -/
theorem toricRealCylinderOrbitRadial_lt_iff (s : ℝ) (hs : 0 < s) (hsmall : s < 1 / 2) (p : Q) :
    toricRealCylinderOrbitRadial p < s ^ 4 ↔ p ∈ toricRealCylinderOrbitProjection '' toricRealCylinderIsolatedBall s := by
  constructor
  · intro h
    obtain ⟨q, rfl⟩ := involutionOrbitMap_surjective toricRealCylinderSign toricRealCylinderSign_involutive p
    exact ⟨q, (toricRealCylinderResolutionRadial_lt_iff s hs hsmall q).mp h, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (toricRealCylinderResolutionRadial_lt_iff s hs hsmall q).mpr hq

/-- The isolated-resolution chart matches the continuous global radial
invariant on its actual punctured overlap. -/
theorem toricRealCylinderIsolatedResolutionOrbitChart_radial (s : ℝ) (hs : 0 < s) (hsmall : s < 1 / 2)
    (x : toricRealCylinderIsolatedPuncturedBall s) (p : Q)
    (hp : p ∈ (toricRealCylinderIsolatedResolutionOrbitChart s x).source) :
    toricRealCylinderOrbitRadial p =
      complexQuadraticResolutionNormSquared ((toricRealCylinderIsolatedResolutionOrbitChart s x) p).val := by
  rw [toricRealCylinderIsolatedResolutionOrbitChart_source] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  let u : toricRealCylinderIsolatedPuncturedBall s := ⟨q, hq⟩
  have hApply : toricRealCylinderIsolatedResolutionOrbitChart s x (toricRealCylinderOrbitProjection q) =
      toricRealCylinderIsolatedResolutionCoordinates s u :=
    (toricRealCylinderIsolatedResolutionOrbitData s).chart_apply toricRealCylinderSign
      toricRealCylinderSign_involutive toricRealCylinderSign_continuous x u
  rw [hApply, toricRealCylinderOrbitRadial_projection]
  change toricRealCylinderResolutionRadial (puncturedBallRawPoint s u).val =
    complexQuadraticResolutionNormSquared (complexQuadraticResolutionLift
      (toricRealCylinderIsolatedPuncturedCoordinates s u)).val
  rw [radial_eq_local, complexQuadraticResolutionLift_norm]
  change min ((1 / 2 : ℝ) ^ 4) (complexPairRadiusSquared (toricRealCylinderIsolatedPuncturedCoordinates s u).val ^ 2) =
    complexPairRadiusSquared (toricRealCylinderIsolatedPuncturedCoordinates s u).val ^ 2
  apply min_eq_right
  have hRad := puncturedCoordinates_radius s u
  have hNonneg := complexPairRadiusSquared_nonneg (toricRealCylinderIsolatedPuncturedCoordinates s u).val
  have hSmall : complexPairRadiusSquared (toricRealCylinderIsolatedPuncturedCoordinates s u).val < (1 / 2 : ℝ) ^ 2 :=
    hRad.trans (pow_lt_pow_left₀ hsmall hs.le (by decide))
  have h := (pow_lt_pow_left₀ hSmall hNonneg (by decide : (2 : ℕ) ≠ 0)).le
  simpa only [← pow_mul] using h

end

end Uniruledness.AbelianCover
