import Uniruledness.AbelianCover.PuncturedComplexDiskFundamentalGroup
import Uniruledness.AbelianCover.ToricBranchAffineArrangement

/-!
# Product coordinates at each of the six affine crossings
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology

noncomputable section

private def lineSlope (i : Fin 4) : ℂ := toricBranchArrangementSlope i
private def lineOffset (i : Fin 4) : ℂ := toricBranchArrangementOffset i

def toricBranchArrangementLineValue (i : Fin 4) (p : ℂ × ℂ) : ℂ :=
  p.2 + lineSlope i * p.1 + lineOffset i

private theorem lineSlope_sub_ne_zero {i j : Fin 4} (h : i ≠ j) :
    lineSlope i - lineSlope j ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  apply h
  apply toricBranchArrangementSlope_injective
  change (toricBranchArrangementSlope i : ℂ) = (toricBranchArrangementSlope j : ℂ) at he
  exact_mod_cast he

private def crossingAbscissa (i j : Fin 4) (v : ℂ × ℂ) : ℂ :=
  (v.1 - v.2 - (lineOffset i - lineOffset j)) / (lineSlope i - lineSlope j)

private def affineCrossingInverse (i j : Fin 4) (v : ℂ × ℂ) : ℂ × ℂ :=
  (crossingAbscissa i j v, v.1 - lineSlope i * crossingAbscissa i j v - lineOffset i)

set_option maxHeartbeats 10000000 in
/-- The two intersecting line equations form affine coordinates. -/
def toricBranchAffineCrossingChart (i j : Fin 4) (hij : i ≠ j) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (toricBranchArrangementLineValue i p, toricBranchArrangementLineValue j p)
  invFun := affineCrossingInverse i j
  left_inv p := by
    have hx : crossingAbscissa i j (toricBranchArrangementLineValue i p, toricBranchArrangementLineValue j p) = p.1 := by
      apply (div_eq_iff (lineSlope_sub_ne_zero hij)).mpr
      unfold toricBranchArrangementLineValue
      ring
    apply Prod.ext hx
    change toricBranchArrangementLineValue i p -
      lineSlope i * crossingAbscissa i j (toricBranchArrangementLineValue i p, toricBranchArrangementLineValue j p) -
      lineOffset i = p.2
    rw [hx]
    unfold toricBranchArrangementLineValue
    ring
  right_inv v := by
    have hx := (div_eq_iff (lineSlope_sub_ne_zero hij)).mp (rfl :
      crossingAbscissa i j v = (v.1 - v.2 - (lineOffset i - lineOffset j)) / (lineSlope i - lineSlope j))
    apply Prod.ext
    · change v.1 - lineSlope i * crossingAbscissa i j v - lineOffset i +
        lineSlope i * crossingAbscissa i j v + lineOffset i = v.1
      ring
    · change v.1 - lineSlope i * crossingAbscissa i j v - lineOffset i +
        lineSlope j * crossingAbscissa i j v + lineOffset j = v.2
      linear_combination hx
  continuous_toFun := by
    apply Continuous.prodMk <;> unfold toricBranchArrangementLineValue <;> fun_prop
  continuous_invFun := by
    unfold affineCrossingInverse crossingAbscissa
    fun_prop

theorem toricBranchAffineCrossingChart_symm_line_values (i j : Fin 4) (hij : i ≠ j)
    (v : ℂ × ℂ) :
    toricBranchArrangementLineValue i ((toricBranchAffineCrossingChart i j hij).symm v) = v.1 ∧
    toricBranchArrangementLineValue j ((toricBranchAffineCrossingChart i j hij).symm v) = v.2 :=
  ⟨congrArg Prod.fst ((toricBranchAffineCrossingChart i j hij).apply_symm_apply v),
    congrArg Prod.snd ((toricBranchAffineCrossingChart i j hij).apply_symm_apply v)⟩

theorem toricBranchAffineCrossingChart_swap_symm (i j : Fin 4) (hij : i ≠ j) (v : ℂ × ℂ) :
    (toricBranchAffineCrossingChart i j hij).symm v =
      (toricBranchAffineCrossingChart j i hij.symm).symm v.swap := by
  let e := toricBranchAffineCrossingChart i j hij
  apply e.injective
  rw [e.apply_symm_apply]
  have h := toricBranchAffineCrossingChart_symm_line_values j i hij.symm v.swap
  exact Prod.ext h.2.symm h.1.symm

private theorem lineValue_affine_combination (i : Fin 4) (x y : ℂ × ℂ) {a b : ℝ}
    (hab : a + b = 1) :
    toricBranchArrangementLineValue i (a • x + b • y) =
      a • toricBranchArrangementLineValue i x + b • toricBranchArrangementLineValue i y := by
  change a • x.2 + b • y.2 + lineSlope i * (a • x.1 + b • y.1) + lineOffset i =
    a • (x.2 + lineSlope i * x.1 + lineOffset i) + b • (y.2 + lineSlope i * y.1 + lineOffset i)
  simp only [Complex.real_smul]
  have h : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  linear_combination -(lineOffset i) * h

/-- The inverse crossing chart carries straight segments back to
straight segments in the affine slice. -/
theorem toricBranchAffineCrossingChart_symm_combination (i j : Fin 4) (hij : i ≠ j)
    (u v : ℂ × ℂ) {a b : ℝ} (hab : a + b = 1) :
    (toricBranchAffineCrossingChart i j hij).symm (a • u + b • v) =
      a • (toricBranchAffineCrossingChart i j hij).symm u +
        b • (toricBranchAffineCrossingChart i j hij).symm v := by
  let e := toricBranchAffineCrossingChart i j hij
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · change _ = toricBranchArrangementLineValue i (a • e.symm u + b • e.symm v)
    rw [lineValue_affine_combination _ _ _ hab,
      (toricBranchAffineCrossingChart_symm_line_values i j hij u).1,
      (toricBranchAffineCrossingChart_symm_line_values i j hij v).1] <;> rfl
  · change _ = toricBranchArrangementLineValue j (a • e.symm u + b • e.symm v)
    rw [lineValue_affine_combination _ _ _ hab,
      (toricBranchAffineCrossingChart_symm_line_values i j hij u).2,
      (toricBranchAffineCrossingChart_symm_line_values i j hij v).2] <;> rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 25000000 in
private theorem affineCrossing_other_line_nonzero (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    toricBranchArrangementLineValue k ((toricBranchAffineCrossingChart i j hij).symm (0, 0)) ≠ 0 := by
  change toricBranchArrangementLineValue k (affineCrossingInverse i j (0, 0)) ≠ 0
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij <;> norm_num at hki <;> norm_num at hkj <;>
    norm_num [toricBranchArrangementLineValue, affineCrossingInverse, crossingAbscissa, lineSlope,
      lineOffset, toricBranchArrangementSlope, toricBranchArrangementOffset] <;> ring_nf <;> norm_num

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product of two small punctured disks at a crossing maps into
the actual toric complement, with the two line values as coordinates. -/
theorem toricBranchAffineCrossing_has_punctured_bidisk (i j : Fin 4) (hij : i ≠ j) :
    ∃ ρ > 0, ∃ f : C(puncturedComplexDisk ρ × puncturedComplexDisk ρ, toricComplexBranchComplement),
      ∀ v, (f v).val = toricComplexVertexMap 2
        ![ ((toricBranchAffineCrossingChart i j hij).symm (v.1.val, v.2.val)).1, 1,
          ((toricBranchAffineCrossingChart i j hij).symm (v.1.val, v.2.val)).2 ] := by
  let e := toricBranchAffineCrossingChart i j hij
  let z (k : Fin 4) (v : ℂ × ℂ) := toricBranchArrangementLineValue k (e.symm v)
  have hZ (k : Fin 4) : Continuous (z k) := by
    have hLine : Continuous (toricBranchArrangementLineValue k) := by
      unfold toricBranchArrangementLineValue
      fun_prop
    exact hLine.comp e.symm.continuous
  have hNear : ∀ᶠ v in 𝓝 ((0, 0) : ℂ × ℂ), ∀ k, k ≠ i → k ≠ j → z k v ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k ≠ i ∧ k ≠ j
    · exact ((isOpen_ne_fun (hZ k) continuous_const).eventually_mem
        (affineCrossing_other_line_nonzero i j k hij hk.1 hk.2)).mono (fun _ h _ _ => h)
    · exact Filter.Eventually.of_forall (fun _ hki hkj => (hk ⟨hki, hkj⟩).elim)
  obtain ⟨ρ, hρ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let A := puncturedComplexDisk ρ × puncturedComplexDisk ρ
  let u (v : A) : ℂ × ℂ := (v.1.val, v.2.val)
  let q (v : A) := e.symm (u v)
  let a (v : A) := toricComplexVertexMap 2 ![(q v).1, 1, (q v).2]
  have hB (v : A) : u v ∈ Metric.ball ((0, 0) : ℂ × ℂ) ρ := by
    change max (dist v.1.val 0) (dist v.2.val 0) < ρ
    exact max_lt_iff.mpr ⟨Metric.mem_ball.mp v.1.property.1, Metric.mem_ball.mp v.2.property.1⟩
  have hMem (v : A) : a v ∈ toricComplexBranchComplement := by
    apply (toricComplexBranchComplement_iff_avoids_divisors _).mpr
    intro k hk
    have hZero := (toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2) k
      ![(q v).1, 1, (q v).2]).mp hk
    rw [toricBranchArrangement_affine_branch_value] at hZero
    change z k (u v) = 0 at hZero
    by_cases hki : k = i
    · subst k
      have h := (toricBranchAffineCrossingChart_symm_line_values i j hij (u v)).1
      exact v.1.property.2 (mem_singleton_iff.mpr (h.symm.trans hZero))
    by_cases hkj : k = j
    · subst k
      have h := (toricBranchAffineCrossingChart_symm_line_values i j hij (u v)).2
      exact v.2.property.2 (mem_singleton_iff.mpr (h.symm.trans hZero))
    exact hBall (u v) (hB v) k hki hkj hZero
  have hq : Continuous q := e.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have ha : Continuous a := by
    apply (toricComplexVertexMap_openEmbedding 2).continuous.comp
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_fst.comp hq
    · exact continuous_const
    · exact continuous_snd.comp hq
  exact ⟨ρ, hρ, ⟨fun v => ⟨a v, hMem v⟩, ha.subtype_mk _⟩, fun _ => rfl⟩

/-- The two punctured-disk coordinates detect the loop class at a crossing. -/
def affineCrossingLoopWinding {ρ : ℝ} (o : puncturedComplexDisk ρ × puncturedComplexDisk ρ) :
    FundamentalGroup (puncturedComplexDisk ρ × puncturedComplexDisk ρ) o ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (fundamentalGroupProdEquiv o.1 o.2).trans ((puncturedComplexDiskFundamentalGroupEquiv o.1).prodCongr
    (puncturedComplexDiskFundamentalGroupEquiv o.2))

/-- In a crossing chart, the images in the global complement of any
two loops in the punctured bidisk commute. -/
theorem affineCrossingLoop_images_commute {ρ : ℝ}
    (f : C(puncturedComplexDisk ρ × puncturedComplexDisk ρ, toricComplexBranchComplement))
    (o : puncturedComplexDisk ρ × puncturedComplexDisk ρ)
    (g h : FundamentalGroup (puncturedComplexDisk ρ × puncturedComplexDisk ρ) o) :
    Commute (FundamentalGroup.map f o g) (FundamentalGroup.map f o h) := by
  have hComm : Commute g h := by
    apply (affineCrossingLoopWinding o).injective
    rw [map_mul, map_mul, mul_comm]
  exact hComm.map (FundamentalGroup.map f o)

abbrev ToricBranchArrangementComplement :=
  {p : ℂ × ℂ // ∀ i, toricBranchArrangementLineValue i p ≠ 0}

/-- The complement of the four lines maps into the complement of the
actual four branch divisors in the toric base. -/
def toricBranchArrangementComplementMap : C(ToricBranchArrangementComplement, toricComplexBranchComplement) where
  toFun p := ⟨toricComplexVertexMap 2 ![p.val.1, 1, p.val.2], by
    apply (toricComplexBranchComplement_iff_avoids_divisors _).mpr
    intro i hi
    have h := (toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2) i _).mp hi
    rw [toricBranchArrangement_affine_branch_value] at h
    exact p.property i h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (toricComplexVertexMap_openEmbedding 2).continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_const
    · exact continuous_snd.comp continuous_subtype_val

private def crossingDiskCoordinate (i : Fin 4) (ρ : ℝ) (p : ToricBranchArrangementComplement)
    (hp : ‖toricBranchArrangementLineValue i p.val‖ < ρ) : puncturedComplexDisk ρ :=
  ⟨toricBranchArrangementLineValue i p.val, by simpa only [Metric.mem_ball, dist_zero_right] using hp,
    fun h => p.property i (mem_singleton_iff.mp h)⟩

private theorem lineValue_continuous (i : Fin 4) : Continuous (toricBranchArrangementLineValue i) := by
  unfold toricBranchArrangementLineValue
  fun_prop

private def crossingBidiskPath {a b : ToricBranchArrangementComplement} (p : Path a b)
    (i j : Fin 4) (ρ : ℝ) (h : ∀ t, ‖toricBranchArrangementLineValue i (p t).val‖ < ρ ∧
      ‖toricBranchArrangementLineValue j (p t).val‖ < ρ) :
    Path (crossingDiskCoordinate i ρ a (p.source ▸ (h 0).1), crossingDiskCoordinate j ρ a (p.source ▸ (h 0).2))
      (crossingDiskCoordinate i ρ b (p.target ▸ (h 1).1), crossingDiskCoordinate j ρ b (p.target ▸ (h 1).2)) where
  toFun t := (crossingDiskCoordinate i ρ (p t) (h t).1, crossingDiskCoordinate j ρ (p t) (h t).2)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((lineValue_continuous i).comp (continuous_subtype_val.comp p.continuous)).subtype_mk _
    · exact ((lineValue_continuous j).comp (continuous_subtype_val.comp p.continuous)).subtype_mk _
  source' := Prod.ext
    (Subtype.ext (congrArg (fun w : ToricBranchArrangementComplement => toricBranchArrangementLineValue i w.val) p.source))
    (Subtype.ext (congrArg (fun w : ToricBranchArrangementComplement => toricBranchArrangementLineValue j w.val) p.source))
  target' := Prod.ext
    (Subtype.ext (congrArg (fun w : ToricBranchArrangementComplement => toricBranchArrangementLineValue i w.val) p.target))
    (Subtype.ext (congrArg (fun w : ToricBranchArrangementComplement => toricBranchArrangementLineValue j w.val) p.target))

theorem fundamentalGroup_mapOfEq_id_fromPath {X : Type*} [TopologicalSpace X] {a b : X}
    (h : a = b) (p : Path a a) :
    FundamentalGroup.mapOfEq (⟨id, continuous_id⟩ : C(X, X)) h
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.cast h.symm h.symm)) := by
  subst b
  rw [Path.cast_rfl_rfl, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two loops in the affine line complement that stay in a small bidisk
in the two crossing coordinates commute after inclusion in the toric complement. -/
theorem toricBranchAffineCrossing_small_loop_images_commute (i j : Fin 4) (hij : i ≠ j) :
    ∃ ρ > 0, ∀ {o : ToricBranchArrangementComplement} (p q : Path o o),
      (∀ t, ‖toricBranchArrangementLineValue i (p t).val‖ < ρ ∧
        ‖toricBranchArrangementLineValue j (p t).val‖ < ρ) →
      (∀ t, ‖toricBranchArrangementLineValue i (q t).val‖ < ρ ∧
        ‖toricBranchArrangementLineValue j (q t).val‖ < ρ) →
      Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (p.map toricBranchArrangementComplementMap.continuous)))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (q.map toricBranchArrangementComplementMap.continuous))) := by
  obtain ⟨ρ, hρ, f, hf⟩ := toricBranchAffineCrossing_has_punctured_bidisk i j hij
  refine ⟨ρ, hρ, fun {o} p q hp hq => ?_⟩
  let x := (crossingDiskCoordinate i ρ o (p.source ▸ (hp 0).1),
    crossingDiskCoordinate j ρ o (p.source ▸ (hp 0).2))
  let P : Path x x := crossingBidiskPath p i j ρ hp
  let Q : Path x x := crossingBidiskPath q i j ρ hq
  have hMap (a : ToricBranchArrangementComplement)
      (hi : ‖toricBranchArrangementLineValue i a.val‖ < ρ)
      (hj : ‖toricBranchArrangementLineValue j a.val‖ < ρ) :
      f (crossingDiskCoordinate i ρ a hi, crossingDiskCoordinate j ρ a hj) = toricBranchArrangementComplementMap a := by
    apply Subtype.ext
    rw [hf]
    change toricComplexVertexMap 2
      ![((toricBranchAffineCrossingChart i j hij).symm
        (toricBranchAffineCrossingChart i j hij a.val)).1, 1,
        ((toricBranchAffineCrossingChart i j hij).symm (toricBranchAffineCrossingChart i j hij a.val)).2] = _
    rw [(toricBranchAffineCrossingChart i j hij).symm_apply_apply] <;> rfl
  have hBase : f x = toricBranchArrangementComplementMap o :=
    hMap o (p.source ▸ (hp 0).1) (p.source ▸ (hp 0).2)
  have hP : (P.map f.continuous).cast hBase.symm hBase.symm =
      p.map toricBranchArrangementComplementMap.continuous :=
    DFunLike.ext _ _ fun t => hMap (p t) (hp t).1 (hp t).2
  have hQ : (Q.map f.continuous).cast hBase.symm hBase.symm =
      q.map toricBranchArrangementComplementMap.continuous :=
    DFunLike.ext _ _ fun t => hMap (q t) (hq t).1 (hq t).2
  let c := FundamentalGroup.mapOfEq (⟨id, continuous_id⟩ :
    C(toricComplexBranchComplement, toricComplexBranchComplement)) hBase
  have hComm := affineCrossingLoop_images_commute f x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Q))
  have hc := hComm.map c
  change Commute (c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (P.map f.continuous))))
    (c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Q.map f.continuous)))) at hc
  rw [← hP, ← hQ]
  simpa only [c, fundamentalGroup_mapOfEq_id_fromPath] using hc

end

end Uniruledness.AbelianCover
