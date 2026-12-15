import Uniruledness.AbelianCover.CliffordSpinOrientedAction
import Uniruledness.AbelianCover.EuclideanCliffordTopology

/-! The Euclidean Spin group is a compact topological group in the
finite-dimensional Clifford topology. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev Sphere := sphere (0 : E) 1

local instance euclideanSpinCompactNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinCompactNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E
local instance euclideanSpinCompactContinuousMul : ContinuousMul (A E) := euclideanClifford_continuousMul E
local instance euclideanSpinCompactContinuousStar : ContinuousStar (A E) := euclideanClifford_continuousStar E

/-- The group operations of Spin are continuous in its subspace
topology. -/
theorem euclideanSpin_isTopologicalGroup : IsTopologicalGroup (spinGroup (negativeInnerProductForm E)) := by
  let S := spinGroup (negativeInnerProductForm E)
  let : ContinuousMul S :=
    ⟨(((continuous_subtype_val (p := (· ∈ S))).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let : ContinuousInv S := ⟨by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have h : (fun z : S => z⁻¹.val) = fun z : S => star z.val := by
      funext z
      rw [← spinGroup.star_eq_inv, spinGroup.coe_star]
    change Continuous (fun z : S => z⁻¹.val)
    rw [h]
    exact continuous_star.comp continuous_subtype_val⟩
  exact ⟨⟩

private theorem continuous_cliffordUnitWord_ofFn (n : ℕ) :
    Continuous (fun v : Fin n → Sphere (E := E) => cliffordUnitWord (List.ofFn v)) := by
  have hι : Continuous (fun v : Sphere (E := E) => ι Q (v : E)) :=
    ((ι Q).continuous_of_finiteDimensional).comp continuous_subtype_val
  induction n with
  | zero =>
    have h : (fun v : Fin 0 → Sphere (E := E) => cliffordUnitWord (List.ofFn v)) =
        fun _ => (1 : A E) := funext fun x => by simp
    rw [h]
    exact continuous_const
  | succ n ih =>
    have hTail : Continuous (fun v : Fin (n + 1) → Sphere (E := E) => fun i : Fin n => v i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    have hEq (v : Fin (n + 1) → Sphere (E := E)) :
        cliffordUnitWord (List.ofFn v) =
          ι (negativeInnerProductForm E) (v 0 : E) * cliffordUnitWord (List.ofFn fun i => v i.succ) := by
      rw [List.ofFn_succ, cliffordUnitWord_cons]
    simp_rw [hEq]
    exact (hι.comp (continuous_apply (0 : Fin (n + 1)))).mul (ih.comp hTail)

/-- Bounded length of unit words gives a finite compact
parametrization of Spin, including both signs of each lift. -/
theorem euclideanSpin_compactSpace (u : Sphere (E := E)) :
    CompactSpace (spinGroup (negativeInnerProductForm E)) := by
  let S := spinGroup (negativeInnerProductForm E)
  have hu : negativeInnerProductForm E (u : E) = -1 := by simp [norm_eq_of_mem_sphere u]
  have hNeg : -(1 : A E) ∈ S := by
    have h : ι Q (u : E) * ι Q (u : E) ∈ S := spinGroup.mem_iff.mpr
      ⟨(pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q _ hu) (clifford_negativeUnit_mem_pin Q _ hu),
        ι_mul_ι_mem_evenOdd_zero Q _ _⟩
    simpa [ι_sq_scalar, hu] using h
  let K := {n : Fin (Module.finrank ℝ E + 1) // Even n.val}
  let W (k : K) := fun v : Fin k.1.val → Sphere (E := E) => cliffordUnitWord (List.ofFn v)
  let L (k : K) : Set (A E) := range (W k)
  let G : Set (A E) := ⋃ k : K, L k ∪ Neg.neg '' L k
  have hG : IsCompact G := by
    let : CompactSpace (Sphere (E := E)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hL (k : K) : IsCompact (L k) := isCompact_range (continuous_cliffordUnitWord_ofFn _)
    exact isCompact_iUnion (fun k => (hL k).union ((hL k).image continuous_neg))
  have heq : range (Subtype.val : S → A E) = G := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨l, hLen, hEven, ha⟩ := cliffordSpin_exists_bounded_even_unitWord a
      let k : K := ⟨⟨l.length, Nat.lt_succ_of_le hLen⟩, hEven⟩
      have hw : W k (fun i => l[i]) = cliffordUnitWord l := by
        change cliffordUnitWord (List.ofFn (fun i : Fin l.length => l[i])) = _
        exact congrArg cliffordUnitWord (List.ofFn_getElem (xs := l))
      apply mem_iUnion.mpr
      refine ⟨k, ?_⟩
      rcases ha with he | he
      · exact Or.inl ⟨fun i => l[i], hw.trans he.symm⟩
      · exact Or.inr ⟨cliffordUnitWord l, ⟨fun i => l[i], hw⟩, he.symm⟩
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      have hWord (v : Fin k.1.val → Sphere (E := E)) : W k v ∈ S := by
        have hEven : Even (List.ofFn v).length := by simpa only [List.length_ofFn] using k.2
        obtain ⟨a, ha, _⟩ := euclideanUnitReflection_list_spin_lift (List.ofFn v) hEven
        change cliffordUnitWord (List.ofFn v) ∈ S
        rw [← show a.val = cliffordUnitWord (List.ofFn v) from ha]
        exact a.property
      rcases hk with ⟨v, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩
      · exact ⟨⟨W k v, hWord v⟩, rfl⟩
      · have h := S.mul_mem hNeg (hWord v)
        exact ⟨⟨-W k v, by simpa only [neg_one_mul] using h⟩, rfl⟩
  have hRange : IsCompact (range (Subtype.val : S → A E)) := heq.symm ▸ hG
  refine ⟨Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_⟩
  simpa only [image_univ] using hRange

end

end Uniruledness.AbelianCover
