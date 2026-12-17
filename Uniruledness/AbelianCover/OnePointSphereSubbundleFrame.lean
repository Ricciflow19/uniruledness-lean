import Uniruledness.AbelianCover.OnePointSphereFrameCancellation
import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates

/-! Removing a trivial line from an already framed subbundle over
the two-sphere preserves a framing in the remaining ranks. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Submodule
open scoped InnerProductSpace OnePoint

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

private abbrev Coord := EuclideanSpace ℝ J
private abbrev CpxSphere := OnePoint ℂ

set_option maxHeartbeats 3500000 in
/-- A continuous unit section of a framed subbundle over the two-sphere
has a continuously framed orthogonal complement in the subbundle
when the remaining rank is at least three. -/
theorem onePointComplex_framed_subbundle_remove_unit_section
    (F : C(CpxSphere, J → E)) (hF : ∀ z, Orthonormal ℝ (F z))
    (u : C(CpxSphere, sphere (0 : E) 1)) (hu : ∀ z, (u z).val ∈ Submodule.span ℝ (range (F z)))
    (hDim : 3 < Fintype.card J) (hRank : Fintype.card J = Fintype.card K + 1) :
    ∃ G : C(CpxSphere, K → E), (∀ z, Orthonormal ℝ (G z)) ∧
      ∀ z, Submodule.span ℝ (range (G z)) =
        Submodule.span ℝ (range (F z)) ⊓ (ℝ ∙ (u z).val)ᗮ := by
  let φ (z : CpxSphere) := orthonormalFrameSynthesis (F z) (hF z)
  let a (z : CpxSphere) : Coord (J := J) := WithLp.toLp 2 (fun j => ⟪F z j, (u z).val⟫_ℝ)
  have hA : Continuous a :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      (continuous_pi_iff.mp F.continuous j).inner (continuous_subtype_val.comp u.continuous))
  have hφ (z : CpxSphere) : φ z (a z) = (u z).val :=
    orthonormalFrameSynthesis_inner _ _ _ (hu z)
  let v : C(CpxSphere, sphere (0 : Coord (J := J)) 1) :=
    ⟨fun z => ⟨a z, mem_sphere_zero_iff_norm.mpr
      ((φ z).norm_map (a z) ▸ (hφ z).symm ▸ norm_eq_of_mem_sphere (u z))⟩, hA.subtype_mk _⟩
  have hRank' : Module.finrank ℝ (Coord (J := J)) = Fintype.card K + 1 := by simpa using hRank
  let : Fact (Module.finrank ℝ (Coord (J := J)) = Fintype.card K + 1) := ⟨hRank'⟩
  let U := (ℝ ∙ (v ∞).val)ᗮ
  let basis : OrthonormalBasis K ℝ U :=
    (stdOrthonormalBasis ℝ U).reindex
      ((finCongr (finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (v ∞)))).trans
        (Fintype.equivFin K).symm)
  let seed (k : K) : Coord (J := J) := (basis k).val
  have hSeed : Orthonormal ℝ seed := basis.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  obtain ⟨Q, _, hQ, hSpan⟩ := onePointComplex_orthogonal_complement_has_frame v
    (by simpa using hDim) hRank' seed hSeed (fun k => (basis k).property)
  let G (z : CpxSphere) (k : K) := φ z (Q z k)
  have hG : Continuous G := by
    apply continuous_pi
    intro k
    have h : Continuous (fun z => ∑ j, (Q z k) j • F z j) := by
      apply continuous_finsetSum
      intro j _
      exact ((PiLp.continuous_apply 2 _ j).comp (continuous_pi_iff.mp Q.continuous k)).smul
        (continuous_pi_iff.mp F.continuous j)
    simpa only [G, φ, orthonormalFrameSynthesis_apply] using h
  refine ⟨⟨G, hG⟩, fun z => (hQ z).comp_linearIsometry (φ z), fun z => ?_⟩
  change Submodule.span ℝ (range ((φ z).toLinearMap ∘ Q z)) =
    Submodule.span ℝ (range (F z)) ⊓ (ℝ ∙ (u z).val)ᗮ
  rw [range_comp, ← Submodule.map_span, hSpan]
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨orthonormalFrameSynthesis_mem_span _ _ _, ?_⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪(u z).val, φ z x⟫_ℝ = 0
    rw [← hφ z, (φ z).inner_map_map]
    exact mem_orthogonal_singleton_iff_inner_right.mp hx
  · rintro ⟨hw, hOrth⟩
    let x : Coord (J := J) := WithLp.toLp 2 (fun j => ⟪F z j, w⟫_ℝ)
    have hx : φ z x = w := orthonormalFrameSynthesis_inner _ _ _ hw
    refine ⟨x, ?_, hx⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪a z, x⟫_ℝ = 0
    rw [← (φ z).inner_map_map, hx, hφ z]
    exact mem_orthogonal_singleton_iff_inner_right.mp hOrth

set_option maxHeartbeats 2500000 in
/-- The orthogonal complement of any number of globally framed
directions in an already framed bundle over the two-sphere is
continuously framed when the remaining rank is at least three. -/
theorem onePointComplex_framed_subbundle_remove_orthonormal_sections
    {r n : ℕ} (hr : 3 ≤ r) (F : C(CpxSphere, Fin (r + n) → E))
    (hF : ∀ z, Orthonormal ℝ (F z))
    (u : C(CpxSphere, Fin n → E)) (hU : ∀ z, Orthonormal ℝ (u z))
    (hu : ∀ z j, u z j ∈ Submodule.span ℝ (range (F z))) :
    ∃ G : C(CpxSphere, Fin r → E), (∀ z, Orthonormal ℝ (G z)) ∧
      ∀ z, Submodule.span ℝ (range (G z)) =
        Submodule.span ℝ (range (F z)) ⊓ (Submodule.span ℝ (range (u z)))ᗮ := by
  induction n with
  | zero =>
    refine ⟨F, hF, fun z => ?_⟩
    simp [range_eq_empty]
  | succ n ih =>
    let v : C(CpxSphere, sphere (0 : E) 1) :=
      ⟨fun z => ⟨u z 0, mem_sphere_zero_iff_norm.mpr ((hU z).norm_eq_one 0)⟩,
        (continuous_pi_iff.mp u.continuous 0).subtype_mk _⟩
    have hDim : 3 < Fintype.card (Fin (r + (n + 1))) := by simp only [Fintype.card_fin]; omega
    obtain ⟨M, hM, hSpanM⟩ := onePointComplex_framed_subbundle_remove_unit_section
      (K := Fin (r + n)) F hF v (fun z => hu z 0) hDim (by simp [Nat.add_assoc])
    let tail : C(CpxSphere, Fin n → E) :=
      ⟨fun z i => u z i.succ, continuous_pi fun i => continuous_pi_iff.mp u.continuous i.succ⟩
    have hTail : ∀ z, Orthonormal ℝ (tail z) := fun z => (hU z).comp Fin.succ (Fin.succ_injective n)
    have hTailMem (z : CpxSphere) (j : Fin n) : tail z j ∈ Submodule.span ℝ (range (M z)) := by
      rw [hSpanM]
      exact ⟨hu z j.succ, mem_orthogonal_singleton_iff_inner_right.mpr
        ((hU z).inner_eq_zero (Fin.succ_ne_zero j).symm)⟩
    obtain ⟨G, hG, hSpan⟩ := ih M hM tail hTail hTailMem
    refine ⟨G, hG, fun z => ?_⟩
    rw [hSpan, hSpanM, inf_assoc, inf_orthogonal, Fin.range_fin_succ (u z), Submodule.span_insert]
    rfl

end

end Uniruledness.AbelianCover
