import Uniruledness.AbelianCover.ComplexQuadraticConeResolution
import Uniruledness.AppendixA.ComplexSegreTopology

/-!
# Closedness and compact disk regions of the explicit quadratic cone resolution
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev P := ComplexProjectiveLine
private abbrev V := Fin 3 → ℂ
private abbrev E := ↥complexQuadraticResolution

local instance complexQuadraticResolutionCompactDisksLocalInstance1 : T2Space P := complexProjectivization_t2Space (Fin 2)
local instance complexQuadraticResolutionCompactDisksLocalInstance2 : CompactSpace P := complexProjectivization_compactSpace (Fin 2)

private def fiberIndex (d : Fin 2) : Fin 3 := if d = 0 then 0 else 2

private theorem fiber_value (d : Fin 2) (z s : ℂ) :
    complexQuadraticResolutionVector d z s (fiberIndex d) = s := by
  fin_cases d <;> simp [fiberIndex, complexQuadraticResolutionVector]

private def localVector (d : Fin 2) (p : P × V) : V :=
  complexQuadraticResolutionVector d (complexProjectiveLineChart d p.1) (p.2 (fiberIndex d))

private theorem localVector_continuousOn (d : Fin 2) :
    ContinuousOn (localVector d) (Prod.fst ⁻¹' (complexProjectiveLineChart d).source) := by
  let S : Set (P × V) := Prod.fst ⁻¹' (complexProjectiveLineChart d).source
  have h₁ : ContinuousOn (fun p : P × V => complexProjectiveLineChart d p.1) S :=
    (complexProjectiveLineChart d).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp)
  have h₂ : ContinuousOn (fun p : P × V => p.2 (fiberIndex d)) S :=
    ((continuous_apply _).comp continuous_snd).continuousOn
  apply continuousOn_pi.mpr
  intro j
  fin_cases d <;> fin_cases j <;>
    simp only [localVector, complexQuadraticResolutionVector, Fin.isValue, ite_true, ite_false] <;> first
    | exact h₂
    | exact h₂.mul h₁
    | exact h₂.mul (h₁.pow 2)

private theorem mem_resolution_iff_localVector_eq (d : Fin 2) (p : P × V)
    (hp : p.1 ∈ (complexProjectiveLineChart d).source) :
    p ∈ complexQuadraticResolution ↔ p.2 = localVector d p := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (complexQuadraticResolutionMap_range_iff d ⟨p, h⟩).mpr hp
    have he : complexQuadraticResolutionRaw d u = p := congrArg Subtype.val hu
    rw [← he]
    change complexQuadraticResolutionVector d u.1 u.2 = complexQuadraticResolutionVector d
      (complexProjectiveLineChart d (complexProjectiveLineMap d u.1))
      (complexQuadraticResolutionVector d u.1 u.2 (fiberIndex d))
    rw [complexProjectiveLineChart_apply_map, fiber_value]
  · intro h
    let u := (complexProjectiveLineChart d p.1, p.2 (fiberIndex d))
    have hEq : complexQuadraticResolutionRaw d u = p :=
      Prod.ext ((complexProjectiveLineChart d).left_inv hp) h.symm
    exact mem_iUnion.mpr ⟨d, ⟨u, hEq⟩⟩

/-- The quadratic resolution is a closed subspace of the projective line
times complex three-space. -/
theorem complexQuadraticResolution_isClosed : IsClosed complexQuadraticResolution := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨d, hd⟩ := complexProjectiveLineChart_cover p.1
  let S : Set (P × V) := Prod.fst ⁻¹' (complexProjectiveLineChart d).source
  have hOpen : IsOpen S := (complexProjectiveLineChart d).open_source.preimage continuous_fst
  have hPS : p ∈ S := hd
  have hC : ContinuousAt (localVector d) p := (localVector_continuousOn d).continuousAt (hOpen.mem_nhds hPS)
  have hNe : p.2 ≠ localVector d p := fun h => hp ((mem_resolution_iff_localVector_eq d p hd).mpr h)
  have hN : ∀ᶠ q in 𝓝 p, (q.2, localVector d q) ∉ diagonal V :=
    (continuous_snd.continuousAt.prodMk hC).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem hNe)
  filter_upwards [hOpen.eventually_mem hPS, hN] with q hq hNe'
  intro hE
  exact hNe' ((mem_resolution_iff_localVector_eq d q hq).mp hE)

/-- The squared norm inherited from the quadratic invariant vector, with
the middle coordinate counted twice. -/
def complexQuadraticResolutionNormSquared (p : P × V) : ℝ :=
  ‖p.2 0‖ ^ 2 + 2 * ‖p.2 1‖ ^ 2 + ‖p.2 2‖ ^ 2

theorem complexQuadraticResolutionNormSquared_continuous : Continuous complexQuadraticResolutionNormSquared := by
  have h (k : Fin 3) : Continuous (fun p : P × V => ‖p.2 k‖ ^ 2) :=
    ((continuous_apply k).comp continuous_snd).norm.pow 2
  exact ((h 0).add (continuous_const.mul (h 1))).add (h 2)

/-- In either line-bundle chart the radial invariant norm has its exact
quadratic expression in the complex fiber coordinate. -/
theorem complexQuadraticResolutionNormSquared_raw (d : Fin 2) (z s : ℂ) :
    complexQuadraticResolutionNormSquared (complexQuadraticResolutionRaw d (z, s)) =
      (1 + ‖z‖ ^ 2) ^ 2 * ‖s‖ ^ 2 := by
  fin_cases d <;> simp [complexQuadraticResolutionNormSquared, complexQuadraticResolutionRaw,
    complexQuadraticResolutionVector, norm_mul, norm_pow] <;> ring

/-- The invariant radial function is zero exactly on the exceptional zero section. -/
theorem complexQuadraticResolutionNormSquared_eq_zero_iff (p : E) :
    complexQuadraticResolutionNormSquared p.val = 0 ↔ p.val.2 = 0 := by
  constructor
  · intro h
    have h₀ := sq_nonneg ‖p.val.2 0‖
    have h₁ := sq_nonneg ‖p.val.2 1‖
    have h₂ := sq_nonneg ‖p.val.2 2‖
    unfold complexQuadraticResolutionNormSquared at h
    funext j
    fin_cases j
    · change p.val.2 0 = 0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (p.val.2 0)])
    · change p.val.2 1 = 0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (p.val.2 1)])
    · change p.val.2 2 = 0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (p.val.2 2)])
  · intro h
    simp [complexQuadraticResolutionNormSquared, h]

/-- A closed radial disk in the resolution, including the exceptional line. -/
def complexQuadraticResolutionDisk (s : ℝ) : Set E :=
  {p | complexQuadraticResolutionNormSquared p.val ≤ s ^ 2}

/-- The actual compact disk of the quadratic resolution is compact in
its inherited smooth manifold topology. -/
theorem complexQuadraticResolutionDisk_isCompact (s : ℝ) (hs : 0 ≤ s) :
    IsCompact (complexQuadraticResolutionDisk s) := by
  let K : Set (P × V) := complexQuadraticResolution ∩ {p | complexQuadraticResolutionNormSquared p ≤ s ^ 2}
  have hK : IsClosed K := complexQuadraticResolution_isClosed.inter
    (isClosed_le complexQuadraticResolutionNormSquared_continuous continuous_const)
  have hSub : K ⊆ (univ : Set P) ×ˢ Metric.closedBall (0 : V) s := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    have h (k : Fin 3) : ‖p.2 k‖ ≤ s := by
      have h0 := sq_nonneg ‖p.2 0‖
      have h1 := sq_nonneg ‖p.2 1‖
      have h2 := sq_nonneg ‖p.2 2‖
      have hNorm : complexQuadraticResolutionNormSquared p ≤ s ^ 2 := hp.2
      unfold complexQuadraticResolutionNormSquared at hNorm
      have hS : ‖p.2 k‖ ^ 2 ≤ s ^ 2 := by
        fin_cases k
        · change ‖p.2 0‖ ^ 2 ≤ s ^ 2; nlinarith
        · change ‖p.2 1‖ ^ 2 ≤ s ^ 2; nlinarith
        · change ‖p.2 2‖ ^ 2 ≤ s ^ 2; nlinarith
      exact (sq_le_sq.mp hS).trans_eq (abs_of_nonneg hs) |> (fun h' => by simpa [abs_of_nonneg (norm_nonneg _)] using h')
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hs]
    exact h
  have hCompact : IsCompact K := (isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset hK hSub
  have hImage : Subtype.val '' complexQuadraticResolutionDisk s = K := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · intro hp
      exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩
  apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
  rw [hImage]
  exact hCompact

end

end Uniruledness.AbelianCover
