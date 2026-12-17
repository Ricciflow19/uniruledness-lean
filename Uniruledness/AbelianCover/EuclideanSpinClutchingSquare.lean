import Uniruledness.AbelianCover.EuclideanRotationGroup
import Uniruledness.AbelianCover.EuclideanSpinMonodromy
import Mathlib.Topology.Homotopy.Product

/-! A based rotation loop fills a square with three constant sides
precisely when its Spin sign is trivial. Pointwise multiplication of
loops adds the mod-two signs. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pointwise multiplication of loops at the identity. -/
def basedPathPointwiseMul {e : G} (he : e = 1) (p q : Path e e) : Path e e where
  toFun t := p t * q t
  continuous_toFun := p.continuous.mul q.continuous
  source' := by rw [p.source, q.source, he, one_mul]
  target' := by rw [p.target, q.target, he, one_mul]

private theorem transRefl_mul_reflTrans {e : G} (he : e = 1) (p q : Path e e) :
    basedPathPointwiseMul he (p.trans (Path.refl e)) ((Path.refl e).trans q) = p.trans q := by
  ext t
  change (p.trans (Path.refl e)) t * ((Path.refl e).trans q) t = _
  simp only [Path.trans_apply, Path.refl_apply]
  split_ifs <;> simp [he]

/-- Pointwise multiplication of based loops is homotopic to
concatenation. -/
theorem basedPathPointwiseMul_homotopic_trans {e : G} (he : e = 1) (p q : Path e e) :
    (basedPathPointwiseMul he p q).Homotopic (p.trans q) := by
  let F := Path.Homotopy.transRefl p
  let H := Path.Homotopy.reflTrans q
  let h : (p.trans q).Homotopy (basedPathPointwiseMul he p q) :=
    { toFun z := F z * H z
      continuous_toFun := F.continuous.mul H.continuous
      map_zero_left t := by
        rw [F.apply_zero, H.apply_zero, ← transRefl_mul_reflTrans he p q]
        rfl
      map_one_left t := by
        rw [F.apply_one, H.apply_one]
        rfl
      prop' s t ht := by
        rcases ht with ht | ht
        · subst t
          change F (s, 0) * H (s, 0) = (p.trans q) 0
          rw [Path.Homotopy.source F, Path.Homotopy.source H, (p.trans q).source, he, one_mul]
        · obtain rfl : t = 1 := ht
          change F (s, 1) * H (s, 1) = (p.trans q) 1
          rw [Path.Homotopy.target F, Path.Homotopy.target H, (p.trans q).target, he, one_mul] }
  exact ⟨h.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev R := EuclideanRotationSpace E
private abbrev eR := euclideanSpinProjection (1 : S E)

local instance euclideanSpinClutchingSquareNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinClutchingSquareNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

private theorem rotationBase_eq_one : eR (E := E) = 1 := map_one euclideanSpinProjectionHom

/-- Multiply two rotation loops by composing their operators at each parameter value. -/
def euclideanRotationLoopMul (p q : Path (eR (E := E)) eR) : Path (eR (E := E)) (eR (E := E)) :=
  basedPathPointwiseMul (rotationBase_eq_one (E := E)) p q

/-- The Spin signs multiply under pointwise composition of rotations. -/
theorem euclideanSpinLoopSign_mul_loops (u : sphere (0 : E) 1) (p q : Path (eR (E := E)) eR) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk (euclideanRotationLoopMul p q))) =
      euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk p)) *
        euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk q)) := by
  have h := (Path.Homotopic.Quotient.eq.mpr
    (basedPathPointwiseMul_homotopic_trans (rotationBase_eq_one (E := E)) p q))
  change Path.Homotopic.Quotient.mk (euclideanRotationLoopMul p q) =
    Path.Homotopic.Quotient.mk (p.trans q) at h
  rw [h, Path.Homotopic.Quotient.mk_trans]
  change euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk q) * FundamentalGroup.fromPath (.mk p)) = _
  rw [map_mul, mul_comm]

/-- For rank at least three the Spin sign is the exact obstruction
to filling a based rotation loop, keeping the other three sides of
the square at the identity throughout. -/
theorem euclideanSpinLoopSign_eq_one_iff_fills_square (u : sphere (0 : E) 1)
    (hE : 3 ≤ Module.finrank ℝ E) (p : Path (eR (E := E)) eR) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk p)) = 1 ↔
      ∃ H : C(unitInterval × unitInterval, R (E := E)),
        (∀ t, H (0, t) = p t) ∧ (∀ t, H (1, t) = eR) ∧
        (∀ s, H (s, 0) = eR) ∧ (∀ s, H (s, 1) = eR) := by
  rw [euclideanSpinLoopSign_eq_one_iff_nullhomotopic u hE]
  constructor
  · intro h
    have hPath : Path.Homotopic.Quotient.mk p = .mk (Path.refl eR) := congrArg FundamentalGroup.toPath h
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hPath
    exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one, Path.Homotopy.source H, Path.Homotopy.target H⟩
  · rintro ⟨H, h0, h1, hLeft, hRight⟩
    let F : p.Homotopy (Path.refl eR) :=
      { toContinuousMap := H
        map_zero_left := h0
        map_one_left := h1
        prop' := by
          intro s t ht
          rcases ht with ht | ht
          · subst t
            change H (s, 0) = p 0
            rw [hLeft, p.source]
          · obtain rfl : t = 1 := ht
            change H (s, 1) = p 1
            rw [hRight, p.target] }
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr ⟨F⟩)

end

end Uniruledness.AbelianCover
