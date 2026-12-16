import Uniruledness.AbelianCover.TransportedLoopNormalClosure
import Uniruledness.AbelianCover.RelatorSlidesInTrivialPresentation

/-! A band joining two attaching circles acts on the
distinguished class by the corresponding relator slide. -/

namespace Uniruledness.AbelianCover

open Function Set Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X] {a b c d : X}

/-- The two routes around a path homotopy with moving
endpoints give the same path class. -/
theorem path_classes_across_band
    (p : Path a b) (q : Path c d) (H : p.toContinuousMap.Homotopy q.toContinuousMap)
    (r : Path a c) (s : Path b d)
    (hr : ∀ t, r t = H (t, 0)) (hs : ∀ t, s t = H (t, 1)) :
    mk (p.trans s) = mk (r.trans q) := by
  apply Path.Homotopic.Quotient.eq.mpr
  obtain ⟨U⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  let r' := (H.evalAt 0).cast p.source.symm q.source.symm
  let s' := (H.evalAt 1).cast p.target.symm q.target.symm
  have hr' : r' = r := by
    ext t
    exact (hr t).symm
  have hs' : s' = s := by
    ext t
    exact (hs t).symm
  have hp : (Path.id.map p.continuous).cast p.source.symm p.target.symm = p := by
    ext t
    rfl
  have hq : (Path.id.map q.continuous).cast q.source.symm q.target.symm = q := by
    ext t
    rfl
  exact ⟨(U.pathCast p.source.symm q.target.symm).cast
    ((Path.cast_trans _ _ _ _ _).trans (congrArg₂ Path.trans hp hs'))
    ((Path.cast_trans _ _ _ _ _).trans (congrArg₂ Path.trans hr' hq))⟩

/-- Replace the first arc of the distinguished loop by
the other three sides of the band followed by the
oppositely oriented complementary retained arc. -/
def handleSlideLoop (pRest : Path b a) (qRest : Path d c) (r : Path a c) (s : Path b d) : Path a a :=
  ((r.trans qRest.symm).trans s.symm).trans pRest

/-- The geometric replacement of arcs along a band
multiplies the distinguished class by the transported
inverse of the retained class. -/
theorem handleSlideLoop_class
    (p : Path a b) (pRest : Path b a) (q : Path c d) (qRest : Path d c)
    (H : p.toContinuousMap.Homotopy q.toContinuousMap)
    (r : Path a c) (s : Path b d)
    (hr : ∀ t, r t = H (t, 0)) (hs : ∀ t, s t = H (t, 1)) :
    FundamentalGroup.fromPath (mk (handleSlideLoop pRest qRest r s)) =
      FundamentalGroup.fromPath (mk (p.trans pRest)) * transportedLoop r (q.trans qRest).symm := by
  have he := path_classes_across_band p q H r s hr hs
  rw [mk_trans, mk_trans] at he
  have hP : mk p = ((mk r).trans (mk q)).trans (mk s).symm := by
    rw [← he, trans_assoc, trans_symm, trans_refl]
  have hS : (mk s).symm = (mk q).symm.trans ((mk r).symm.trans (mk p)) := by
    rw [hP, trans_assoc, ← trans_assoc (mk r).symm (mk r), symm_trans, refl_trans,
      ← trans_assoc (mk q).symm (mk q), symm_trans, refl_trans]
  change FundamentalGroup.fromPath (mk (handleSlideLoop pRest qRest r s)) =
    FundamentalGroup.fromPath
      ((mk ((r.trans (q.trans qRest).symm).trans r.symm)).trans (mk (p.trans pRest)))
  apply congrArg FundamentalGroup.fromPath
  simp only [handleSlideLoop, mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]
  rw [hS, trans_assoc, trans_assoc]

/-- Reversing the retained circle inverts its transported class. -/
theorem transportedLoop_symm (r : Path a c) (q : Path c c) :
    transportedLoop r q.symm = (transportedLoop r q)⁻¹ := by
  change FundamentalGroup.fromPath (mk ((r.trans q.symm).trans r.symm)) =
    FundamentalGroup.fromPath ((mk ((r.trans q).trans r.symm)).symm)
  apply congrArg FundamentalGroup.fromPath
  simp only [mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]
  have h : (mk r).symm.symm = mk r := by rw [← mk_symm, ← mk_symm, Path.symm_symm]
  rw [h]

/-- A band realizes the relator slide over the retained
class, which may use any reference path to the basepoint. -/
theorem relatorSlide_of_band
    (p : Path a b) (pRest : Path b a) (q : Path c d) (qRest : Path d c)
    (H : p.toContinuousMap.Homotopy q.toContinuousMap)
    (r : Path a c) (s : Path b d)
    (hr : ∀ t, r t = H (t, 0)) (hs : ∀ t, s t = H (t, 1))
    (rels : Set (FundamentalGroup X a)) (u : Path a c)
    (hRetained : transportedLoop u (q.trans qRest) ∈ rels) :
    RelatorSlide rels (FundamentalGroup.fromPath (mk (p.trans pRest)))
      (FundamentalGroup.fromPath (mk (handleSlideLoop pRest qRest r s))) := by
  let v := FundamentalGroup.fromPath (mk (r.trans u.symm))
  refine ⟨v⁻¹, transportedLoop u (q.trans qRest), hRetained, Or.inr ?_⟩
  rw [handleSlideLoop_class p pRest q qRest H r s hr hs, transportedLoop_symm,
    transportedLoop_conjugate r u]
  change _ * (v⁻¹ * _ * v)⁻¹ = _ * (v⁻¹ * _⁻¹ * (v⁻¹)⁻¹)
  group

end

end Uniruledness.AbelianCover
