module

public import Bridges.Normalized.DiskRadius

/-!
# The entire small disc in each sheet of the suspension

A given point of the quotient need not have a representative in every
sheet above its base. On the chosen tubes this follows from the
uniform inverse estimate at the upper seam.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Gamma.Family.Tubes
open ANNS.ChapterIII ComplexTangent ComplexGeometry Filter Set Projection
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.Suspension
open scoped Manifold ContDiff Topology Classical ENat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4600

theorem change_lift (s : annulus) {a b u : ℂ}
    (ha : a ∈ (MarkedFiber.model 1).strip) (hb : b ∈ (MarkedFiber.model 1).strip)
    (he : squareProjection a = squareProjection b) (hu : u ∈ disc)
    (hs : ‖normal a s u‖ ≤ 1/32) :
    ∃ v ∈ disc, Crossing a b u v s := by
  have hav : -(1 : ℝ)/4 < a.im ∧ a.im < 5/4 := by
    simpa [Data.strip,MarkedFiber.periods] using ha
  have hbv : -(1 : ℝ)/4 < b.im ∧ b.im < 5/4 := by
    simpa [Data.strip,MarkedFiber.periods] using hb
  rcases zero_crossing ha hb he s with h | h | h
  · exact ⟨u,hu,.inl ⟨h.1,rfl⟩⟩
  · have hl : a.im ≤ 1/4 := by linarith [h.1,hbv.2]
    have hh : 3/4 ≤ b.im := by linarith [h.1,hav.1]
    let m := (‖(s : ℂ)‖ : ℂ) / (s : ℂ)
    have hn : 0 < ‖(s : ℂ)‖ := lt_trans (by norm_num : (0:ℝ) < 3/4) s.property.1
    have hm : ‖m‖ = 1 := by
      unfold m
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
    rw [lower hl] at hs
    have hd : ‖m * u‖ ≤ 1/32 := by rwa [norm_mul,hm,one_mul]
    refine ⟨_,decode_mem b s hd,.inr (.inl ⟨h.1,?_⟩)⟩
    have hv := decode_right b s hd
    rw [upper hh] at hv
    have hnz : m ≠ 0 := norm_ne_zero_iff.mp (hm.trans_ne one_ne_zero)
    exact mul_left_cancel₀ hnz hv.symm
  · have hl : b.im ≤ 1/4 := by linarith [h.1,hav.2]
    have e : Crossing a b u (poly s u) s := .inr (.inr ⟨h.1,rfl⟩)
    rw [norm_cross ha hb e,lower hl] at hs
    refine ⟨poly s u,?_,e⟩
    rw [disc,Metric.mem_ball,dist_zero_right]
    linarith

def patchBase (i : Total) : Set Square :=
  (ell (center i)).source ∩ (ell (center i)) ⁻¹' (MarkedFiber.model 1).strip

theorem open_patchBase (i : Total) : IsOpen (patchBase i) :=
  (ell (center i)).continuousOn.isOpen_inter_preimage (ell (center i)).open_source
    (MarkedFiber.model 1).open_strip

theorem above {i x : Total} (h : x ∈ (sheet i).source) :
    (charts.base x).1 ∈ patchBase i := by
  rw [charts.base_eq (i := i) h]
  have ht := (sheet i).map_source h
  exact ⟨ht.1,ht.2.1⟩

theorem full_sheet {i x : Total} (hb : (charts.base x).1 ∈ patchBase i)
    (hr : radius x ≤ 1) : x ∈ (sheet i).source := by
  obtain ⟨⟨⟨s,a,u⟩,ha⟩,rfl⟩ := onto x
  rw [← point_of ha] at hb hr ⊢
  change (sheet (point (s,a,u)) (point (s,a,u))).1.1 ∈ patchBase i at hb
  rw [base_of_point ha] at hb
  change squareProjection a ∈ patchBase i at hb
  rw [radius_point ha] at hr
  change 32 * ‖normal a s u‖ ≤ 1 at hr
  have he := (ell_proj (center i) hb.1).symm
  obtain ⟨v,hv,h⟩ := change_lift s ha.1 hb.2 he ha.2 (by linarith)
  let q : Local := ((squareProjection a,s),v)
  have ht : q ∈ (sheet i).target := ⟨hb.1,hb.2,hv⟩
  have eq : point (s,a,u) = (sheet i).symm q :=
    (point_eq ha ht.2).mpr ⟨rfl,he,h⟩
  rw [eq]
  exact (sheet i).map_target ht

def index (p : Base) : Total := charts.zero (p.1,unitParam p.2)

theorem covers (p : Base) : p.1 ∈ patchBase (index p) := by
  have h := above (cover (index p))
  rw [index,charts.base_zero] at h
  exact h

end DivisorNeighborhoods.Gamma.Family.Tubes
