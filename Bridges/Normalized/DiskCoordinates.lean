module

public import Bridges.Normalized.DiskSeam

/-!
# Smooth disc coordinates with a common radius in §3

Work over the open annulus before restricting to the parameter circle.
The forward and backward formulas in lifted coordinates are smooth
even at the outer boundary.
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

def toUnit (a s w : ℂ) := (32 : ℂ) * normal a s w

def ofUnit (a s v : ℂ) := decode a s (v / 32)

theorem rescale {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖v / 32‖ ≤ 1/32 := by
  rw [norm_div]
  norm_num
  linarith

theorem smooth_toUnit (a : ℂ) (s : annulus) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => toUnit p.1.1 p.1.2 p.2) ((a,(s : ℂ)),w) :=
  contDiffAt_const.mul (normal_smooth a s w)

theorem smooth_ofUnit (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ContDiffAt ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => ofUnit p.1.1 p.1.2 p.2) ((a,(s : ℂ)),v) := by
  let r (p : (ℂ × ℂ) × ℂ) := (p.1,p.2 / 32)
  have h : ContDiff ℝ ∞ r := by unfold r; fun_prop
  exact (decode_smooth a s (rescale hv)).comp (f := r) ((a,(s:ℂ)),v) h.contDiffAt

theorem to_of (a : ℂ) (s : annulus) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    toUnit a s (ofUnit a s v) = v := by
  rw [toUnit,ofUnit,decode_right a s (rescale hv),mul_div_cancel₀ _ (by norm_num)]

theorem of_to (a : ℂ) (s : annulus) {w : ℂ} (hw : w ∈ disc)
    (h : ‖toUnit a s w‖ ≤ 1) : ofUnit a s (toUnit a s w) = w := by
  apply normal_inj a s (decode_mem a s (rescale h)) hw
  exact mul_left_cancel₀ (by norm_num : (32:ℂ) ≠ 0) (to_of a s h)

def readDisk (i x : Total) := (32 : ℂ) * chartCoord i x

theorem read_norm {i x : Total} (h : x ∈ (sheet i).source) : ‖readDisk i x‖ = radius x := by
  rw [readDisk,norm_mul,radius_sheet h]
  norm_num

def lifted (i : Total) (p : Local) : Local :=
  (p.1,ofUnit (ell (center i) p.1.1) p.1.2 p.2)

def writeDisk (i : Total) (p : Local) : Total := (sheet i).symm (lifted i p)

variable {i : Total} {p : Local}

theorem lifted_mem (hb : p.1.1 ∈ patchBase i) (hv : ‖p.2‖ ≤ 1) :
    lifted i p ∈ (sheet i).target :=
  ⟨hb.1,hb.2,decode_mem _ _ (rescale hv)⟩

theorem base_write (hb : p.1.1 ∈ patchBase i) (hv : ‖p.2‖ ≤ 1) :
    charts.base (writeDisk i p) = p.1 :=
  charts.base_symm (i := i) (lifted_mem hb hv)

theorem read_write (hb : p.1.1 ∈ patchBase i) (hv : ‖p.2‖ ≤ 1) :
    readDisk i (writeDisk i p) = p.2 := by
  rw [readDisk,chartCoord,writeDisk,(sheet i).right_inv (lifted_mem hb hv)]
  exact to_of _ _ hv

theorem radius_write (hb : p.1.1 ∈ patchBase i) (hv : ‖p.2‖ ≤ 1) :
    radius (writeDisk i p) = ‖p.2‖ := by
  have h : writeDisk i p ∈ (sheet i).source := (sheet i).map_target (lifted_mem hb hv)
  rw [← read_norm h,read_write hb hv]

theorem write_read {x : Total} (hb : (charts.base x).1 ∈ patchBase i) (hr : radius x ≤ 1) :
    writeDisk i (charts.base x,readDisk i x) = x := by
  have hx := full_sheet hb hr
  have hw : (sheet i x).2 ∈ disc := ((sheet i).map_source hx).2.2
  have hv : ‖readDisk i x‖ ≤ 1 := (read_norm hx).trans_le hr
  have he : lifted i (charts.base x,readDisk i x) = sheet i x := by
    rw [charts.base_eq (i := i) hx]
    exact Prod.ext rfl (of_to _ (sheet i x).1.2 hw hv)
  rw [writeDisk,he,(sheet i).left_inv hx]

theorem write_cont (hb : p.1.1 ∈ patchBase i) (hv : ‖p.2‖ ≤ 1) :
    ContinuousAt (writeDisk i) p := by
  have he := ((ell (center i)).continuousAt hb.1).comp (f := fun q : Local => q.1.1)
    continuousAt_fst.fst
  let g (q : Local) := ((ell (center i) q.1.1,(q.1.2 : ℂ)),q.2)
  have hg : ContinuousAt g p :=
    (he.prodMk (continuous_subtypeVal.continuousAt.comp
      (f := fun q : Local => q.1.2) continuousAt_fst.snd)).prodMk continuousAt_snd
  have hd : ContinuousAt (lifted i) p := continuousAt_fst.prodMk
    ((smooth_ofUnit _ p.1.2 hv).continuousAt.comp (f := g) hg)
  exact ((sheet i).continuousAt_symm (lifted_mem hb hv)).comp (f := lifted i) hd

end DivisorNeighborhoods.Gamma.Family.Tubes
