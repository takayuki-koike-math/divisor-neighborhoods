module

public import Bridges.Normalized.DiskCoordinates

/-!
# The closed tubes and their interiors in §3

Restrict the smooth disc coordinates over the annulus to the parameter
circle. The tubes lie in the threefold itself, so their inclusions
are embeddings for the induced topologies.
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

open Bundle

def baseSet (i : Total) : Set Base := Prod.fst ⁻¹' patchBase i

theorem base_open (i : Total) : IsOpen (baseSet i) :=
  (open_patchBase i).preimage continuous_fst

variable {i : Total} {x : Closed}

theorem disk_source (hx : foot x ∈ baseSet i) : x.val ∈ (sheet i).source :=
  full_sheet hx x.property.2

def diskCoord (i : Total) (x : Closed) : ClosedDisk :=
  if h : foot x ∈ baseSet i then
    ⟨readDisk i x,by
      rw [Metric.mem_closedBall,dist_zero_right,read_norm (disk_source h)]
      exact x.property.2⟩
  else ⟨0,by simp⟩

theorem coord_val (h : foot x ∈ baseSet i) : (diskCoord i x : ℂ) = readDisk i x := by
  simp only [diskCoord,dite_eq_left h]

theorem coord_cont (i : Total) : ContinuousOn (diskCoord i) (foot ⁻¹' baseSet i) := by
  rw [Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
  refine ContinuousOn.congr (f := fun x : Closed => readDisk i x) ?_ (fun _ h => coord_val h)
  intro x h
  exact (continuousAt_const.mul ((chart_cont (disk_source h)).comp
    (f := fun y : Closed => y.val) continuousAt_subtypeVal)).continuousWithinAt

def input (p : Base × ClosedDisk) : Local := ((p.1.1,unitParam p.1.2),p.2.val)

theorem input_bound (p : Base × ClosedDisk) : ‖(input p).2‖ ≤ 1 := by
  simpa only [input,Metric.mem_closedBall,dist_zero_right] using p.2.property

theorem input_cont : Continuous input :=
  (continuous_fst.fst.prodMk (unit_cont.comp continuous_fst.snd)).prodMk
    (continuous_subtypeVal.comp continuous_snd)

theorem closed_mem {p : Base × ClosedDisk} (h : p.1 ∈ baseSet i) :
    ‖charts.projection (writeDisk i (input p))‖ = 1 ∧
      radius (writeDisk i (input p)) ≤ 1 := by
  rw [SuspensionCharts.projection,base_write (i := i) (p := input p) h (input_bound p),radius_write (i := i) (p := input p) h (input_bound p)]
  exact ⟨Circle.norm_coe p.1.2,input_bound p⟩

def zeroPoint (p : Base) : Closed :=
  ⟨index p,by
    unfold index
    rw [SuspensionCharts.projection,charts.base_zero,(zero_iff _).mp (mem_range_self _)]
    exact ⟨Circle.norm_coe p.2,zero_le_one⟩⟩

def diskInv (i : Total) (p : Base × ClosedDisk) : Closed :=
  if h : p.1 ∈ baseSet i then ⟨writeDisk i (input p),closed_mem h⟩ else zeroPoint p.1

variable {p : Base × ClosedDisk}

theorem inv_val (h : p.1 ∈ baseSet i) :
    (diskInv i p).val = writeDisk i (input p) := by simp only [diskInv,dite_eq_left h]

theorem inv_cont (i : Total) :
    ContinuousOn (diskInv i) (baseSet i ×ˢ (univ : Set ClosedDisk)) := by
  rw [Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
  refine ContinuousOn.congr (f := writeDisk i ∘ input) ?_ (fun _ h => inv_val h.1)
  intro p hp
  exact ((write_cont (i := i) (p := input p) hp.1 (input_bound p)).comp (f := input)
    input_cont.continuousAt).continuousWithinAt

theorem disk_left (h : foot x ∈ baseSet i) : diskInv i (foot x,diskCoord i x) = x := by
  have e : input (foot x,diskCoord i x) = (charts.base x.val,readDisk i x) :=
    Prod.ext (foot_eq x) (coord_val h)
  apply Subtype.ext
  rw [inv_val h,e]
  exact write_read h x.property.2

theorem disk_right (h : p.1 ∈ baseSet i) :
    (foot (diskInv i p),diskCoord i (diskInv i p)) = p := by
  have he : charts.base (diskInv i p).val = (input p).1 := by
    rw [inv_val h,base_write (i := i) (p := input p) h (input_bound p)]
  have hb : foot (diskInv i p) = p.1 :=
    Prod.ext (congrArg (fun q : Square × annulus => q.1) he)
      (Subtype.ext (congrArg (fun q : Square × annulus => (q.2 : ℂ)) he))
  refine Prod.ext hb (Subtype.ext ?_)
  have hm : foot (diskInv i p) ∈ baseSet i := hb.symm ▸ h
  change (diskCoord i (diskInv i p) : ℂ) = (p.2 : ℂ)
  rw [coord_val hm,inv_val h,read_write (i := i) (p := input p) h (input_bound p)]
  rfl

def frame (p : Base) : Trivialization ClosedDisk foot :=
  let i := index p
  trivialize foot foot_cont (baseSet i) (base_open i) (diskCoord i) (diskInv i)
    (coord_cont i) (inv_cont i) (fun _ h => disk_left h) (fun _ h => disk_right h)

abbrev Fiber := interiorFiber foot length

def tubes : FamilyTube Fiber Closed :=
  family foot length frame covers (by
    intro p x h
    change foot x ∈ baseSet (index p) at h
    change ‖(diskCoord (index p) x : ℂ)‖ = radius x
    rw [coord_val h,read_norm (disk_source h)])

def inclusion : TubeMap tubes (range charts.zero) where
  j := Subtype.val
  embedding := Topology.IsEmbedding.subtypeVal
  zero x := zero_iff x.val

end DivisorNeighborhoods.Gamma.Family.Tubes
