module

public import Bridges.Normalized.ClosedFamily

/-!
# Restriction to the interiors in §3

The same open subset works for all parameters on the circle.
The union of the outer boundaries is compact and avoids the divisor.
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

theorem interiors (z : Circle) :
    range (inclusion.total z) = domain ∩ param ⁻¹' {unitParam z} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.property.2,foot_param.mp y.property.1⟩
  · rintro ⟨hr,hz⟩
    change radius x < 1 at hr
    change param x = unitParam z at hz
    have he : ‖charts.projection x‖ = 1 := by
      rw [projection_eq,hz]
      exact Circle.norm_coe z
    let y : Closed := ⟨x,he,hr.le⟩
    exact ⟨⟨y,foot_param.mpr hz,hr⟩,rfl⟩

theorem curve_interior : range charts.zero ⊆ domain :=
  fun x h => ((zero_iff x).mp h).trans_lt zero_lt_one

theorem outer :
    IsCompact {x : Total | ‖charts.projection x‖ = 1 ∧ radius x = 1} ∧
    Disjoint {x : Total | ‖charts.projection x‖ = 1 ∧ radius x = 1} (range charts.zero) := by
  constructor
  · have e : {x : Total | ‖charts.projection x‖ = 1 ∧ radius x = 1} =
        inclusion.j '' {x | x ∉ range (tubes.incl (tubes.base x).2)} := by
      ext x
      constructor
      · rintro ⟨he,hr⟩
        let y : Closed := ⟨x,he,hr.le⟩
        refine ⟨y,?_,rfl⟩
        change y ∉ range (tubes.incl (tubes.base y).2)
        rw [tubes.interior]
        exact fun h => (ne_of_lt (show radius x < 1 from h.2)) hr
      · rintro ⟨y,hy,rfl⟩
        refine ⟨y.property.1,le_antisymm y.property.2 (le_of_not_gt ?_)⟩
        intro h
        apply hy
        rw [tubes.interior]
        exact ⟨rfl,h⟩
    rw [e]
    exact tubes.outer.image inclusion.embedding.continuous
  · exact Set.disjoint_left.mpr fun x hx hy =>
      one_ne_zero (hx.2.symm.trans ((zero_iff x).mp hy))

theorem curve_range (z : Circle) :
    inclusion.total z '' tubes.curve z = range charts.zero ∩ param ⁻¹' {unitParam z} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(inclusion.zero _).mpr hy,foot_param.mp y.property.1⟩
  · rintro ⟨hy,hz⟩
    have hm : x ∈ range (inclusion.total z) := by
      rw [interiors]
      exact ⟨curve_interior hy,hz⟩
    obtain ⟨y,rfl⟩ := hm
    exact ⟨y,(inclusion.zero _).mp hy,rfl⟩

end DivisorNeighborhoods.Gamma.Family.Tubes
