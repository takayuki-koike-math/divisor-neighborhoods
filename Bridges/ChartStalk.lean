module

public import Bridges.Comparison

/-!
# The point ring in any complex chart through a point

Use an arbitrary chart through the point, so one analytic equation works
on a whole neighborhood. The vanishing ideal of the reduced support is
carried to the actual center ideal used by the Ueda jet sheaf.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods
open Filter Set Ueda
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {Y : Set M} {x z : M} {m : ℕ}

namespace ChartStalk

variable (hx : x ∈ (chartAt E z).source)
local notation "c" => chartAt E z

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [NormedSpace ℂ E] in
include hx in
theorem tendsto : Tendsto (c).symm (𝓝 (c x)) (𝓝 x) := by
  simpa only [(c).left_inv hx] using ((c).continuousAt_symm ((c).map_source hx)).tendsto

include hx in
theorem analytic {g : M → ℂ} (hg : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g u) :
    AnalyticAt ℂ (g ∘ (c).symm) (c x) := by
  apply Comparison.analytic
  rw [nhdsSet_singleton]
  filter_upwards [(tendsto hx).eventually hg,(c).open_target.eventually_mem ((c).map_source hx)]
    with u hu hu'
  exact hu.comp u (contMDiffOn_chart_symm.contMDiffAt ((c).open_target.mem_nhds hu'))

def raw (hx : x ∈ (chartAt E z).source) :
    Germ (𝓝ˢ ({c x} : Set E)) ℂ →+* Germ (𝓝ˢ ({x} : Set M)) ℂ where
  toFun a := a.compTendsto c (by simpa only [nhdsSet_singleton] using ((c).continuousAt hx).tendsto)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

def pull (hx : x ∈ (chartAt E z).source) : Comparison.Point (c x) →+* Jet.HolGerm (E := E) x where
  toFun a := ⟨raw hx a.val,by
    obtain ⟨g,hg,rfl⟩ := Comparison.representative a
    refine ⟨g ∘ c,rfl,?_⟩
    rw [nhdsSet_singleton]
    filter_upwards [((c).continuousAt hx).eventually hg.eventually_analyticAt,
      (c).open_source.eventually_mem hx] with u hu hu'
    exact hu.contDiffAt.contMDiffAt.comp u
      (contMDiffOn_chart.contMDiffAt ((c).open_source.mem_nhds hu'))⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Subtype.ext (map_add (raw hx) a.val b.val)
  map_mul' a b := Subtype.ext (map_mul (raw hx) a.val b.val)

theorem pull_rep (a : Jet.HolGerm (E := E) x) (g : M → ℂ)
    (hg : (↑g : Germ (𝓝ˢ ({x} : Set M)) ℂ) = a.val)
    (ha : AnalyticAt ℂ (g ∘ (c).symm) (c x)) :
    pull hx (Comparison.pointGerm _ ha) = a := by
  apply Subtype.ext
  rw [← hg]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(c).open_source.eventually_mem hx] with u hu
  exact congrArg g ((c).left_inv hu)

theorem pull_bijective : Function.Bijective (pull hx) := by
  constructor
  · intro a b he
    obtain ⟨g,hg,rfl⟩ := Comparison.representative a
    obtain ⟨h,hh,rfl⟩ := Comparison.representative b
    have ht : g ∘ c =ᶠ[𝓝ˢ ({x} : Set M)] h ∘ c := Germ.coe_eq.mp (congrArg Subtype.val he)
    rw [nhdsSet_singleton] at ht
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [nhdsSet_singleton,← (c).map_nhds_eq hx]
    exact ht
  · intro a
    obtain ⟨g,he,hg⟩ := a.property
    rw [nhdsSet_singleton] at hg
    exact ⟨_,pull_rep hx a g he (analytic hx hg)⟩

theorem center_mem (Y : Set M) (a : Comparison.Point (c x)) :
    pull hx a ∈ centerStalkIdeal 𝓘(ℂ,E) Y x ↔
      a ∈ centerStalkIdeal 𝓘(ℂ,E) ((c).symm ⁻¹' Y) (c x) := by
  obtain ⟨g,hg,rfl⟩ := Comparison.representative a
  rw [mem_centerStalkIdeal_representative 𝓘(ℂ,E) Y x _ (g ∘ c) rfl,
    mem_centerStalkIdeal_representative 𝓘(ℂ,E) _ _ _ g rfl,
    eventually_nhdsWithin_iff,eventually_nhdsWithin_iff,← (c).map_nhds_eq hx,eventually_map]
  apply eventually_congr
  filter_upwards [(c).open_source.eventually_mem hx] with u hu
  simp only [Function.comp_apply,mem_preimage,(c).left_inv hu]

def transport (hx : x ∈ (chartAt E z).source) :
    Ideal (Comparison.Point (c x)) →+* Ideal (Jet.HolGerm (E := E) x) :=
  Ideal.mapHom (pull hx)

theorem center_eq (Y : Set M) :
    centerStalkIdeal 𝓘(ℂ,E) Y x =
      transport hx (centerStalkIdeal 𝓘(ℂ,E) ((c).symm ⁻¹' Y) (c x)) := by
  apply Ideal.ext
  intro a
  rw [transport,Ideal.mapHom_apply,Ideal.mem_map_iff_of_surjective _ (pull_bijective hx).2]
  constructor
  · obtain ⟨b,rfl⟩ := (pull_bijective hx).2 a
    exact fun h => ⟨b,(center_mem hx Y b).mp h,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact (center_mem hx Y b).mpr hb

end ChartStalk
end DivisorNeighborhoods
