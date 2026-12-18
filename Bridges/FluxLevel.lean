module

public import Bridges.FluxIntegral

/-!
# The DNFS integral as an intrinsic scalar

A representative is the ANNS boundary integral of the unmodified
primitive. The compact set covers the level and the auxiliary cutoff.
All choices of adapted atlas and compact set give the same value.
-/

@[expose] public section
noncomputable section
namespace DivisorNeighborhoods.Kahler
open ANNS ANNS.BoxFormStokes Set Filter MeasureTheory Exterior OrientedAtlasIntegral
open scoped Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

local notation "Box" => ANNS.BoxFormStokes.Model
variable {E X A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [TopologicalSpace X] {c : A → OpenPartialHomeomorph X (Box n)}
    {d : B → OpenPartialHomeomorph X (Box n)} {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] {p : X → M}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ M] [MeasurableSpace X] {ν ρ : Measure X}
    {k : Background E M} {Ω : Form E M}

variable {u : M → ℝ} {t : ℝ} {F : ℂ}
open Boundary Coefficients TopologicalSpace

namespace Form

/-- The defining equation here uses only the boundary integral. -/
def HasDNFS (Ω : Form E M) (p : X → M) (u : M → ℝ) (t : ℝ) (F : ℂ)
    [T2Space X] [SigmaCompactSpace X] : Prop :=
  let m := Module.finrank ℂ E
  ∃ n : ℕ, 2 * m = n+1 ∧
    ∃ (A : Type) (_ : ChartedSpace (Box n) X) (_ : IsManifold 𝓘(ℝ,Box n) ∞ X)
      (c : A → OpenPartialHomeomorph X (Box n)) (C : OrientedCover c)
      (U : Domain E c p) (R : BoundaryDomainCharts c {x | u (p x) ≤ t}) (K : Compacts X),
      Marked c (u ∘ p) t R ∧
      (∀ i y, y ∈ (c i).target → 0 < (topIn p c (volumeField Ω.toBackground p m) i y).re) ∧
      (∀ x ∉ K, test Ω.toBackground p u m t x = 0) ∧
      (∀ x, u (p x) = t → x ∈ K) ∧
      flux U C R Ω.toBackground m K = F

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] [BorelSpace X]

theorem HasDNFS.integral (h : Ω.HasDNFS p u t F) (hv : Ω.IsVolume p ν)
    (hp : Continuous p) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u) :
    IntegrableOn (Ω.squareCoefficient u ∘ p) {x | u (p x) < t} ν ∧
    F = Complex.ofReal (∫ x in {z | u (p z) < t}, Ω.squareCoefficient u (p x) ∂ν) := by
  obtain ⟨n,hd,A,cs,im,c,C,U,R,K,hm,hq,hs,_,rfl⟩ := h
  exact dnfs_integral U C hv hp hd hn hq hu hm hs

theorem IsVolume.dnfs (hv : Ω.IsVolume p ν) (hp : Continuous p)
    (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0)
    {K : Compacts X} (hs : ∀ x ∉ K, test Ω.toBackground p u (Module.finrank ℂ E) t x = 0)
    (hK : ∀ x, u (p x) = t → x ∈ K) :
    ∃! F : ℂ, Ω.HasDNFS p u t F := by
  have he := hv
  obtain ⟨hf,ho,n,hd,A,cs,im,c,C,U,h⟩ := he
  have hq := U.volume_pos C hd hp Ω.isKahler h
  obtain ⟨d,C',U',R,hm,hq'⟩ := refine_cover U C hp hu hd hr hq
  let F := flux U' C' R Ω.toBackground (Module.finrank ℂ E) K
  have hF : Ω.HasDNFS p u t F :=
    ⟨n,hd,X,cs,im,d,C',U',R,K,hm,hq',hs,hK,rfl⟩
  exact ⟨F,hF,fun G hG => (hG.integral hv hp hn hu).2.trans (hF.integral hv hp hn hu).2.symm⟩

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] in
theorem HasDNFS.flat (h : Ω.HasDNFS p u t 0)
    (hp : Continuous p) (hn : 2 ≤ Module.finrank ℂ E) (hu : Regular E p u)
    (hpos : ∀ x v, 0 ≤ thetaEntry (levi E u (p x)) v)
    (hr : ∀ x, u (p x) = t → diff E u (p x) ≠ 0) :
    ∀ x, u (p x) = t → TangentialZero E u (p x) := by
  obtain ⟨n,hd,A,cs,im,c,C,U,R,K,hm,hq,hs,hK,hF⟩ := h
  let b := (Module.finBasis ℂ E).equivFun
  apply flat_of_flux U C hp Ω.isKahler hu hm hpos hr b (by simpa using hn)
  · simpa using hq
  · simpa using hs
  · exact hK
  · simpa using hF

end Form
end DivisorNeighborhoods.Kahler
