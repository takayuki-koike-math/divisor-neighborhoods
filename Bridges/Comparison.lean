module

public import Bridges.Germs
public import Bridges.Jet

/-!
# Comparing Ueda's point germs with Oka's recentered germs

On a finite-dimensional complex vector space, the ring isomorphism
below identifies the actual center ideal used by the Ueda jet sheaf
with the ANNS stalk of the vanishing sheaf. It transports both branch
products in Lemma 4.1 to the local rings of that jet sheaf.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Filter Ueda
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII.Vanishing (idealAt mem_idealAt_iff)

namespace DivisorNeighborhoods.Comparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {x : E} {S : Set E}

/-- Point germs in the local ring used for Ueda jets. -/
abbrev Point (x : E) := Jet.HolGerm (E := E) x

/-- Complex smoothness on a neighborhood implies analyticity by Oka's
finite-dimensional Cauchy theorem. -/
theorem analytic {g : E → ℂ}
    (h : ∀ᶠ z in 𝓝ˢ ({x} : Set E), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g z) :
    AnalyticAt ℂ g x := by
  rw [nhdsSet_singleton] at h
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ g V :=
    fun _ hz => (show ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g _ from hV hz).contDiffAt.differentiableAt
      (by simp) |>.differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn ho hd x hx

/-- Ueda point germ of an analytic representative. -/
def pointGerm (g : E → ℂ) (hg : AnalyticAt ℂ g x) : Point x :=
  HolomorphicAlong.ofFun 𝓘(ℂ, E) g (by
    rw [nhdsSet_singleton]
    exact hg.eventually_analyticAt.mono fun _ h => h.contDiffAt.contMDiffAt)

theorem representative (a : Point x) :
    ∃ (g : E → ℂ) (hg : AnalyticAt ℂ g x), pointGerm g hg = a := by
  obtain ⟨g, he, h⟩ := a.property
  exact ⟨g, analytic h, Subtype.ext he⟩

/-- Translation of arbitrary function germs from x to the origin. -/
def translate (x : E) : Germ (𝓝ˢ ({x} : Set E)) ℂ →+* Germ (𝓝 (0 : E)) ℂ where
  toFun := Germ.map' (fun g z => g (z + x)) (fun _ _ h =>
    h.comp_tendsto (show Tendsto (fun z : E => z + x) (𝓝 0) (𝓝ˢ ({x} : Set E)) by
      simpa only [nhdsSet_singleton, id_eq, zero_add] using
        (continuousAt_id.add_const x).tendsto (x := (0 : E))))
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)
  map_mul' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)

/-- Recenter a holomorphic point germ, keeping its ring structure. -/
def toOka (x : E) : Point x →+* Oka.HolGerm E where
  toFun a := ⟨translate x a.val, by
    obtain ⟨g, hg, rfl⟩ := representative a
    exact (Oka.germAt g x hg).property⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Subtype.ext (map_add (translate x) f.val g.val)
  map_mul' f g := Subtype.ext (map_mul (translate x) f.val g.val)

theorem toOka_bijective (x : E) : Function.Bijective (toOka x) := by
  constructor
  · intro a b hab
    obtain ⟨g, hg, rfl⟩ := representative a
    obtain ⟨k, hk, rfl⟩ := representative b
    have he : g =ᶠ[𝓝 x] k := (Oka.germAt_eq_iff hg hk).mp hab
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    simpa only [nhdsSet_singleton] using he
  · intro b
    obtain ⟨g, hg, rfl⟩ := Oka.exists_germAt_representative b x
    exact ⟨pointGerm g hg, rfl⟩

def stalkEquiv (x : E) : Point x ≃+* Oka.HolGerm E :=
  RingEquiv.ofBijective (toOka x) (toOka_bijective x)

@[simp] theorem stalkEquiv_pointGerm (g : E → ℂ) (hg : AnalyticAt ℂ g x) :
    stalkEquiv x (pointGerm g hg) = Oka.germAt g x hg := rfl

/-- The two definitions of the reduced stalk ideal coincide. -/
theorem center_mem {Ω : Opens E} (p : Ω) (a : Point p.val) :
    a ∈ centerStalkIdeal 𝓘(ℂ, E) S p.val ↔ stalkEquiv p.val a ∈ idealAt S p := by
  obtain ⟨g, hg, rfl⟩ := representative a
  rw [mem_centerStalkIdeal_representative 𝓘(ℂ, E) S p.val _ g rfl,
    eventually_nhdsWithin_iff, stalkEquiv_pointGerm, mem_idealAt_iff]
  constructor
  · exact fun h => ⟨g, hg, rfl, h⟩
  · rintro ⟨k, hk, he, hz⟩
    filter_upwards [(Oka.germAt_eq_iff hk hg).mp he, hz] with z heq hv
    exact fun h => heq.symm.trans (hv h)

/-- Transport ideals from Oka's local ring back to Ueda's. -/
def transport (x : E) : Ideal (Oka.HolGerm E) →+* Ideal (Point x) :=
  Ideal.mapHom (stalkEquiv x).symm

theorem center_eq {Ω : Opens E} (p : Ω) (S : Set E) :
    centerStalkIdeal 𝓘(ℂ, E) S p.val = transport p.val (idealAt S p) := by
  apply Ideal.ext
  intro a
  rw [center_mem p a]
  unfold transport
  rw [Ideal.mapHom_apply, Ideal.mem_map_iff_of_surjective _ (stalkEquiv p.val).symm.surjective]
  constructor
  · exact fun h => ⟨_, h, (stalkEquiv p.val).symm_apply_apply _⟩
  · rintro ⟨b, hb, rfl⟩
    simpa only [RingEquiv.apply_symm_apply] using hb

/-! ## Numbering the local branches for the jet sheaf -/

/-- The natural-number indices used in `Jet.DivisorData` come from a
bijection on a finite set. No ordering is imposed on branch germs. -/
def index (s : Finset (Oka.HolGerm E)) : ↥s ↪ ℕ where
  toFun r := (Fintype.equivFin ↥s r).val
  inj' _ _ h := (Fintype.equivFin ↥s).injective (Fin.ext h)

def indices (s : Finset (Oka.HolGerm E)) : Finset ℕ := s.attach.map (index s)

def atIndex (s : Finset (Oka.HolGerm E)) : ℕ → Oka.HolGerm E :=
  Function.extend (index s) Subtype.val (fun _ => 0)

omit [FiniteDimensional ℂ E] in
theorem atIndex_index (s : Finset (Oka.HolGerm E)) (r : ↥s) :
    atIndex s (index s r) = r.val :=
  (index s).injective.extend_apply _ _ _

omit [FiniteDimensional ℂ E] in
theorem atIndex_mem {s : Finset (Oka.HolGerm E)} {k : ℕ} (hk : k ∈ indices s) :
    atIndex s k ∈ s := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hk
  rw [atIndex_index]
  exact r.property

omit [FiniteDimensional ℂ E] in
theorem prod_indices {B : Type*} [CommMonoid B] (s : Finset (Oka.HolGerm E))
    (F : Oka.HolGerm E → B) :
    (∏ k ∈ indices s, F (atIndex s k)) = ∏ r ∈ s, F r := by
  rw [indices, Finset.prod_map]
  simp only [atIndex_index]
  exact Finset.prod_attach _ _

/-- A local equation at a point of S with a prescribed multiplicity bound.
The zero set condition is only imposed near that point. -/
structure Equation {S : Set E} (p : S) (m : ℕ) where
  w : E → ℂ
  analytic : AnalyticAt ℂ w p.val
  zero_set : ∀ᶠ z in 𝓝 p.val, z ∈ S ↔ w z = 0
  nonzero : Oka.germAt w p.val analytic ≠ 0
  bound : Germs.maxMultiplicity (Oka.germAt w p.val analytic) ≤ m

namespace Equation

variable {p : S} {m : ℕ} (e : Equation p m)

def germ : Oka.HolGerm E := Oka.germAt e.w p.val e.analytic

def factors : Finset (Oka.HolGerm E) := Germs.branches e.germ

def component (k : ℕ) : Ideal (Point p.val) :=
  transport p.val (Germs.principal (atIndex e.factors k))

def mult (k : ℕ) : ℕ := Germs.multiplicity e.germ (atIndex e.factors k)

def ideal : Ideal (Point p.val) := transport p.val (Germs.principal e.germ)

/-- The transported divisor ideal is generated by the given local function. -/
theorem ideal_eq : e.ideal = Ideal.span {pointGerm e.w e.analytic} := by
  unfold ideal transport Germs.principal germ
  rw [Ideal.mapHom_apply, Ideal.map_span, Set.image_singleton,
    ← stalkEquiv_pointGerm, RingEquiv.symm_apply_apply]

theorem bounds (k : ℕ) (hk : k ∈ indices e.factors) :
    1 ≤ e.mult k ∧ e.mult k ≤ m :=
  ⟨Germs.multiplicity_pos (atIndex_mem hk),
    (Germs.le_maxMultiplicity (atIndex_mem hk)).trans e.bound⟩

theorem reduced :
    centerStalkIdeal 𝓘(ℂ, E) S p.val = ∏ k ∈ indices e.factors, e.component k := by
  let z : (⊤ : Opens E) := ⟨p.val, trivial⟩
  calc
    _ = transport p.val (idealAt S z) := center_eq z S
    _ = transport p.val (∏ r ∈ e.factors, Germs.principal r) :=
      congrArg _ (Germs.reduced_eq_product (p := z) e.analytic e.zero_set e.nonzero)
    _ = _ := by
      rw [map_prod]
      exact (prod_indices e.factors (fun r => transport p.val (Germs.principal r))).symm

theorem weighted : e.ideal = ∏ k ∈ indices e.factors, e.component k ^ e.mult k := by
  have hn : e.germ ≠ 0 := e.nonzero
  unfold ideal
  rw [Germs.divisor_eq_product hn, map_prod]
  simp_rw [map_pow]
  exact (prod_indices e.factors
    (fun r => transport p.val (Germs.principal r) ^ Germs.multiplicity e.germ r)).symm

end Equation

variable {m : ℕ}

/-- Produce both factorization fields of the jet construction from local
analytic equations. A common bound on branch multiplicities is supplied. -/
def divisorData (hm : 0 < m) (w : ∀ p : S, Equation p m) :
    Jet.DivisorData (E := E) S m where
  positive := hm
  ideal p := (w p).ideal
  indices p := indices (w p).factors
  component p := (w p).component
  mult p := (w p).mult
  bounds p := (w p).bounds
  reduced p := (w p).reduced
  weighted p := (w p).weighted

/-- Equation (4.6) in the point rings of the jet sheaf, with the divisor
ideal written directly in terms of the unreduced analytic equation. -/
theorem cofinal (hm : 0 < m) (w : ∀ p : S, Equation p m) (p : S) (q : ℕ) :
    let J : Ideal (Point p.val) := Ideal.span {pointGerm (w p).w (w p).analytic}
    centerStalkIdeal 𝓘(ℂ, E) S p.val ^ (m * q) ≤ J ^ q ∧
    J ^ q ≤ centerStalkIdeal 𝓘(ℂ, E) S p.val ^ q := by
  dsimp only
  rw [← (w p).ideal_eq]
  exact (divisorData hm w).cofinal p q

section Lifts

open Jet.Generator

variable {ι : Type} {μ : ℕ} {p r : S}
  {G : Jet.Generator (E := E) S (Ideals.orderFor m μ) ι}

/-- The analytic identity on an ambient neighborhood of an overlap point,
for any analytic representative of the transition germ. The coefficient
b is obtained from the same generator at a single finite order. -/
theorem transition_near (hm : 0 < m) (w : ∀ p : S, Equation p m)
    (A : ChartLift G p) (B : ChartLift G r) (x : S)
    (ha : x.val ∈ A.lift.domain) (hb : x.val ∈ B.lift.domain)
    (t : E → ℂ) (ht : AnalyticAt ℂ t x.val) (he : pointGerm t ht = (change A B x ha hb).val) :
    ∃ b : E → ℂ, AnalyticAt ℂ b x.val ∧ ∀ᶠ z in 𝓝 x.val,
      t z * B.lift.func z = A.lift.func z * (1 + (w x).w z ^ (2 * μ + 1) * b z) := by
  obtain ⟨b, h⟩ := transition_factorization (divisorData hm w) A B x ha hb
    (pointGerm (w x).w (w x).analytic) (w x).ideal_eq
  obtain ⟨k, hk, rfl⟩ := representative b
  rw [← he] at h
  refine ⟨k, hk, ?_⟩
  rw [← nhdsSet_singleton]
  change (fun z => t z * B.lift.func z) =ᶠ[𝓝ˢ ({x.val} : Set E)]
    fun z => A.lift.func z * (1 + (w x).w z ^ (2 * μ + 1) * k z)
  apply Germ.coe_eq.mp
  exact congrArg Subtype.val h

end Lifts
end DivisorNeighborhoods.Comparison
