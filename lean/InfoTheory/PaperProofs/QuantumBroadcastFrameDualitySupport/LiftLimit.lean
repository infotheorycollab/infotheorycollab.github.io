import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftMoment
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.RenyiLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

abbrev Param (G U : Type) [Fintype U] := G × stdSimplex ℝ U

def val (V : G → Matrix D U ℂ) (a : ℝ) (x : Param G U) := score (V x.1) x.2.val a

lemma range_val (V : G → Matrix D U ℂ) (a : ℝ) :
    range (val V a) = {x | ∃ g p, p ∈ stdSimplex ℝ U ∧ score (V g) p a = x} := by
  ext x
  constructor
  · rintro ⟨⟨g,p,hp⟩,rfl⟩
    exact ⟨g,p,hp,rfl⟩
  rintro ⟨g,p,hp,rfl⟩
  exact ⟨(g,⟨p,hp⟩),rfl⟩

lemma val_cont [TopologicalSpace G] [DiscreteTopology G] (V : G → Matrix D U ℂ)
    (h : ∀ g, UnitColumns (V g)) {a : ℝ} (ha : 1 ≤ a) : Continuous (val V a) := by
  apply continuous_prod_of_discrete_left.mpr
  intro g
  apply (continuousOn_iff_continuous_restrict (s:=stdSimplex ℝ U) (f:=fun p => score (V g) p a)).mp
  rcases ha.eq_or_lt with rfl|ha
  · have he := (ensemble (V g) (h g)).cont.div_const (log 2)
    exact he.congr (by intro p _; simp [score,Ensemble.objective,state_eq])
  exact continuous_score (h g) ha

lemma pointwise {V : Matrix D U ℂ} (h : UnitColumns V) (hc : Cited U)
    {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) :
    MonotoneOn (score V p) (Ici 1) ∧ Tendsto (score V p) (𝓝[>] 1) (𝓝 (score V p 1)) := by
  obtain ⟨hm,hl⟩ := hc _ (gram_psd V p) (gram_trace h hp) p hp (gram_supported V p)
  rw [rel_eq h hp.1] at hl
  have e (a : ℝ) (ha : 1 < a) : score V p a = div (gram V p) p a :=
    if_neg ha.ne'
  have hl' : Tendsto (score V p) (𝓝[>] 1) (𝓝 (score V p 1)) := by
    have h₀ : score V p 1 = (negS (weighted V p) - energy p) / log 2 := if_pos rfl
    rw [h₀]
    exact hl.congr' (eventually_mem_nhdsWithin.mono fun a ha => (e a ha).symm)
  refine ⟨?_,hl'⟩
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  have hb' : 1 < b := lt_of_le_of_lt ha hab
  rcases (show 1 ≤ a from ha).eq_or_lt with rfl|ha
  · apply le_of_tendsto hl'
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hb').filter_mono nhdsWithin_le_nhds]
      with c hc hcb
    rw [e c hc,e b hb']
    exact hm hc hb' hcb.le
  rw [e a ha,e b hb']
  exact hm ha hb' hab.le

variable [Fintype G] [Nonempty G] [Nonempty U]
theorem maximum (V : G → Matrix D U ℂ) (h : ∀ g, UnitColumns (V g))
    (a : ℝ) (ha : 1 ≤ a) : IsGreatest (range (val V a)) (gamma V a) := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  have hk := isCompact_range (val_cont V h ha)
  rw [gamma,← range_val]
  exact ⟨hk.sSup_mem (range_nonempty _),fun _ hx => le_csSup hk.bddAbove hx⟩

theorem limit (V : G → Matrix D U ℂ) (h : ∀ g, UnitColumns (V g)) (hc : Cited U) :
    MonotoneOn (gamma V) (Ici 1) ∧ Tendsto (gamma V) (𝓝[>] 1) (𝓝 (gamma V 1)) := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  exact Renyi.limit (val V) (gamma V) (maximum V h) (fun _ ha => val_cont V h ha.le)
    (fun x => (pointwise (h x.1) hc x.2.property).1)
    (fun x => (pointwise (h x.1) hc x.2.property).2)

open Lean in
run_cmd do
  for n in #[``Param, ``val, ``range_val, ``val_cont, ``pointwise, ``maximum, ``limit] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end
