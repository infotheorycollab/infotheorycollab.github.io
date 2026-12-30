import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Degradation

/-! Finite information model. With no length side channel the output consists
of the surviving symbols in order, followed by padding. Thus its length is
visible and there is no information about deleted positions in the padding. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real Filter Topology
abbrev Interior := Set.Ioo (0:ℝ) 1
abbrev Output (n : ℕ) := Fin n → Option Bool

def pack {n : ℕ} (x m : Word n) : Output n :=
  let bits := (List.finRange n).filterMap (fun i => if m i then some (x i) else none)
  fun j => bits[j.val]?

noncomputable def deletion {q : ℝ} (hq : q ∈ Interior) (n : ℕ) :
    DMC (Word n) (Output n) :=
  let M := iidDist (ProbDist.bernoulli q hq.1.le hq.2.le) n
  { trans := fun x => (M.map (pack x)).pmf
    nonneg := fun x => (M.map (pack x)).nonneg
    sum_one := fun x => (M.map (pack x)).sum_one }

/-- Draw independent flips at all sites, then discard the flips at deleted
sites. In particular, deletion and substitution have independent randomness. -/
noncomputable def channel {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior) (n : ℕ) :=
  cascade ((symm ρ ⟨hr.1.le,hr.2.le⟩).power n) (deletion hq n)

/-- Capacity of one n-site block, nats per expected survivor. -/
noncomputable def rate (ρ q : ℝ) (n : ℕ) :=
  if h : ρ ∈ Interior ∧ q ∈ Interior then
    (channel h.1 h.2 n).capacity * log 2 / (n*q)
  else 0

theorem rate_nonneg (ρ q : ℝ) (n : ℕ) : 0 ≤ rate ρ q n := by
  unfold rate
  split
  · rename_i h
    have hp := h.2.1
    have hc : 0 ≤ (channel h.1 h.2 n).capacity :=
      le_trans (mutualInfo_nonneg _) (dmc_mutualInfo_le_capacity _ ProbDist.uniform)
    have hl : 0 < log 2 := log_pos (by norm_num)
    positivity
  · exact le_rfl

/-- Information capacity via the infimum over positive block lengths. -/
noncomputable def capacity (ρ q : ℝ) := sInf (rate ρ q '' Set.Ioi (0:ℕ))

theorem capacity_nonneg (ρ q : ℝ) : 0 ≤ capacity ρ q := by
  unfold capacity
  refine le_csInf ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨n,_,rfl⟩
  exact rate_nonneg _ _ _

theorem capacity_le (ρ q : ℝ) {n : ℕ} (hn : 0 < n) : capacity ρ q ≤ rate ρ q n := by
  unfold capacity
  refine csInf_le ?_ ⟨n,hn,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m,_,rfl⟩
  exact rate_nonneg _ _ _

theorem capacity_mono {ρ σ q : ℝ} (hr : ρ ∈ Interior) (hs : σ ∈ Interior)
    (hq : q ∈ Interior) (h : ρ ≤ σ) : capacity ρ q ≤ capacity σ q := by
  unfold capacity
  refine le_csInf ⟨_, 1, by simp, rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  apply le_trans (capacity_le ρ q hn)
  unfold rate
  rw [dite_eq_left ⟨hr,hq⟩, dite_eq_left ⟨hs,hq⟩]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) hq.1.le)
  exact mul_le_mul_of_nonneg_right (degradation (deletion hq n) hr hs h)
    (log_nonneg (by norm_num))

noncomputable def limitRate (ρ : ℝ) := sInf (capacity ρ '' Interior)

theorem limitRate_le (ρ : ℝ) {q : ℝ} (hq : q ∈ Interior) :
    limitRate ρ ≤ capacity ρ q := by
  unfold limitRate
  refine csInf_le ?_ ⟨q,hq,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨r,_,rfl⟩
  exact capacity_nonneg _ _

theorem limitRate_mono : MonotoneOn limitRate Interior := by
  intro ρ hr σ hs h
  unfold limitRate
  refine le_csInf ⟨_, 1/2, by constructor <;> norm_num, rfl⟩ ?_
  rintro _ ⟨q,hq,rfl⟩
  exact (limitRate_le ρ hq).trans (capacity_mono hr hs hq h)

/-- Deduce the actual endpoint limit from the fragmentation ordering
(Rahmati and Duman, 2015, eq. 13). -/
theorem thinning_limit {ρ : ℝ} (h : MonotoneOn (capacity ρ) Interior) :
    Tendsto (capacity ρ) (𝓝[>] 0) (𝓝 (limitRate ρ)) := by
  have hpos : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q := self_mem_nhdsWithin
  have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hpos, hid.eventually (gt_mem_nhds zero_lt_one)] with q hp hl
    exact hb.trans_le (limitRate_le ρ ⟨hp,hl⟩)
  · intro b hb
    obtain ⟨_,⟨q,hq,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
      (show (capacity ρ '' Interior).Nonempty from ⟨_,1/2,by constructor <;> norm_num,rfl⟩) hb
    filter_upwards [hpos, hid.eventually (gt_mem_nhds hq.1)] with r hp hl
    exact (h ⟨hp,lt_trans hl hq.2⟩ hq (le_of_lt hl)).trans_lt hlt

run_cmd do
  for result in #[``rate_nonneg, ``capacity_nonneg, ``capacity_le, ``capacity_mono,
      ``limitRate_le, ``limitRate_mono, ``thinning_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
