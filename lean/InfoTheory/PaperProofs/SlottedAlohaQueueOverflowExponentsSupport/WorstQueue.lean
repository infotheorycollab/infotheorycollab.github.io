import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.StationaryArcs

/-! The maximum queue and the control supremum in the effective capacity
definition. A target strictly below the supremum passes both MGF tests.
Compactness of the cleared tests gives attainment at the supremum. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
open Set Filter Topology Drift Real
open Inputs
variable {a b p q x y c d : ℝ}
def worst (u : S) := max u.1 u.2

namespace Inputs
variable (h : Inputs a b p q) (L : Law a b p q)
include h L

lemma tail_mono (Q : S → ℕ) (hQ : ∀ u, Q u ≤ worst u) (n : ℕ) :
    (h.kernel L).tail Q n ≤ (h.kernel L).tail worst n := by
  refine hasSum_le ?_ ((h.kernel L).tail_sum n Q) ((h.kernel L).tail_sum n worst)
  intro u
  by_cases hn : n ≤ Q u
  · simp [hn,hn.trans (hQ u)]
  rw [ite_eq_right hn]
  split
  · exact L.nn _
  exact le_rfl

lemma tails (n : ℕ) :
    let P := h.kernel L
    max (P.tail Prod.fst n) (P.tail Prod.snd n) ≤ P.tail worst n ∧
    P.tail worst n ≤ P.tail Prod.fst n + P.tail Prod.snd n := by
  let P := h.kernel L
  refine ⟨max_le (h.tail_mono L _ (fun _ => le_max_left _ _) n)
    (h.tail_mono L _ (fun _ => le_max_right _ _) n),?_⟩
  refine hasSum_le ?_ (P.tail_sum n worst) ((P.tail_sum n Prod.fst).add (P.tail_sum n Prod.snd))
  intro u
  simp only [worst,le_max_iff]
  by_cases hf : n ≤ u.1 <;> by_cases hs : n ≤ u.2 <;> simp [hf,hs,P.nonneg]

lemma compare (n : ℕ) :
    let P := h.kernel L
    let r := min (Rows.exponent P Prod.fst n) (Rows.exponent P Prod.snd n)
    r - (n:ℝ)⁻¹ * log 2 ≤ Rows.exponent P worst n ∧ Rows.exponent P worst n ≤ r := by
  let P := h.kernel L
  let m := max (P.tail Prod.fst n) (P.tail Prod.snd n)
  have he : min (Rows.exponent P Prod.fst n) (Rows.exponent P Prod.snd n) =
      -((n:ℝ)⁻¹ * log m) := by
    have h₁ : 0 < P.tail Prod.fst n := (h.left L).tail_pos n
    have h₂ : 0 < P.tail Prod.snd n := (h.right L).tail_pos n
    unfold Rows.exponent m
    rcases le_total (P.tail Prod.fst n) (P.tail Prod.snd n) with hh|hh
    · rw [max_eq_right hh]
      exact min_eq_right (neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log h₁ hh) (by positivity)))
    rw [max_eq_left hh]
    exact min_eq_left (neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log h₂ hh) (by positivity)))
  have hm : 0 < m := lt_max_of_lt_left ((h.left L).tail_pos n)
  have ht : m ≤ P.tail worst n := (h.tails L n).1
  have hu : P.tail worst n ≤ 2*m := by
    rw [two_mul]
    exact (h.tails L n).2.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hh := log_le_log (hm.trans_le ht) hu
  rw [log_mul (by norm_num) hm.ne'] at hh
  change _ - _ ≤ Rows.exponent P worst n ∧ Rows.exponent P worst n ≤
    min (Rows.exponent P Prod.fst n) (Rows.exponent P Prod.snd n)
  rw [he]
  have hn : 0 ≤ (n:ℝ)⁻¹ := by positivity
  unfold Rows.exponent
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hh hn,
    mul_le_mul_of_nonneg_left (log_le_log hm ht) hn]

def achieves (P : Stationary S Ω) (d : ℝ) :=
  ∃ r, d ≤ r ∧ Tendsto (Rows.exponent P worst) atTop (𝓝 r)

lemma joint (hm : meets (h.kernel L) x) : achieves (h.kernel L) (log x) := by
  obtain ⟨⟨r,hr,hr'⟩,⟨s,hs,hs'⟩⟩ := hm
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*log 2) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (log 2)
  have hu := hr'.min hs'
  have hl := hu.sub hi
  rw [sub_zero] at hl
  exact ⟨min r s,le_min hr hs,tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (h.compare L n).1) (fun n => (h.compare L n).2)⟩

lemma pass (hd : 0 < d) (hac : achieves (h.kernel L) c) (hc : d < c) :
    OK (exp d) a b p q := by
  obtain ⟨r,hr,ht⟩ := hac
  have hx := one_lt_exp_iff.mpr hd
  obtain ⟨s,hs,hs'⟩ := exists_between (hc.trans_le hr)
  have h₁ : log (exp d) < s := by simpa using hs
  have h₂ := ht.eventually (lt_mem_nhds hs')
  refine ⟨⟨h.hp.1.le,h.hp.2⟩,⟨h.hq.1.le,h.hq.2⟩,
    (cast_T hx h.ha.1 h.hb.1 ⟨h.hp.1.le,h.hp.2⟩).mp ?_,
    (cast_T hx h.hb.1 h.ha.1 ⟨h.hq.1.le,h.hq.2⟩).mp ?_⟩
  · by_contra hn
    obtain ⟨n,hl,hu⟩ := (h₂.and ((h.left L).above hx hn h₁)).exists
    exact hu.not_ge (hl.le.trans ((h.compare L n).2.trans (min_le_left _ _)))
  by_contra hn
  obtain ⟨n,hl,hu⟩ := (h₂.and ((h.right L).above hx hn h₁)).exists
  exact hu.not_ge (hl.le.trans ((h.compare L n).2.trans (min_le_right _ _)))

end Inputs

theorem attain_target (hd : 0 < d)
    (ht : ∀ c ∈ Ioo 0 d, ∃ p q, OK (exp c) a b p q) :
    ∃ p q, OK (exp d) a b p q := by
  let A := Icc (0:ℝ) 1
  let B := Icc 0 d ×ˢ ((A ×ˢ A) ×ˢ (A ×ˢ A))
  let H := {z : ℝ × (ℝ × ℝ) × (ℝ × ℝ) |
    (F (exp z.1) a b z.2.1.1 z.2.2.1 ≤ 1-z.2.2.1 ∧
     G (exp z.1) a b z.2.1.1 z.2.1.2 z.2.2.1 ≤ 1-z.2.2.1) ∧
    (F (exp z.1) b a z.2.1.2 z.2.2.2 ≤ 1-z.2.2.2 ∧
     G (exp z.1) b a z.2.1.2 z.2.1.1 z.2.2.2 ≤ 1-z.2.2.2)}
  have hc : IsCompact A := isCompact_Icc
  have hH : IsClosed H := by
    unfold H F G W σ M
    simp only [Set.ofPred_and]
    apply IsClosed.inter <;> apply IsClosed.inter <;> apply isClosed_le <;>
      fun_prop (disch:=intro;exact exp_ne_zero _)
  have hB : IsCompact B := isCompact_Icc.prod ((hc.prod hc).prod (hc.prod hc))
  have hC := ((hB.inter_right hH).image continuous_fst).isClosed
  have hs : Ioo 0 d ⊆ Prod.fst '' (B ∩ H) := by
    intro c hc'
    obtain ⟨p,q,hp,hq,⟨t,ht,h₁⟩,⟨u,hu,h₂⟩⟩ := ht c hc'
    exact ⟨(c,(p,q),(t,u)),⟨⟨⟨hc'.1.le,hc'.2.le⟩,⟨hp,hq⟩,ht,hu⟩,h₁,h₂⟩,rfl⟩
  have hm := closure_minimal hs hC
  rw [closure_Ioo hd.ne] at hm
  obtain ⟨⟨v,⟨p,q⟩,t,u⟩,⟨⟨_,⟨hp,hq⟩,ht',hu⟩,h₁,h₂⟩,rfl⟩ := hm (right_mem_Icc.mpr hd.le)
  exact ⟨p,q,hp,hq,⟨t,ht',h₁⟩,u,hu,h₂⟩

/-- Order formulation of sup I ≥ d. Any strictly smaller positive target
must be reached by at least one pair of controls. -/
def effective (d a b : ℝ) := ∀ c ∈ Ioo 0 d,
  ∃ p q, ∃ (h : Inputs a b p q) (L : Law a b p q), achieves (h.kernel L) c

theorem attainment (hd : 0 < d) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    effective d a b ↔ ∃ p q, supports (exp d) a b p q := by
  constructor
  · intro hh
    have h' : ∀ c ∈ Ioo 0 d, ∃ p q, OK (exp c) a b p q := by
      intro c hc
      obtain ⟨r,hr,hr'⟩ := exists_between hc.2
      obtain ⟨p,q,h,L,hL⟩ := hh r ⟨hc.1.trans hr,hr'⟩
      exact ⟨p,q,h.pass L hc.1 hL hr⟩
    obtain ⟨p,q,hpq⟩ := attain_target hd h'
    exact ⟨p,q,(supports_iff (one_lt_exp_iff.mpr hd) ha hb).mpr hpq⟩
  rintro ⟨p,q,h,L,hL⟩ c hc
  obtain ⟨r,hr,hr'⟩ := h.joint L hL
  rw [log_exp] at hr
  exact ⟨p,q,h,L,r,hc.2.le.trans hr,hr'⟩

theorem three_arc_max (hd : 0 < d) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    effective d a b ↔ Region (exp d) a b ∨ Region (exp d) b a ∨
      ∃ p ∈ Ioo (0:ℝ) 1, supports (exp d) a b p (1-p) :=
  (attainment hd ha hb).trans (stationary_three_arc (one_lt_exp_iff.mpr hd) ha hb)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
end
