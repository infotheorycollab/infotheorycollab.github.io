import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomSlopes

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

/-- Logarithmic bounds on close pairs, the suffix, the rival mistake,
and the upper tail, respectively. K and N are logarithms. -/
def pairBudget (K N m l R B s d lo hi A : ℝ) :=
  K-m*(R+s*lo) ≤ -log 8 ∧
  K+N-m*(R+B*d-(B-s)*lo)-l*B ≤ -log 8 ∧
  K+N-m*(R+B*d-(B-s)*lo)+(K-m*A)/2 ≤ -log 8 ∧
  K+N-m*(R+B*d+(B-s)*hi) ≤ -log 8

theorem budget_at_weight {K N m l R B s d lo hi A w : ℝ} (hs : 0 < s) (hb : s < B)
    (h : pairBudget K N m l R B s d lo hi A) :
    let U := -m*R+(w-m*d)*s
    (w < m*(d-lo) → K+U ≤ -log 8) ∧
    (m*(d-lo) ≤ w → K+U+N-w*B-l*B ≤ -log 8 ∧ K+U+N-w*B+(K-m*A)/2 ≤ -log 8) ∧
    (m*(d+hi) < w → K+U+N-w*B ≤ -log 8) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  dsimp only
  refine ⟨fun hw => ?_,fun hw => ?_,fun hw => ?_⟩
  · linarith only [h₁,mul_le_mul_of_nonneg_right hw.le hs.le]
  · have ht := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hb.le)
    constructor <;> linarith only [h₂,h₃,ht]
  · linarith only [h₄,mul_le_mul_of_nonneg_right hw.le (sub_nonneg.mpr hb.le)]

theorem exponential_eighth {z : ℝ} (h : z ≤ -log 8) : exp z ≤ 1/8 := by
  refine (exp_le_exp.mpr h).trans_eq ?_
  rw [exp_neg,exp_log (by norm_num),one_div]

theorem close_budget {K U : ℝ} (h : K+U ≤ -log 8) :
    K.exp * (2 * U.exp) ≤ 1/2 := by
  have he := exponential_eighth h
  rw [exp_add] at he
  linarith

theorem far_budget {K U N W S T : ℝ}
    (h : K+U+N-W-S ≤ -log 8) (h' : K+U+N-W+T ≤ -log 8) :
    exp K * (2 * (exp U * (exp N * exp (-W) * (exp (-S) + exp T)))) ≤ 1/2 := by
  have he := exponential_eighth h
  have he' := exponential_eighth h'
  simp only [sub_eq_add_neg,exp_add] at he he'
  linarith only [he,he']

end
open Lean Elab Command in
run_cmd do
  for result in #[``budget_at_weight,``close_budget,``far_budget,``exponential_eighth] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter
noncomputable section

def expurgationSlopes (E R B s d lo hi α A : ℝ) :=
  R < (1-α)*(R+s*lo) ∧
  R+E < (1-α)*(R+B*d-(B-s)*lo)+α*B ∧
  R+E+R/2 < (1-α)*(R+B*d-(B-s)*lo)+(1-α)*A/2 ∧
  R+E < (1-α)*(R+B*d+(B-s)*hi)

theorem eventually_budget {E R B s d lo hi α A : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hα : 0 < α ∧ α < 1)
    (hc : 0 < R+s*lo) (hu : 0 < R+B*d-(B-s)*lo) (ht : 0 < R+B*d+(B-s)*hi)
    (h : expurgationSlopes E R B s d lo hi α A) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, K ≤ log 4+n*R →
      ∃ m l : ℕ, m+l=n ∧ pairBudget K (n*E) m l R B s d lo hi A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have he {x y : ℝ} (hxy : x < y) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ n*(y-x) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hxy)).eventually
      (eventually_ge_atTop c)
  filter_upwards [he h₁ (log 4+log 8),he h₂ (log 4+log 8+B),
    he h₃ (log 4+log 8+log 4/2),he h₄ (log 4+log 8)] with n e₁ e₂ e₃ e₄
  intro K hK
  obtain ⟨m,l,hml,hm,hl⟩ := integer_split hα n
  have hw := mul_le_mul_of_nonneg_right hm hu.le
  refine ⟨m,l,hml,?_,?_,?_,?_⟩
  · linarith only [e₁,hK,mul_le_mul_of_nonneg_right hm hc.le]
  · linarith only [e₂,hK,hw,mul_le_mul_of_nonneg_right hl hB.le]
  · linarith only [e₃,hK,hw,mul_le_mul_of_nonneg_right hm hA.le]
  · linarith only [e₄,hK,mul_le_mul_of_nonneg_right hm ht.le]

/-- Use a fixed GV center and put the lower cutoff at d minus α(1/2-d). -/
theorem expurgation_slopes {R B s d hi α A : ℝ}
    (hd : 0 < d ∧ d < 1/2) (hs : 0 < s) (hb : s < B)
    (hα : 0 < α ∧ α < 1/2)
    (hc : R < (1-α)*s*(1/2-d))
    (hI : 4*α*B < (1-α)*(A-R))
    (ht : 2*α*B < (1-α)*(B-s)*hi) :
    expurgationSlopes (B*d+α*B/4) R B s d (α*(1/2-d)) hi α A := by
  have h₀ := mul_pos hα.1 (hs.trans hb)
  have h₁ : R < s*(1/2-d) := by
    linarith only [hc,mul_pos hα.1 (mul_pos hs (sub_pos.mpr hd.2))]
  have h₂ : R+B*d+(B-s)*(1/2-d) < B/2 := by linarith only [h₁]
  have h₃ : R+B*d < B/2 := by linarith only [h₂,mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd.2)]
  have h₄ : R+B*d-(1-α)*(R+B*d-(B-s)*(α*(1/2-d))) < α*B/2 := by
    linarith only [mul_lt_mul_of_pos_left h₂ hα.1,
      mul_pos (sq_pos_of_pos hα.1) (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hd.2))]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hc hα.1]
  · linarith only [h₄,h₀]
  · have hR' : R < B/2 := by linarith only [h₃,mul_pos (hs.trans hb) hd.1]
    linarith only [h₄,hI,mul_lt_mul_of_pos_left hR' hα.1,h₀]
  · linarith only [ht,mul_lt_mul_of_pos_left h₃ hα.1,h₀]

end
open Lean Elab Command in
run_cmd do
  for result in #[``eventually_budget,``expurgation_slopes] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem choose_scales {R B s d g : ℝ} (hd : 0 < d ∧ d < 1/2)
    (hs : 0 < s) (hb : s < B) (hg : 0 < g) (hR : R < s*(1/2-d)) :
    ∃ C D : ℝ, 0 < C ∧ C < D ∧ D < d ∧ D*(s+log 2) < g/2 ∧
      R < (1-C)*s*(1/2-d) ∧ 4*C*B < g/4 ∧ 2*C*B < (B-s)*D/2 := by
  have hB := hs.trans hb
  have ht := mul_pos hs (sub_pos.mpr hd.2)
  have h₂ := add_pos hs (log_pos (show (1:ℝ)<2 by norm_num))
  obtain ⟨D,hD,hD'⟩ := exists_between (lt_min hd.1 (div_pos (half_pos hg) h₂))
  obtain ⟨hd',he⟩ := lt_min_iff.mp hD'
  obtain ⟨C,hC,hC'⟩ := exists_between (lt_min hD (lt_min (div_pos (sub_pos.mpr hR) ht)
    (lt_min (div_pos (show 0 < g/4 by positivity) (show 0 < 4*B by positivity))
      (div_pos (half_pos (mul_pos (sub_pos.mpr hb) hD)) (show 0 < 2*B by positivity)))))
  simp only [lt_min_iff] at hC'
  obtain ⟨hc,h₁,h₃,h₄⟩ := hC'
  refine ⟨C,D,hC,hc,hd',(lt_div_iff₀ h₂).mp he,?_,?_,?_⟩
  · linarith only [(lt_div_iff₀ ht).mp h₁]
  · linarith only [(lt_div_iff₀ (show 0 < 4*B by positivity)).mp h₃]
  · linarith only [(lt_div_iff₀ (show 0 < 2*B by positivity)).mp h₄]

theorem scale_slopes {R B s d g C D u A : ℝ} (hd : 0 < d ∧ d < 1/2)
    (hs : 0 < s) (hb : s < B) (hg : 0 < g)
    (hC : 0 < C) (hCD : C < D) (hD : D < d)
    (hc : R < (1-C)*s*(1/2-d)) (hI : 4*C*B < g/4) (ht : 2*C*B < (B-s)*D/2)
    (hu : 0 < u ∧ u ≤ 1) (hA : g*u/2 ≤ A-R) :
    let α := C*u
    let lo := α*(1/2-d)
    let hi := D*u
    0 < α ∧ α < 1/2 ∧ 0 < lo ∧ lo < d ∧ lo ≤ hi ∧
      expurgationSlopes (B*d+α*B/4) R B s d lo hi α A := by
  intro α lo hi
  have hα : 0 < α := mul_pos hC hu.1
  have hα' : α ≤ C := mul_le_of_le_one_right hC.le hu.2
  have hαd : α < d := hα'.trans_lt (hCD.trans hD)
  have ha := hαd.trans hd.2
  have hlo : 0 < lo := mul_pos hα (sub_pos.mpr hd.2)
  have hlt : lo < α := mul_lt_of_lt_one_right hα (by linarith [hd.1])
  have hhi : α < hi := mul_lt_mul_of_pos_right hCD hu.1
  refine ⟨hα,ha,hlo,hlt.trans hαd,(hlt.trans hhi).le,expurgation_slopes hd hs hb ⟨hα,ha⟩ ?_ ?_ ?_⟩
  · linarith only [hc,mul_le_mul_of_nonneg_right hα' (mul_pos hs (sub_pos.mpr hd.2)).le]
  · have hp : 0 < A-R := lt_of_lt_of_le (by have := hu.1; positivity) hA
    have h := mul_lt_mul_of_pos_right (show 1/2 < 1-α by linarith) hp
    unfold α at *
    linarith only [h,hA,mul_lt_mul_of_pos_right hI hu.1]
  · have h := mul_lt_mul_of_pos_right (show 1/2 < 1-α by linarith)
      (mul_pos (sub_pos.mpr hb) (hα.trans hhi))
    unfold α hi at *
    linarith only [h,mul_lt_mul_of_pos_right ht hu.1]

end
open Lean Elab Command in
run_cmd do
  for result in #[``choose_scales,``scale_slopes] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
