import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.GammaMeanField

/-! Rational enclosures for the four quoted critical rates. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Balance
open Set

def Bracket (N : ℕ) (r : ℝ) := ∀ x ∈ Ioo (0:ℝ) N, wStarN N x = RN N x →
  x ∈ Ioo (r-1/20000) (r+1/20000)

lemma enclose {N : ℕ} {r : ℝ} (hN : 2 ≤ N)
    (hl : r-1/20000 ∈ Ioo (0:ℝ) N) (hu : r+1/20000 ∈ Ioo (0:ℝ) N)
    (ha : 0 < residual N (r-1/20000)) (hb : residual N (r+1/20000) < 0) :
    Bracket N r := by
  intro x hx he
  have hz : residual N x = 0 := (original hN hx).mpr he
  have ht := (anti hN).antitoneOn
  constructor
  · by_contra! hh
    have hm : residual N _ / s N _ ≤ residual N x / s N x := ht hx hl hh
    rw [hz,zero_div] at hm
    exact (div_pos ha (box hN hl).1).not_ge hm
  by_contra! hh
  have hm : residual N x / s N x ≤ residual N _ / s N _ := ht hu hx hh
  rw [hz,zero_div] at hm
  exact (div_neg_of_neg_of_pos hb (box hN hu).1).not_ge hm

theorem rounded_rates :
    Bracket 2 0.6780 ∧ Bracket 3 0.8147 ∧ Bracket 4 0.9200 ∧ Bracket 5 1.0058 := by
  refine ⟨enclose ?_ ?_ ?_ ?_ ?_, enclose ?_ ?_ ?_ ?_ ?_,
    enclose ?_ ?_ ?_ ?_ ?_, enclose ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [mem_Ioo,residual,s]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Balance
end
