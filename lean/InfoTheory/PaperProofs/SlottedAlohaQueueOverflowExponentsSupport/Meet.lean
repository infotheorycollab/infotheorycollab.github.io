import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Coupling
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Bump

/-! Matching a coalition upper bound with the stationary Foster witnesses.
The bounds hold for any coordinatewise intermediate queue statistic. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
open Set Real Filter Topology Finset
variable {S R Ω : Type*} [Fintype R] {x y : ℝ}
variable {P : Stationary S Ω} {J : Jumps R Ω} {Q : S → ℕ} {X : S → R → ℕ}

theorem tail_pos (h : Coupled P J Q X) (Z : S → ℕ) (hz : ∀ s, Q s ≤ Z s) (n : ℕ) :
    0 < P.tail Z n := by
  obtain ⟨a,ha,hup⟩ := h.up
  obtain ⟨s,hs,hq⟩ := P.high Q (fun t => ⟨a,by rw [h.common];exact ha,(hup t).1⟩) n
  have he := P.tail_sum n Z
  have hu := he.summable.le_tsum s (fun i _ => by split;exact P.nonneg i;exact le_rfl)
  rw [ite_eq_left (hq.trans (hz s)),he.tsum_eq] at hu
  exact hs.trans_le hu

theorem upper (h : Coupled P J Q X) (hx : 1 ≤ x) (hm : x ∈ upperBounds J.domain)
    (Z : S → ℕ) (hz : ∀ s, Q s ≤ Z s) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, -((n:ℝ)⁻¹ * log (P.tail Z n)) ≤ log x + ε := by
  intro ε hε
  have hp := zero_lt_one.trans_le hx
  let z := x*exp (ε/2)
  have hz' : x < z := lt_mul_of_one_lt_right hp (one_lt_exp_iff.mpr (by linarith))
  have hu := P.upper_rate (hx.trans_lt hz')
    (outside P J Q X h (hx.trans_lt hz') (fun hg => hz'.not_ge (hm hg)) Z hz)
    (ε/2) (by linarith)
  rw [show log z + ε/2 = log x + ε by
    unfold z;rw [log_mul hp.ne' (exp_pos _).ne',log_exp];ring] at hu
  exact hu

variable {N : ℕ} {L : Stationary (State N) Ω} {i : Fin N} {Y : State N → R → ℕ}

theorem meet (h : Coupled L J (fun q => q i) Y) (hx : 1 ≤ x) (hm : x ∈ upperBounds J.domain)
    (Z : State N → ℕ) (hz : ∀ q, q i ≤ Z q) (hl : Lower L Z x) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (L.tail Z n))) atTop (𝓝 (log x)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · exact (hl ((log x-b)/2) (by linarith)).mono fun _ hn =>
      lt_of_lt_of_le (by linarith) hn
  exact (upper h hx hm Z hz ((b-log x)/2) (by linarith)).mono fun _ hn =>
    lt_of_le_of_lt hn (by linarith)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
end
