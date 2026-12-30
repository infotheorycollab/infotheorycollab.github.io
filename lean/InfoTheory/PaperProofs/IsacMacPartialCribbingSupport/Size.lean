import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Book
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Envelope
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Margin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open scoped Classical
namespace Packing
open Dialogue Filter Topology
variable {η d v w δ γ : ℝ} {m c k : ℕ}

def size (m c : ℕ) (v δ : ℝ) :=
  0 ≤ v ∧ (v = 0 → c = 1) ∧ (c:ℝ) ≤ 2^((m:ℝ)*(v+δ))

theorem size.prod (h : size m c v δ) (g : size m k w γ) :
    size m (c*k) (v+w) (δ+γ) := by
  refine ⟨add_nonneg h.1 g.1,fun he => ?_,?_⟩
  · rw [h.2.1 (by linarith [h.1,g.1]),g.2.1 (by linarith [h.1,g.1]),one_mul]
  rw [Nat.cast_mul, show (m:ℝ)*(v+w+(δ+γ)) = m*(v+δ)+m*(w+γ) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul h.2.2 g.2.2 (by positivity) (by positivity)

theorem of_rate (M : Type) [Fintype M] [Nonempty M] (hm : 0 < m)
    (hv : 0 ≤ v) (hz : v = 0 → Fintype.card M = 1) (hr : rate M m ≤ v + η) :
    size m (Fintype.card M) v η := by
  refine ⟨hv,hz,?_⟩
  have hp : 0 < (Fintype.card M:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold rate log2 at hr
  rw [div_le_iff₀ (by positivity : (0:ℝ)<m),div_le_iff₀ (Real.log_pos (by norm_num))] at hr
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rwa [Real.log_rpow (by norm_num),mul_comm (m:ℝ)]

theorem mail_size (hm : 0 < m) (hv : 0 ≤ v) (he : 1/(m:ℝ) ≤ η) :
    size m (Fintype.card (Mail v m)) v η :=
  of_rate _ hm hv (by intro h; simp [Mail,count,h])
    ((rate_interval v hv m hm).2.trans (add_le_add le_rfl he))

def room (v d η : ℝ) := v = 0 ∨ v + 5*η ≤ d

theorem size.fits_of (h : size m c v δ) (hr : room v d η) (he : δ ≤ 4*η) :
    fits η d m c := by
  rcases hr with hz|hz
  · exact Or.inl (h.2.1 hz).le
  exact Or.inr (h.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))

theorem threshold (h : Channel.inside v w) :
    ∃ d < w, ∀ᶠ η : ℝ in 𝓝 0, room v d η := by
  rcases h with h|h
  · exact ⟨w-1,by linarith,Eventually.of_forall fun _ => Or.inl h⟩
  obtain ⟨d,hl,hu⟩ := exists_between h
  refine ⟨d,hu,?_⟩
  filter_upwards [gt_mem_nhds (show (0:ℝ) < (d-v)/5 by linarith)] with η he
  exact Or.inr (by linarith)
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.size, ``Packing.size.prod, ``Packing.of_rate, ``Packing.mail_size, ``Packing.room, ``Packing.size.fits_of, ``Packing.threshold] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
