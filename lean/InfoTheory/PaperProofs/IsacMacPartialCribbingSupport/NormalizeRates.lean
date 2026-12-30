import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Pentagon
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Converse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Known.Operational
open scoped Classical
namespace Strategy
variable {M N K L Y : Type} [Fintype M] [Nonempty M] [Fintype N] [Nonempty N]
  [Fintype K] [Fintype L] [Fintype Y] [Nonempty Y]
  (p : ProbDist M) (q : ProbDist N) (u : M → K) (v : N → L)
  (W : K × L → ProbDist Y) (d : Y → M × N)

open Channel
theorem normalized {r s : ℝ} {n : ℕ} [NeZero n] (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : Mail r n → K) (v : Mail s n → L) (d : Y → Mail r n × Mail s n)
    {e : ℝ} (he : 0 ≤ e) (he' : mistake ProbDist.uniform ProbDist.uniform u v W d = e) :
    let η := fanoSlack n r s e
    pentagon (ProbDist.uniform.map u) (ProbDist.uniform.map v) W
      (n * max 0 (actualRate r n-η)) (n * max 0 (actualRate s n-η)) 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw (t : ℝ) : 0 < (Fintype.card (Mail t n) : ℝ) := by positivity
  have h := rates ProbDist.uniform ProbDist.uniform u v W d
  unfold pentagon at h
  simp only [Known.shannonEntropy_uniform,slack,he',Fintype.card_prod,Nat.cast_mul,
    Bridge.log2_mul_pos (hw r) (hw s)] at h
  have hr' : 0 ≤ actualRate r n := hr.trans (rate_interval r hr n (NeZero.pos n)).1
  have hs' : 0 ≤ actualRate s n := hs.trans (rate_interval s hs n (NeZero.pos n)).1
  let η := fanoSlack n r s e
  have hp : 0 ≤ η := by unfold η fanoSlack; positivity
  have cut (a b : ℝ) (hb : 0 ≤ b)
      (h : a ≤ b + (1+e*(log2 (Fintype.card (Mail r n))+log2 (Fintype.card (Mail s n))))) :
      a / n ≤ b / n + η := by
    have hd := div_le_div_of_nonneg_right h hn.le
    rw [add_div,add_div,mul_div_assoc,add_div (log2 _)] at hd
    exact hd
  obtain ⟨hx,hy,hz⟩ := h
  have f := cut _ _ (gain_nonneg _ _ _) hx
  have g := cut _ _ (gain_nonneg _ _ _) hy
  have j := cut _ _ (gain_nonneg _ _ _) hz
  rw [add_div] at j
  dsimp only [pentagon]
  simp only [add_zero,← add_mul,mul_comm (n:ℝ),← le_div_iff₀ hn]
  exact ⟨max_le (div_nonneg (gain_nonneg _ _ _) hn.le) (sub_le_iff_le_add.mpr f),
    max_le (div_nonneg (gain_nonneg _ _ _) hn.le) (sub_le_iff_le_add.mpr g),
    trim_sum hr' hs' (div_nonneg (gain_nonneg _ _ _) hn.le) hp j⟩
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.normalized] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
