import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Normalized
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real


open Filter Topology Dialogue

def count (r : ℝ) (n : ℕ) := ⌈(2:ℝ) ^ ((n:ℝ) * r)⌉₊

instance count_pos (r : ℝ) (n : ℕ) : NeZero (count r n) :=
  ⟨(Nat.ceil_pos.mpr (by positivity : 0 < (2:ℝ) ^ ((n:ℝ) * r))).ne'⟩

abbrev Mail (r : ℝ) (n : ℕ) := Fin (count r n)

theorem rate_interval (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (hn : 0 < n) :
    rate (Mail r n) n ∈ Set.Icc r (r + 1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := (2:ℝ) ^ ((n:ℝ)*r)
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hl : t ≤ (count r n:ℝ) := Nat.le_ceil _
  have hu : (count r n:ℝ) ≤ 2*t := by
    have h : (count r n:ℝ) < t+1 := Nat.ceil_lt_add_one hp.le
    linarith
  have he : Real.log t = (n:ℝ)*r*Real.log 2 := Real.log_rpow (by norm_num) _
  have hlo := Real.log_le_log hp hl
  have hup := Real.log_le_log (hp.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hp.ne',he] at hup
  rw [he] at hlo
  simp only [rate,Mail,Fintype.card_fin,log2]
  constructor
  · rw [le_div_iff₀ hn',le_div_iff₀ h2]
    nlinarith only [hlo]
  · rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',div_le_iff₀ h2]
    nlinarith only [hup]

theorem rate_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun i : ℕ => rate (Mail r (i+1)) (i+1)) atTop (𝓝 r) := by
  have h (i : ℕ) := rate_interval r hr (i+1) (by omega)
  have hu := (tendsto_const_nhds (x:=r)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => (h i).1) (fun i => by simpa only [Nat.cast_add,Nat.cast_one] using (h i).2)

open Lean in
run_cmd do
  for n in #[``count, ``count_pos, ``rate_interval, ``rate_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
