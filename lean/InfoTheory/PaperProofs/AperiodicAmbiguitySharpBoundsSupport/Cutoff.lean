module
public import Mathlib.Tactic.IntervalCases
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Pell

/-! Rational comparisons at cutoff five. The trivial square-root estimate
suffices for all five initial values if enough Pell terms are retained. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real

theorem toll_bound {n : ℕ} {r : ℝ} (hn : 0 < (n : ℝ)) (hr : 0 < r)
    (h : 1 ≤ n * r^2) : toll n ≤ r := by
  rw [toll,div_le_iff₀ (sqrt_pos.mpr hn)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hn.le,one_pow,mul_comm]
  exact h

theorem hand_1 :
    √(1 : ℝ) + toll 1 + tailP 6 1 ≤ 3.529 := by
  have hs : √(1 : ℝ) ≤ 100000/100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [tail_recur (by decide : 1 ≤ 6),show 2*6+1 = 13 by decide]
  rw [tail_recur (by decide : 1 ≤ 13),show 2*13+6 = 32 by decide]
  rw [tail_recur (by decide : 1 ≤ 32),show 2*32+13 = 77 by decide]
  rw [tail_recur (by decide : 1 ≤ 77),show 2*77+32 = 186 by decide]
  have h0 : toll 1 ≤ 100000/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h1 : toll 6 ≤ 40825/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h2 : toll 13 ≤ 27736/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h3 : toll 32 ≤ 17678/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h4 : toll 77 ≤ 11397/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h5 : toll 186 ≤ 7333/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  linarith [geometric_tail (by decide : 1 ≤ 186) 77]

theorem hand_2 :
    √(2 : ℝ) + toll 2 + tailP 6 2 ≤ 3.529 := by
  have hs : √(2 : ℝ) ≤ 141422/100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [tail_recur (by decide : 1 ≤ 6),show 2*6+2 = 14 by decide]
  rw [tail_recur (by decide : 1 ≤ 14),show 2*14+6 = 34 by decide]
  rw [tail_recur (by decide : 1 ≤ 34),show 2*34+14 = 82 by decide]
  rw [tail_recur (by decide : 1 ≤ 82),show 2*82+34 = 198 by decide]
  have h0 : toll 2 ≤ 70711/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h1 : toll 6 ≤ 40825/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h2 : toll 14 ≤ 26727/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h3 : toll 34 ≤ 17150/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h4 : toll 82 ≤ 11044/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h5 : toll 198 ≤ 7107/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  linarith [geometric_tail (by decide : 1 ≤ 198) 82]

theorem hand_3 :
    √(3 : ℝ) + toll 3 + tailP 7 3 ≤ 3.529 := by
  have hs : √(3 : ℝ) ≤ 173206/100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [tail_recur (by decide : 1 ≤ 7),show 2*7+3 = 17 by decide]
  rw [tail_recur (by decide : 1 ≤ 17),show 2*17+7 = 41 by decide]
  rw [tail_recur (by decide : 1 ≤ 41),show 2*41+17 = 99 by decide]
  rw [tail_recur (by decide : 1 ≤ 99),show 2*99+41 = 239 by decide]
  have h0 : toll 3 ≤ 57736/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h1 : toll 7 ≤ 37797/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h2 : toll 17 ≤ 24254/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h3 : toll 41 ≤ 15618/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h4 : toll 99 ≤ 10051/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h5 : toll 239 ≤ 6469/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  linarith [geometric_tail (by decide : 1 ≤ 239) 99]

theorem hand_4 :
    √(4 : ℝ) + toll 4 + tailP 9 4 ≤ 3.529 := by
  have hs : √(4 : ℝ) ≤ 200000/100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [tail_recur (by decide : 1 ≤ 9),show 2*9+4 = 22 by decide]
  rw [tail_recur (by decide : 1 ≤ 22),show 2*22+9 = 53 by decide]
  rw [tail_recur (by decide : 1 ≤ 53),show 2*53+22 = 128 by decide]
  rw [tail_recur (by decide : 1 ≤ 128),show 2*128+53 = 309 by decide]
  have h0 : toll 4 ≤ 50000/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h1 : toll 9 ≤ 33334/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h2 : toll 22 ≤ 21321/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h3 : toll 53 ≤ 13737/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h4 : toll 128 ≤ 8839/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h5 : toll 309 ≤ 5689/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  linarith [geometric_tail (by decide : 1 ≤ 309) 128]

theorem hand_5 :
    √(5 : ℝ) + toll 5 + tailP 11 5 ≤ 3.529 := by
  have hs : √(5 : ℝ) ≤ 223607/100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [tail_recur (by decide : 1 ≤ 11),show 2*11+5 = 27 by decide]
  rw [tail_recur (by decide : 1 ≤ 27),show 2*27+11 = 65 by decide]
  rw [tail_recur (by decide : 1 ≤ 65),show 2*65+27 = 157 by decide]
  rw [tail_recur (by decide : 1 ≤ 157),show 2*157+65 = 379 by decide]
  rw [tail_recur (by decide : 1 ≤ 379),show 2*379+157 = 915 by decide]
  rw [tail_recur (by decide : 1 ≤ 915),show 2*915+379 = 2209 by decide]
  rw [tail_recur (by decide : 1 ≤ 2209),show 2*2209+915 = 5333 by decide]
  rw [tail_recur (by decide : 1 ≤ 5333),show 2*5333+2209 = 12875 by decide]
  rw [tail_recur (by decide : 1 ≤ 12875),show 2*12875+5333 = 31083 by decide]
  rw [tail_recur (by decide : 1 ≤ 31083),show 2*31083+12875 = 75041 by decide]
  have h0 : toll 5 ≤ 44722/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h1 : toll 11 ≤ 30152/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h2 : toll 27 ≤ 19246/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h3 : toll 65 ≤ 12404/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h4 : toll 157 ≤ 7981/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h5 : toll 379 ≤ 5137/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h6 : toll 915 ≤ 3306/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h7 : toll 2209 ≤ 2128/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h8 : toll 5333 ≤ 1370/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h9 : toll 12875 ≤ 882/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h10 : toll 31083 ≤ 568/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  have h11 : toll 75041 ≤ 366/100000 :=
    toll_bound (by norm_num) (by norm_num) (by norm_num)
  linarith [geometric_tail (by decide : 1 ≤ 75041) 31083]

theorem analytic_cutoff {F : ℕ → ℕ → ℝ} (hr : Recurs F)
    (hf : ∀ n a, valid n a → F n a ≤ √n)
    {q a : ℕ} (hv : valid q a) : F q a ≤ 3.529 := by
  apply cutoff_bound hr (by decide : 2 ≤ 5) _ hv
  intro n b h hb
  apply le_trans (add_le_add (add_le_add (hf n b h) le_rfl) le_rfl)
  have hn : 1 ≤ n := by unfold valid at h;omega
  interval_cases n
  · rw [Nat.cast_one]; exact hand_1
  · exact hand_2
  · exact hand_3
  · exact hand_4
  · exact hand_5

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
