import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Books

/-! # Cover the entire parameter range by concatenating the verified blocks

The two integer cost formulas become additive under two different families of
translations. A step of width one suffices on the first facet. On the second
facet, translates of width three preserve the rounding error. Only the small
widths in the residue classes need exceptional base cases.
-/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open Books

variable {T t : ℕ}

def lowBits (T t : ℕ) := 3*t - 2*T + 2
def highBits (T t : ℕ) := (10*t+6-7*T)/3 - T + 1

theorem low_plan (hT : 0 < T) (hl : T ≤ t) (hu : t < 4*T) :
    Plan T (2*t+1) (lowBits T t) := by
  induction T generalizing t with
  | zero => omega
  | succ T ih =>
    by_cases h : T = 0
    · subst T
      interval_cases t
      · exact base1_1
      · exact base1_2
      · exact base1_3
    have step (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (hl' : T+k ≤ t)
        (hu' : t < 4*T+k) : Plan (T+1) (2*t+1) (lowBits (T+1) t) := by
      have hp : Plan 1 (2*k) (3*k-2) := by
        interval_cases k
        · exact slope1
        · exact slope2
        · exact slope3
        · exact slope4
      have hx := (ih (t := t-k) (by omega) (by omega) (by omega)).add hp
      rw [show 2*(t-k)+1+2*k = 2*t+1 by omega,
        show lowBits T (t-k) + (3*k-2) = lowBits (T+1) t by unfold lowBits; omega] at hx
      exact hx
    by_cases h1 : t < 4*T+1
    · exact step 1 (by decide) (by decide) (by omega) h1
    exact step 4 (by decide) (by decide) (by omega) hu

theorem high_step (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 8) :
    Plan 3 (6*k) (10*k-10) := by
  interval_cases k
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8

theorem high_base (hT : 0 < T) (hs : T ≤ 3) (hl : 4*T ≤ t) (hu : t < 8*T)
    (hx : T ≠ 1 ∨ t ≠ 6) : Plan T (2*t+1) (highBits T t) := by
  interval_cases T
  · interval_cases t
    · exact base1_4
    · exact base1_5
    · omega
    · exact base1_7
  · interval_cases t
    · exact base2_8
    · exact base2_9
    · exact base2_10
    · exact base2_11
    · exact base2_12
    · exact base2_13
    · exact base2_14
    · exact base2_15
  · interval_cases t
    · exact base3_12
    · exact base3_13
    · exact base3_14
    · exact base3_15
    · exact base3_16
    · exact base3_17
    · exact base3_18
    · exact base3_19
    · exact base3_20
    · exact base3_21
    · exact base3_22
    · exact base3_23

theorem high_plan (hT : 0 < T) (hl : 4*T ≤ t) (hu : t < 8*T) (hx : T ≠ 1 ∨ t ≠ 6) :
    Plan T (2*t+1) (highBits T t) := by
  induction T using Nat.strong_induction_on generalizing t with
  | ind T ih =>
    by_cases h : T ≤ 3
    · exact high_base hT h hl hu hx
    by_cases hs : T = 4 ∧ t%3 = 0
    · obtain ⟨rfl,hmod⟩ := hs
      have alt : t = 18 ∨ t = 21 ∨ t = 24 ∨ t = 27 ∨ t = 30 := by omega
      rcases alt with rfl|rfl|rfl|rfl|rfl
      · exact base4_18
      · exact base4_21
      · exact base4_24
      · exact base4_27
      · exact base4_30
    let ok (k : ℕ) : Prop := 4*(T-3) + 3*k ≤ t ∧ t < 8*(T-3)+3*k ∧
      (T-3 ≠ 1 ∨ t-3*k ≠ 6)
    have ho : ok 4 ∨ ok 5 ∨ ok 6 ∨ ok 7 ∨ ok 8 := by unfold ok; omega
    have he : ∃ k, 4 ≤ k ∧ k ≤ 8 ∧ ok k := by
      rcases ho with h4|h5|h6|h7|h8
      · exact ⟨4, by decide, by decide, h4⟩
      · exact ⟨5, by decide, by decide, h5⟩
      · exact ⟨6, by decide, by decide, h6⟩
      · exact ⟨7, by decide, by decide, h7⟩
      · exact ⟨8, by decide, by decide, h8⟩
    obtain ⟨k,hk,hk',hl',hu',hx'⟩ := he
    have hp := (ih (T-3) (by omega) (t := t-3*k) (by omega) (by omega) (by omega) hx').add
      (high_step k hk hk')
    rw [show T-3+3 = T by omega, show 2*(t-3*k)+1+6*k = 2*t+1 by omega,
      show highBits (T-3) (t-3*k) + (10*k-10) = highBits T t by unfold highBits; omega] at hp
    exact hp

def target (T t : ℕ) := if t < 4*T then 3*t-T+1 else (10*t+6-7*T)/3

theorem sep_upper (hT : 0 < T) (hl : T ≤ t) (hu : t < 8*T) (hx : T ≠ 1 ∨ t ≠ 6) :
    sepMin T t ≤ target T t := by
  apply Nat.sInf_le (s := {r | Sep T t r})
  change Sep T t (target T t)
  unfold target
  split
  · rename_i h
    rw [show 3*t-T+1 = T-1+lowBits T t by unfold lowBits; omega]
    exact (low_plan hT hl h).therm hT
  · rw [show (10*t+6-7*T)/3 = T-1+highBits T t by unfold highBits; omega]
    exact (high_plan hT (by omega) hu hx).therm hT

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
