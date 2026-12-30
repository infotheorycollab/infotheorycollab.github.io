module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Double

/-! Collapse of the two-diagonal optimum in the uniform regimes. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
open Finset
open scoped Classical
variable {K N L : ℕ}

theorem off_count (N L : ℕ) (p : Pair L N) (h : p.1 ≠ p.2) :
    share N (ones L) p ≤ ((N-1:ℕ) : ℝ) ∧ share N (ones L) p ≤ L := by
  have hv : p.1.val ≠ p.2.val := fun he => h (Fin.ext he)
  let S := (univ : Finset (Fin L)).filter (fun a => inPair N a p)
  let f := fun a : Fin L => max p.1.val p.2.val - a.val - 1
  have he (a) (ha : a ∈ S) : inPair N a p := (mem_filter.mp ha).2
  have hh : S.card ≤ (range (N-1)).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      have h := he a ha
      unfold inPair Inside at h
      apply mem_range.mpr
      unfold f
      omega
    intro a ha b hb hf
    have h := he a ha
    have h' := he b hb
    unfold inPair Inside at h h'
    unfold f at hf
    exact Fin.ext (by omega)
  rw [card_range] at hh
  have hs : share N (ones L) p = (S.card:ℝ) := by
    simp [share,ones,S]
  have hl : S.card ≤ L := by simpa using card_le_univ S
  rw [hs]
  exact ⟨by exact_mod_cast hh, by exact_mod_cast hl⟩

theorem column_cap (hk : K = 1 ∨ K = 2 ∧ 2*L ≤ N) {v : ZMod N} (hv : v ≠ 0)
    (p : Pair L N) : colNorm K (ones L) v p ≤ (N:ℝ)^2 := by
  unfold colNorm
  split_ifs with h
  · have hh : p.1 ≠ p.2 := fun he => hv (by rw [← h];simp [label,he])
    have hs := off_count N L p hh
    have hn : 0 ≤ (N:ℝ) := by positivity
    rcases hk with rfl|⟨rfl,hL⟩
    · have ht : ((N-1:ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      rw [Nat.cast_one,one_mul,sq]
      exact mul_le_mul_of_nonneg_left (hs.1.trans ht) hn
    have ht : 2*(L:ℝ) ≤ N := by exact_mod_cast hL
    rw [Nat.cast_ofNat,mul_right_comm,sq]
    exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) hn
  exact sq_nonneg _

variable [NeZero K] [NeZero N]

theorem collapse (hk : K = 1 ∨ K = 2 ∧ 2*L ≤ N) {v : ZMod N} (hv : v ≠ 0) :
    optimum K (ones L) v = K * (N:ℝ)^4 * squares (ones L) := by
  let d := colNorm K (ones L) v
  let g := rwNorm (K := K) N (ones L)
  have hw : ∀ i, 0 ≤ ones L i := by simp [ones]
  have hg (i : Bundle K L) : g i = (N:ℝ)^2 := by simp [g,rwNorm,ones]
  have hn : 0 < (N:ℝ)^2 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  have ht : (∑ i,d i) = ∑ i,g i := (prescribed (flat K N) hw v).2.1
  obtain ⟨hd,hg'⟩ := data_nonnegative (K := K) hw v
  rw [← row_square]
  apply phi_collapse hg'
  apply prefix_dom hg'
  intro t h
  apply le_of_mul_le_mul_right _ hn
  change excess d t * (N:ℝ)^2 ≤ excess g t * (N:ℝ)^2
  calc
    _ ≤ (∑ i, d i)*max ((N:ℝ)^2-t) 0 := by
      unfold excess
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [max_mul_of_nonneg _ _ hn.le,zero_mul]
      refine max_le ?_ (mul_nonneg (hd i) (le_max_right _ _))
      have he : d i ≤ (N:ℝ)^2 := column_cap hk hv i
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (hd i))
      change (d i - t)*(N:ℝ)^2 ≤ d i * ((N:ℝ)^2-t)
      nlinarith
    _ = _ := by
      rw [ht,excess,sum_mul,sum_mul]
      exact sum_congr rfl fun i _ => by rw [hg,mul_comm]

theorem uniform_result (hk : K = 1 ∨ K = 2 ∧ 2*L ≤ N) :
    result K N (ones L) = numerator K N (ones L) / denominator K N (ones L) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hK : 0 < (K:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [result,lower]
  rw [sum_congr (s₁ := univ.erase (0 : ZMod N)) rfl
    (fun v hv => collapse hk (mem_erase.mp hv).1), gram_sum,
    add_sub_cancel_left,mul_div_mul_left _ _ (by positivity)]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.DSH
