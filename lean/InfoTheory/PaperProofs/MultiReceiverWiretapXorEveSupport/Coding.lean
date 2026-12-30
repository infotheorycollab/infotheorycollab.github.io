import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.UniformCode

/-! Single-user coding input and the all-receiver conclusions. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
open Finset InfoTheory.Bridge Continuity Filter

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {K : ℕ} [NeZero K] {D : Fin K → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]

/-- Single-receiver strong secrecy with a uniform message of k bits.
This is the reliability (via Fano) and leakage consequence of the cited
single-user theorem with the maximum-error and uniform-output estimates. -/
def SmallLoss (W : DMC X Y) (E : DMC X Z) (c : ℝ) :=
  ∀ r : ℝ, 0 < r → r < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, (k : ℝ) ≤ n*r → ∃ enc : DMC (Bits k) (Fin n → X),
      (k : ℝ) - ε*n ≤ mutualInfo ((cascade enc (W.power n)).joint (message k)) ∧
      mutualInfo ((cascade enc (E.power n)).joint (message k)) ≤ ε*n

theorem uniform_small_loss (W : DMC X Y) (E : DMC X Z) {c : ℝ} (h : UniformCode W E c) :
    SmallLoss W E c := by
  intro r hr hrc ε he
  let δ := min 1 (ε/(4*r))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hd₂ : δ*(4*r) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*r)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (8/ε)
  filter_upwards [eventually_ge_atTop N,h r hr hrc δ hd] with n hn hcode
  intro k hk
  obtain ⟨enc,d,Q,hy,hz⟩ := hcode k hk
  have hn' : 8 < (n:ℝ)*ε := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hδ : 4*δ*k ≤ ε*n := by
    nlinarith [mul_le_mul_of_nonneg_left hk hd.le,mul_le_mul_of_nonneg_right hd₂
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact ⟨enc, (show (k:ℝ)-ε*n ≤ k-(1+δ*k) by linarith).trans (decode_info _ d hy),
    (uniform_leak _ Q hd₁ hz).trans (by linarith)⟩

theorem inverse_rate (W : DMC X Y) (E : DMC X Z) {c : ℝ} (h : SmallLoss W E c) :
    SingleCoding W E c := by
  intro r hr hrc ε he
  obtain ⟨s,hrs,hsc⟩ := exists_between hrc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h s (hr.trans hrs) hsc ε he)
  obtain ⟨K,hK⟩ := exists_nat_gt (max (((N:ℝ)+1)*r) (s*r/(s-r)))
  filter_upwards [eventually_ge_atTop K] with k hk
  have hk' := hK.trans_le (Nat.cast_le.mpr hk)
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk'
  let n := ⌊(k:ℝ) / r⌋₊
  have h₁ : ((N:ℝ)+1) < (k:ℝ) / r := (lt_div_iff₀ hr).mpr hk₁
  have h₂ : (k:ℝ) < ((n:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hn : N + 1 ≤ n := Nat.le_floor (by push_cast; exact h₁.le)
  have hp : 0 < n := by omega
  have hns : (k:ℝ) ≤ n*s := by
    have hg := (div_lt_iff₀ (sub_pos.mpr hrs)).mp hk₂
    apply le_of_mul_le_mul_right _ hr
    nlinarith [mul_lt_mul_of_pos_right h₂ (hr.trans hrs)]
  obtain ⟨enc,hy,hz⟩ := hN n (by omega) k hns
  exact ⟨n,enc,hp,(le_div_iff₀ hr).mp (Nat.floor_le (by positivity)),hy,
    hz⟩

variable (W : ∀ j, DMC X (D j)) (E : DMC X Z)

theorem sandwich [Nonempty X] (code : ∀ j, UniformCode (W j) E (single (W j) E))
    (hp : ∀ j, 0 < single (W j) E) :
    floorRate (fun j => single (W j) E) ≤ capacity W E ∧
      capacity W E ≤ univ.inf' univ_nonempty (fun j => single (W j) E) :=
  ⟨common_floor W E _ hp (fun j => inverse_rate _ _ (uniform_small_loss _ _ (code j))),by apply le_inf'; exact fun i _ => upper W E i⟩

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Segments
