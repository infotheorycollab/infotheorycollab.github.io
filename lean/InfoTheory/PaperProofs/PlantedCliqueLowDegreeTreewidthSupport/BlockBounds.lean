import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Laws

/-! Lemma (block chi-square mass): the two-sided bounds
`(1 - v(v-1)/k) B (k²/n)^v / v! ≤ B C(k,v)²/C(n,v) ≤ B (k²/n)^v / v!`, where `k²/n = e^{-a}`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

private theorem descFactorial_sq_mul_le (k n : ℕ) (hk : k ≤ n) :
    ∀ v, v ≤ n → ((k.descFactorial v : ℝ))^2 * (n:ℝ)^v ≤ (k:ℝ)^(2*v) * n.descFactorial v := by
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hv
    have ih := ih (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hterm : ((k - v : ℕ) : ℝ)^2 * n ≤ (k:ℝ)^2 * ((n - v : ℕ) : ℝ) := by
      rcases le_or_gt k v with hkv | hkv
      · rw [Nat.sub_eq_zero_of_le hkv]; simp; positivity
      · rw [Nat.cast_sub hkv.le, Nat.cast_sub (by omega)]
        have h1 : (v:ℝ) ≤ k := by exact_mod_cast hkv.le
        have h2 : (k:ℝ) ≤ n := by exact_mod_cast hk
        have h0 : (0:ℝ) ≤ v := v.cast_nonneg
        nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ n by linarith),
          mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ k by linarith), mul_nonneg h0 h0]
    push_cast
    have hA : 0 ≤ ((k.descFactorial v : ℝ))^2 * (n:ℝ)^v := by positivity
    calc ((((k - v : ℕ) : ℝ) * k.descFactorial v))^2 * (n:ℝ)^(v+1)
        = (((k - v : ℕ) : ℝ)^2 * n) * (((k.descFactorial v : ℝ))^2 * (n:ℝ)^v) := by ring
      _ ≤ ((k:ℝ)^2 * ((n - v : ℕ) : ℝ)) * ((k:ℝ)^(2*v) * n.descFactorial v) :=
          mul_le_mul hterm ih hA (by positivity)
      _ = (k:ℝ)^(2*(v+1)) * (((n - v : ℕ) : ℝ) * n.descFactorial v) := by ring

theorem choose_eq_desc (m v : ℕ) : (m.choose v : ℝ) = m.descFactorial v / v.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
  field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero v)]

/-- Upper bound `C(k,v)²/C(n,v) ≤ (k²/n)^v / v!` for all `v` (both sides vanish-safe). -/
theorem choose_sq_div_le {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) (v : ℕ) :
    (k.choose v : ℝ)^2 / n.choose v ≤ ((k:ℝ)^2 / n)^v / v.factorial := by
  rcases le_or_gt v n with hv | hv
  · have hpos : (0:ℝ) < n.descFactorial v := by exact_mod_cast Nat.descFactorial_pos.2 hv
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hf : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
    rw [choose_eq_desc, choose_eq_desc, div_pow, div_pow]
    have key := descFactorial_sq_mul_le k n hk v hv
    rw [div_le_div_iff₀ (by positivity) hf]
    field_simp
    rw [← pow_mul]
    exact key
  · rw [Nat.choose_eq_zero_of_lt hv]; simp; positivity

private theorem descFactorial_ge (k : ℕ) (hk : 0 < k) :
    ∀ v, v ≤ k → (k:ℝ)^v * (1 - (v:ℝ)*(v-1)/(2*k)) ≤ k.descFactorial v := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hv
    have ih := ih (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    have hkv : (v:ℝ) + 1 ≤ k := by exact_mod_cast hv
    have hs : 0 ≤ (v:ℝ)*(v-1)/(2*k) := by
      rcases Nat.eq_zero_or_pos v with rfl | h
      · simp
      · have : (1:ℝ) ≤ v := by exact_mod_cast h
        positivity
    have hge : (k:ℝ)^(v+1) * (1 - ((v+1:ℕ):ℝ)*(((v+1:ℕ):ℝ)-1)/(2*k))
        ≤ ((k:ℝ) - v) * ((k:ℝ)^v * (1 - (v:ℝ)*(v-1)/(2*k))) := by
      push_cast
      have e : (k:ℝ)^(v+1) * (1 - ((v:ℝ)+1)*((v:ℝ)+1-1)/(2*k))
          = (k:ℝ)^v * (k - (v:ℝ)*(v-1)/2 - v) := by
        field_simp; try ring
      have e2 : ((k:ℝ) - v) * ((k:ℝ)^v * (1 - (v:ℝ)*(v-1)/(2*k)))
          = (k:ℝ)^v * (k - (v:ℝ)*(v-1)/2 - v + v * ((v:ℝ)*(v-1)/(2*k))) := by
        field_simp; try ring
      rw [e, e2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (v.cast_nonneg : (0:ℝ) ≤ v) hs]
    exact hge.trans (mul_le_mul_of_nonneg_left ih (by linarith))

/-- Lower bound `(1 - v(v-1)/k)(k²/n)^v / v! ≤ C(k,v)²/C(n,v)` whenever `v(v-1) ≤ 2k`. -/
theorem choose_sq_div_ge {k n v : ℕ} (hk : k ≤ n) (hk0 : 0 < k) (hvk : v * (v - 1) ≤ 2 * k) :
    (1 - (v:ℝ)*(v-1)/k) * (((k:ℝ)^2 / n)^v / v.factorial) ≤ (k.choose v : ℝ)^2 / n.choose v := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hn' : (0:ℝ) < n := by exact_mod_cast hk0.trans_le hk
  have hf : (0:ℝ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  have hs : (v:ℝ)*(v-1)/(2*k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rcases Nat.eq_zero_or_pos v with rfl | h
    · simp
    · have : ((v * (v-1) : ℕ) : ℝ) ≤ ((2*k : ℕ) : ℝ) := by exact_mod_cast hvk
      push_cast [Nat.cast_sub (show 1 ≤ v by omega)] at this
      linarith
  rcases le_or_gt v k with hv | hv
  · have hd := descFactorial_ge k hk0 v hv
    have hvn : v ≤ n := hv.trans hk
    have hpos : (0:ℝ) < n.descFactorial v := by exact_mod_cast Nat.descFactorial_pos.2 hvn
    have hdn : (n.descFactorial v : ℝ) ≤ (n:ℝ)^v := by exact_mod_cast Nat.descFactorial_le_pow n v
    have hsq : (k:ℝ)^(2*v) * (1 - (v:ℝ)*(v-1)/k) ≤ (k.descFactorial v : ℝ)^2 := by
      have h0 : 0 ≤ (k:ℝ)^v * (1 - (v:ℝ)*(v-1)/(2*k)) := mul_nonneg (by positivity) (by linarith)
      have := pow_le_pow_left₀ h0 hd 2
      calc (k:ℝ)^(2*v) * (1 - (v:ℝ)*(v-1)/k)
          ≤ (k:ℝ)^(2*v) * (1 - (v:ℝ)*(v-1)/(2*k))^2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (v:ℝ)*(v-1)/k = 2 * ((v:ℝ)*(v-1)/(2*k)) := by field_simp
            rw [this]; nlinarith [sq_nonneg ((v:ℝ)*(v-1)/(2*k))]
        _ = ((k:ℝ)^v * (1 - (v:ℝ)*(v-1)/(2*k)))^2 := by rw [mul_pow, ← pow_mul, mul_comm v 2]
        _ ≤ _ := this
    rw [choose_eq_desc, choose_eq_desc, div_pow, div_pow]
    rw [show (1 - (v:ℝ)*(v-1)/k) * (((k:ℝ)^2)^v / (n:ℝ)^v / v.factorial)
        = ((k:ℝ)^(2*v) * (1 - (v:ℝ)*(v-1)/k)) / ((n:ℝ)^v * v.factorial) by rw [pow_mul]; ring]
    rw [show (k.descFactorial v : ℝ)^2 / (v.factorial:ℝ)^2 / ((n.descFactorial v : ℝ) / v.factorial)
        = (k.descFactorial v : ℝ)^2 / ((n.descFactorial v : ℝ) * v.factorial) by
          field_simp]
    calc ((k:ℝ)^(2*v) * (1 - (v:ℝ)*(v-1)/k)) / ((n:ℝ)^v * v.factorial)
        ≤ (k.descFactorial v : ℝ)^2 / ((n:ℝ)^v * v.factorial) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hpos hf)
          (mul_le_mul_of_nonneg_right hdn hf.le)
  · -- `v > k` with `v(v-1) ≤ 2k` forces `v ≤ 2`, so `k = 1, v = 2` and the left side is `≤ 0`
    have hle : (1 - (v:ℝ)*(v-1)/k) ≤ 0 := by
      have h1 : (k:ℝ) + 1 ≤ v := by exact_mod_cast hv
      rw [sub_nonpos, le_div_iff₀ hk']
      nlinarith
    have : 0 ≤ (k.choose v : ℝ)^2 / n.choose v := by positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hle (by positivity)).trans this

/-- **Lemma (block chi-square mass), two-sided bounds** for the actual planted law: with
`B` labelled graphs per `v`-set, `W = B C(k,v)²/C(n,v)` satisfies
`(1 - v(v-1)/k) B (k²/n)^v/v! ≤ W ≤ B (k²/n)^v/v!` (the lower bound when `v(v-1) ≤ 2k`). -/
theorem block_mass_bounds {n k v B : ℕ} (hk : k ≤ n) (hk0 : 0 < k) (hv : v ≤ n)
    (block : Finset (Finset (Edge n))) (homogeneous : VertexHomogeneous block v)
    (slices : ∀ U : Finset (Fin n), U.card = v → (blockSlice block U).card = B) :
    (∑ E ∈ block, graphMean (plantedGraphLaw n k hk) (walshCharacter E) ^ 2) ≤
        B * (((k:ℝ)^2 / n)^v / v.factorial) ∧
      (v * (v - 1) ≤ 2 * k →
        (1 - (v:ℝ)*(v-1)/k) * (B * (((k:ℝ)^2 / n)^v / v.factorial)) ≤
          ∑ E ∈ block, graphMean (plantedGraphLaw n k hk) (walshCharacter E) ^ 2) := by
  rw [block_chi_square_mass hk hv block homogeneous slices]
  have hn : 0 < n := hk0.trans_le hk
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (choose_sq_div_le hk hn v) (by positivity)
  · intro h
    have h2 := mul_le_mul_of_nonneg_left (choose_sq_div_ge hk hk0 h) (Nat.cast_nonneg (α := ℝ) B)
    calc (1 - (v:ℝ)*(v-1)/k) * (B * (((k:ℝ)^2 / n)^v / v.factorial))
        = (B:ℝ) * ((1 - (v:ℝ)*(v-1)/k) * (((k:ℝ)^2 / n)^v / v.factorial)) := by ring
      _ ≤ (B:ℝ) * ((k.choose v : ℝ)^2 / n.choose v) := h2
      _ = _ := by ring

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
