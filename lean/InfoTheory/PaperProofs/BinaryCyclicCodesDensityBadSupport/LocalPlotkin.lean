import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.LocalCode

/-!
# Shortened Plotkin bound for local trace codes

There is a nonzero `μ ∈ 𝔽_{2^u}` whose local word has relative weight at most `β_i(a_i)`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

attribute [local instance] charTwo_of_algebra

lemma sum_range_mul_periodic {M : Type*} [AddCommMonoid M] (g : ℕ → M) (p c : ℕ)
    (hg : ∀ n k, g (n * p + k) = g k) :
    ∑ x ∈ range (c * p), g x = c • ∑ k ∈ range p, g k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hg c k

lemma wt_periodic {K : Type*} [Zero K] {b : ℕ} [NeZero b] (w : ZMod b → K) {p : ℕ}
    (hp : p ∣ b) (hw : ∀ (y : ZMod b) (n : ℕ), w (y + (n * p : ℕ)) = w y) :
    wt w = (b / p) * ((range p).filter fun k : ℕ => w (k : ZMod b) ≠ 0).card := by
  unfold wt
  rw [Finset.card_filter, Finset.card_filter]
  have h1 : ∑ y : ZMod b, (if w y ≠ 0 then 1 else 0) =
      ∑ n ∈ range b, (if w (n : ZMod b) ≠ 0 then 1 else 0) := by
    rw [← sum_zmod_val (m := b) (fun n => if w (n : ZMod b) ≠ 0 then 1 else 0)]
    simp [ZMod.natCast_zmod_val]
  rw [h1]
  obtain ⟨c, hc⟩ := hp
  have hb : b = c * p := by rw [hc, mul_comm]
  have hpb : b / p = c := by
    rcases Nat.eq_zero_or_pos p with h0 | hpos
    · subst h0; simp at hc; exact absurd hc (NeZero.ne b)
    · rw [hb, Nat.mul_div_cancel _ hpos]
  rw [hpb]
  have hrange : range b = range (c * p) := by rw [hb]
  rw [hrange, sum_range_mul_periodic _ p c, smul_eq_mul]
  intro n k
  have : ((n * p + k : ℕ) : ZMod b) = (k : ZMod b) + ((n * p : ℕ) : ZMod b) := by push_cast; ring
  rw [this, hw]

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {b : ℕ} [NeZero b]

/-- Local shortened-Plotkin lemma. -/
theorem local_plotkin {ω : F} (hω : IsPrimitiveRoot ω b) (hb : Odd b) {M : ℕ}
    (hcard : Fintype.card F = 2 ^ M) (a : ZMod b) {h : ℕ} (hh : 0 < h)
    (hhu : h ∣ ordTwo (tildeB b a)) (huM : ordTwo (tildeB b a) ∣ M) :
    ∃ μ : F, μ ≠ 0 ∧ μ ^ (2 ^ ordTwo (tildeB b a)) = μ ∧
      (wt (wd ω a h (ordTwo (tildeB b a) / h) μ) : ℝ) / b ≤
        (minFloor (tildeB b a) (ordTwo (tildeB b a) / h) (2 ^ h) : ℝ) / tildeB b a := by
  have hω1 : ω ^ b = 1 := hω.pow_eq_one
  set p := tildeB b a with hpdef
  set u := ordTwo p with hudef
  set r := u / h with hrdef
  set q := 2 ^ h with hqdef
  have hppos : 0 < p := tildeB_pos a
  haveI : NeZero p := ⟨hppos.ne'⟩
  have hpodd : Odd p := Odd.of_dvd_nat hb (tildeB_dvd b a)
  have hupos : 0 < u := ordTwo_pos hpodd
  have hhr : h * r = u := Nat.mul_div_cancel' hhu
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, mul_zero] at hhr; omega
    · exact h0
  have hup : u ≤ p := ordTwo_le hpodd
  have hrp : r ≤ p := (Nat.div_le_self _ _).trans hup
  have hq2 : 2 ≤ q := by
    rw [hqdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  obtain ⟨ℓ, hℓr, hℓmin⟩ := exists_minFloor (p := p) (q := q) hrpos
  have hℓp : ℓ ≤ p := by omega
  -- the shortened subgroup
  set K := fixF F u with hK
  set K' := K.filter (fun μ => ∀ k < ℓ, wd ω a h r μ (k : ZMod b) = 0) with hK'
  have hKcard : K.card = 2 ^ u := card_fixF F hcard (by omega) huM
  have hKsub : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ K := by
    intro x hx y hy
    simp only [hK, fixF, mem_filter, mem_univ, true_and] at hx hy ⊢
    rw [frob_sub, hx, hy]
  have hK'sub : ∀ x ∈ K', ∀ y ∈ K', x - y ∈ K' := by
    intro x hx y hy
    simp only [hK', mem_filter] at hx hy ⊢
    refine ⟨hKsub x hx.1 y hy.1, fun k hk => ?_⟩
    rw [wd_sub, hx.2 k hk, hy.2 k hk, sub_self]
  have hval : ∀ μ ∈ K, ∀ y, wd ω a h r μ y ∈ fixF F h := by
    intro μ hμ y
    simp only [hK, fixF, mem_filter, mem_univ, true_and] at hμ
    simp only [fixF, mem_filter, mem_univ, true_and]
    exact wd_frob hω1 a hhr hμ y
  -- Step A: |K| ≤ |K'| q^ℓ
  have hA : 2 ^ u ≤ K'.card * q ^ ℓ := by
    rw [← hKcard]
    let φ : F → (Fin ℓ → F) := fun μ k => wd ω a h r μ ((k : ℕ) : ZMod b)
    have hfib : ∀ v ∈ K.image φ, (K.filter fun x => φ x = v).card ≤ K'.card := by
      intro v _
      have := card_fiber_le_card_ker K hKsub φ (by
        intro x y; funext k; simp only [φ, Pi.sub_apply]; exact wd_sub ω a h r x y _) v
      have hK'eq : K' = K.filter fun x => φ x = 0 := by
        ext μ
        simp only [hK', mem_filter, φ]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, funext fun k => h2 k k.2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun k hk => by simpa using congrFun h2 ⟨k, hk⟩⟩
      calc (K.filter fun x => φ x = v).card ≤ (K.filter fun x => φ x = 0).card := by
            convert this
        _ = K'.card := by rw [hK'eq]
    have h1 := Finset.card_le_mul_card_image K K'.card hfib
    have h2 : (K.image φ).card ≤ q ^ ℓ := by
      have hsub : K.image φ ⊆ Fintype.piFinset fun _ : Fin ℓ => fixF F h := by
        intro v hv
        obtain ⟨μ, hμ, rfl⟩ := mem_image.mp hv
        rw [Fintype.mem_piFinset]
        intro k; exact hval μ hμ _
      calc (K.image φ).card ≤ (Fintype.piFinset fun _ : Fin ℓ => fixF F h).card := card_le_card hsub
        _ = (fixF F h).card ^ ℓ := by rw [Fintype.card_piFinset]; simp
        _ ≤ q ^ ℓ := Nat.pow_le_pow_left (card_fixF_le F (by omega)) ℓ
    calc K.card ≤ K'.card * (K.image φ).card := h1
      _ ≤ K'.card * q ^ ℓ := Nat.mul_le_mul_left _ h2
  -- `|K'| ≥ q^{r-ℓ}`
  have hK'big : q ^ (r - ℓ) ≤ K'.card := by
    have hu' : 2 ^ u = q ^ (r - ℓ) * q ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓr.le, hqdef, ← pow_mul, hhr]
    rw [hu'] at hA
    exact Nat.le_of_mul_le_mul_right hA (pow_pos (by omega) _)
  have hQ2 : 2 ≤ q ^ (r - ℓ) := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (r - ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
  -- Step B: Plotkin sum over class representatives
  set cw : F → ℕ := fun μ => ((range p).filter fun k : ℕ => wd ω a h r μ (k : ZMod b) ≠ 0).card
    with hcw
  have hB : q * ∑ μ ∈ K', cw μ ≤ (q - 1) * (p - ℓ) * K'.card := by
    have hswap : ∑ μ ∈ K', cw μ =
        ∑ k ∈ range p, (K'.filter fun μ => wd ω a h r μ (k : ZMod b) ≠ 0).card := by
      calc ∑ μ ∈ K', cw μ
          = ∑ μ ∈ K', ∑ k ∈ range p, (if wd ω a h r μ (k : ZMod b) ≠ 0 then 1 else 0) :=
            Finset.sum_congr rfl fun μ _ => Finset.card_filter _ _
        _ = ∑ k ∈ range p, ∑ μ ∈ K', (if wd ω a h r μ (k : ZMod b) ≠ 0 then 1 else 0) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => (Finset.card_filter _ _).symm
    rw [hswap, Finset.mul_sum]
    have hsplit : range p = range ℓ ∪ (Finset.Ico ℓ p) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk hk'; simp only [mem_range] at hk
      simp only [mem_Ico] at hk'; omega)]
    have hzero : ∑ k ∈ range ℓ, q * (K'.filter fun μ => wd ω a h r μ (k : ZMod b) ≠ 0).card = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      have : (K'.filter fun μ => wd ω a h r μ (k : ZMod b) ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro μ hμ
        simp only [hK', mem_filter] at hμ
        simp [hμ.2 k hk]
      rw [this]; simp
    rw [hzero, zero_add]
    calc ∑ k ∈ Ico ℓ p, q * (K'.filter fun μ => wd ω a h r μ (k : ZMod b) ≠ 0).card
        ≤ ∑ k ∈ Ico ℓ p, (q - 1) * K'.card := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine card_ne_zero_mul_le K' hK'sub (fun μ => wd ω a h r μ (k : ZMod b))
            (fun x y => wd_sub ω a h r x y _) (fixF F h) ?_ q (card_fixF_le F (by omega))
          intro μ hμ
          simp only [hK', mem_filter] at hμ
          exact hval μ hμ.1 _
      _ = (q - 1) * (p - ℓ) * K'.card := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; ring
  -- Step C: averaging
  have h0K' : (0 : F) ∈ K' := by
    simp only [hK', hK, fixF, mem_filter, mem_univ, true_and]
    refine ⟨zero_pow (pow_ne_zero _ two_ne_zero), fun k _ => wd_zero ω a h r _⟩
  have hne : (K'.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0K']; omega
  obtain ⟨μ, hμmem, hμavg⟩ := exists_le_average (K'.erase 0) hne cw
  have hμ0 : μ ≠ 0 := Finset.ne_of_mem_erase hμmem
  have hμK' : μ ∈ K' := Finset.mem_of_mem_erase hμmem
  have hsumle : ∑ y ∈ K'.erase 0, cw y ≤ ∑ y ∈ K', cw y :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [Finset.card_erase_of_mem h0K'] at hμavg
  set N := K'.card with hN
  have hC : q * cw μ * (N - 1) ≤ (q - 1) * (p - ℓ) * N := by
    calc q * cw μ * (N - 1) = q * (cw μ * (N - 1)) := by ring
      _ ≤ q * ∑ y ∈ K', cw y := Nat.mul_le_mul_left _ (hμavg.trans hsumle)
      _ ≤ _ := hB
  -- Step D: real arithmetic
  have hμK : μ ^ (2 ^ u) = μ := by
    simp only [hK', hK, fixF, mem_filter, mem_univ, true_and] at hμK'; exact hμK'.1
  refine ⟨μ, hμ0, hμK, ?_⟩
  have hwt : wt (wd ω a h r μ) = (b / p) * cw μ :=
    wt_periodic _ (tildeB_dvd b a) (fun y n => wd_periodic hω1 a h r μ y n)
  have hcwle : cw μ ≤ minFloor p r q := by
    rw [← hℓmin]
    unfold plotkinVal
    apply Nat.le_floor
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    set Q : ℝ := (q : ℝ) ^ (r - ℓ) with hQ
    have hQN : Q ≤ N := by rw [hQ]; exact_mod_cast hK'big
    have hQ2R : (2 : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast hQ2
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hCR : (q : ℝ) * cw μ * (N - 1) ≤ (q - 1) * ((p - ℓ : ℕ) : ℝ) * N := by
      have := hC
      have hN1' : 1 ≤ N := by exact_mod_cast hN1
      have hq1 : 1 ≤ q := by omega
      have e1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by push_cast [Nat.cast_sub hN1']; ring
      have e2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by push_cast [Nat.cast_sub hq1]; ring
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      rw [e1, e2] at this
      linarith
    have hpl : (0 : ℝ) ≤ ((p - ℓ : ℕ) : ℝ) := by positivity
    have hcw0 : (0 : ℝ) ≤ cw μ := by positivity
    -- cw * q * (Q - 1) ≤ (q - 1) * (p - ℓ) * Q
    have key : (cw μ : ℝ) * q * (Q - 1) ≤ (q - 1) * ((p - ℓ : ℕ) : ℝ) * Q := by
      have h1 : (cw μ : ℝ) * q * ((Q - 1) * N) ≤ (cw μ : ℝ) * q * (Q * (N - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      have h2 : (cw μ : ℝ) * q * (Q * (N - 1)) ≤ (q - 1) * ((p - ℓ : ℕ) : ℝ) * N * Q := by
        have := mul_le_mul_of_nonneg_right hCR (by linarith : (0 : ℝ) ≤ Q)
        nlinarith
      have hNpos : (0 : ℝ) < N := by linarith
      have h3 : ((cw μ : ℝ) * q * (Q - 1)) * N ≤ ((q - 1) * ((p - ℓ : ℕ) : ℝ) * Q) * N := by
        nlinarith
      exact le_of_mul_le_mul_right h3 hNpos
    have hqpos : (0 : ℝ) < q := by linarith
    have hQ1 : (0 : ℝ) < 1 - 1 / Q := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [le_div_iff₀ hQ1]
    have hQpos : (0 : ℝ) < Q := by linarith
    have e3 : (cw μ : ℝ) * (1 - 1 / Q) = (cw μ * (Q - 1)) / Q := by
      field_simp <;> ring
    have e4 : ((p - ℓ : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) = (((p - ℓ : ℕ) : ℝ) * (q - 1)) / q := by
      field_simp <;> ring
    rw [e3, e4, div_le_div_iff₀ hQpos hqpos]
    linarith [key]
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hpposR : (0 : ℝ) < p := by exact_mod_cast hppos
  have hbp : ((b / p : ℕ) : ℝ) = (b : ℝ) / p := by
    rw [Nat.cast_div (tildeB_dvd b a) (by exact_mod_cast hppos.ne')]
  rw [hwt, Nat.cast_mul, hbp, div_le_div_iff₀ hbpos hpposR]
  have : (cw μ : ℝ) ≤ minFloor p r q := by exact_mod_cast hcwle
  calc (b : ℝ) / p * cw μ * p = b * cw μ := by field_simp <;> ring
    _ ≤ b * minFloor p r q := by nlinarith
    _ = (minFloor p r q : ℝ) * b := by ring

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
