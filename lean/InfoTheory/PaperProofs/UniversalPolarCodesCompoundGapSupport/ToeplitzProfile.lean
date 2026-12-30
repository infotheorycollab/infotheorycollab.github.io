import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.NoiseEntropy

/-!
# Lemma 5: the entropy profile of the causal Toeplitz map

Physical bits are indexed by `(i, q)`, bit `i < b` of column `q < T`, plus
`L` trailing bits. The causal Toeplitz map is
`V_s^{(m)} = Σ_{q ≤ s} (B_{s-q} X_q)^{(m)}`, and `blk B P` is the family of
the outputs `V_s^{(m)}` with `P m s`.

By linearity and output symmetry all entropies `H(· | Y)` of linear functions
of a uniform input equal the entropies `Hc` of the same functions of the
channel noise, so the lemma is proved for the noise word. The only facts used
are submodularity, independence of the columns and time invariance.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge NoiseEntropy
open Classical

variable {b T L : ℕ}

/-- Index of physical (or decoder) positions: stream-major blocks, then the tail. -/
def I (b T L : ℕ) : (Fin b × Fin T) ⊕ Fin L ≃ Fin (b * T + L) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem I_inl_val (m : Fin b) (s : Fin T) : (I b T L (Sum.inl (m, s))).val = s.val + T * m.val := by
  simp [I, finProdFinEquiv]

theorem I_inr_val (t : Fin L) : (I b T L (Sum.inr t)).val = b * T + t.val := by
  simp [I]

/-- Position of bit `i` of column `q`. -/
def ix (L : ℕ) (i : Fin b) (q : Fin T) : Fin (b * T + L) := I b T L (Sum.inl (i, q))

theorem ix_inj {i i' : Fin b} {q q' : Fin T} : ix L i q = ix L i' q' ↔ i = i' ∧ q = q' := by
  unfold ix
  rw [(I b T L).apply_eq_iff_eq]
  simp

/-- The causal Toeplitz output `V_s^{(m)}`. -/
def V (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (m : Fin b) (s : Fin T)
    (z : Fin (b * T + L) → ZMod 2) : ZMod 2 :=
  ∑ q : Fin T, if q ≤ s then ∑ i, B (s.val - q.val) m i * z (ix L i q) else 0

/-- The outputs selected by `P`. -/
noncomputable def blk (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2))
    (P : Fin b → Fin T → Prop) (z : Fin (b * T + L) → ZMod 2) (x : Fin b × Fin T) : ZMod 2 :=
  if P x.1 x.2 then V L B x.1 x.2 z else 0

variable {B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)} {K : Type} [Fintype K]

theorem blk_eq_iff {P : Fin b → Fin T → Prop} {z z' : Fin (b * T + L) → ZMod 2} :
    blk L B P z = blk L B P z' ↔ ∀ m s, P m s → V L B m s z = V L B m s z' := by
  constructor
  · intro h m s hP
    have := congrFun h (m, s)
    simpa [blk, hP] using this
  · intro h
    funext x
    unfold blk
    split_ifs with hP
    · exact h _ _ hP
    · rfl

/-- Positions of the first `k` columns. -/
noncomputable def cols (b T L k : ℕ) : Finset (Fin (b * T + L)) :=
  (Finset.univ.filter fun x : Fin b × Fin T => x.2.val < k).map
    ⟨fun x => ix L x.1 x.2, fun x y h => Prod.ext (ix_inj.1 h).1 (ix_inj.1 h).2⟩

theorem mem_cols {k : ℕ} {j : Fin (b * T + L)} :
    j ∈ cols b T L k ↔ ∃ i q, q.val < k ∧ ix L i q = j := by
  unfold cols
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  rfl

theorem card_cols {k : ℕ} (hk : k ≤ T) : (cols b T L k).card = b * k := by
  unfold cols
  rw [Finset.card_map]
  have : (Finset.univ.filter fun x : Fin b × Fin T => x.2.val < k) =
      Finset.univ ×ˢ Finset.univ.map (Fin.castLEEmb hk) := by
    ext ⟨i, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨q.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; exact a.2
  rw [this, Finset.card_product, Finset.card_map]
  simp

/-- Rotation of the columns by `k`. -/
def colRot (b T L : ℕ) [NeZero T] (k : ℕ) : Equiv.Perm (Fin (b * T + L)) :=
  (I b T L).symm.trans ((Equiv.sumCongr
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Fin.ofNat T k))) (Equiv.refl _)).trans
    (I b T L))

theorem colRot_ix [NeZero T] {k : ℕ} (i : Fin b) (q : Fin T) (h : q.val + k < T) :
    colRot b T L k (ix L i q) = ix L i ⟨q.val + k, h⟩ := by
  unfold colRot ix
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.coe_addRight]
  congr 3
  apply Fin.ext
  rw [Fin.val_add]
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt h

/-- `V_s` reads only the columns up to `s`. -/
theorem V_congr {m : Fin b} {s : Fin T} {z z' : Fin (b * T + L) → ZMod 2}
    (h : ∀ i, ∀ q : Fin T, q ≤ s → z (ix L i q) = z' (ix L i q)) :
    V L B m s z = V L B m s z' := by
  unfold V
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · exact Finset.sum_congr rfl fun i _ => by rw [h i q hq]
  · rfl

/-- **Time invariance.** Up to the contribution of the first `k` columns,
`V_{s+k}(X) = V_s(X shifted by k)`. -/
theorem V_shift [NeZero T] {k : ℕ} (m : Fin b) (s : Fin T) (h : s.val + k < T)
    (z : Fin (b * T + L) → ZMod 2) :
    V L B m ⟨s.val + k, h⟩ z = V L B m s (z ∘ colRot b T L k) +
      ∑ q : Fin T, if q.val < k then ∑ i, B (s.val + k - q.val) m i * z (ix L i q) else 0 := by
  have hsplit : V L B m ⟨s.val + k, h⟩ z =
      (∑ q : Fin T, if k ≤ q.val ∧ q.val ≤ s.val + k then
        ∑ i, B (s.val + k - q.val) m i * z (ix L i q) else 0) +
      ∑ q : Fin T, if q.val < k then ∑ i, B (s.val + k - q.val) m i * z (ix L i q) else 0 := by
    unfold V
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (q ≤ (⟨s.val + k, h⟩ : Fin T)) ↔ q.val ≤ s.val + k := Iff.rfl
    by_cases h1 : q.val < k
    · rw [ite_eq_left (this.2 (by omega)), ite_eq_right (by omega), ite_eq_left h1, zero_add]
    · by_cases h2 : q.val ≤ s.val + k
      · rw [ite_eq_left (this.2 h2), ite_eq_left ⟨by omega, h2⟩, ite_eq_right h1, add_zero]
      · rw [ite_eq_right (mt this.1 h2), ite_eq_right (by omega), ite_eq_right h1, add_zero]
  rw [hsplit]
  congr 1
  unfold V
  symm
  refine Finset.sum_bij_ne_zero (fun q _ hq => (⟨q.val + k, by
      have : q ≤ s := by by_contra hc; exact hq (ite_eq_right hc)
      have : q.val ≤ s.val := this
      omega⟩ : Fin T)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro q _ hq q' _ hq' he
    have := congrArg Fin.val he
    simp only at this
    exact Fin.ext (by omega)
  · intro q _ hq
    have hc : k ≤ q.val ∧ q.val ≤ s.val + k := by by_contra hc; exact hq (ite_eq_right hc)
    rw [ite_eq_left hc] at hq
    have hq2 : (⟨q.val - k, by omega⟩ : Fin T).val + k < T := by simp only; omega
    have hq3 : (⟨(⟨q.val - k, by omega⟩ : Fin T).val + k, hq2⟩ : Fin T) = q := by
      apply Fin.ext; simp only; omega
    refine ⟨⟨q.val - k, by omega⟩, Finset.mem_univ _, ?_, hq3⟩
    rw [ite_eq_left (show (⟨q.val - k, by omega⟩ : Fin T) ≤ s from by
      change q.val - k ≤ s.val; omega)]
    convert hq using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, colRot_ix i _ hq2, hq3]
    change B (s.val - (q.val - k)) m i * _ = _
    rw [show s.val - (q.val - k) = s.val + k - q.val by omega]
  · intro q _ hq
    have hc : q ≤ s := by by_contra hc; exact hq (ite_eq_right hc)
    have hc' : q.val ≤ s.val := hc
    have hlt : q.val + k < T := by omega
    rw [ite_eq_left hc, ite_eq_left (by simp only; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, colRot_ix i q hlt]
    change _ = B (s.val + k - (q.val + k)) m i * _
    rw [Nat.add_sub_add_right]

/-- **Conditioning on the first `k` columns.** What remains is a time-shifted,
independent copy of the outputs. -/
theorem Hc_blk_cols [NeZero T] (R : ReliabilityLabels K) {k : ℕ} (hk : k ≤ T)
    (P : Fin b → Fin T → Prop) :
    Hc R (fun z => (blk L B P z, res (cols b T L k) z)) =
      b * k * R.channel.entropy +
        Hc R (blk L B fun (m : Fin b) (s : Fin T) =>
          ∃ h : s.val + k < T, P m ⟨s.val + k, h⟩) := by
  set P' : Fin b → Fin T → Prop := fun m s => ∃ h : s.val + k < T, P m ⟨s.val + k, h⟩
  have h1 : Hc R (fun z => (blk L B P z, res (cols b T L k) z)) =
      Hc R (fun z => (blk L B P' (z ∘ colRot b T L k), res (cols b T L k) z)) := by
    refine Hc_congr R fun z z' => ?_
    simp only [Prod.mk.injEq]
    refine and_congr_left fun hres => ?_
    have hz : ∀ i, ∀ q : Fin T, q.val < k → z (ix L i q) = z' (ix L i q) := fun i q hq =>
      (res_eq_iff _ _ _).1 hres _ (mem_cols.2 ⟨i, q, hq, rfl⟩)
    have hW : ∀ m, ∀ s : Fin T,
        (∑ q : Fin T, if q.val < k then ∑ i, B (s.val + k - q.val) m i * z (ix L i q) else 0) =
        ∑ q : Fin T, if q.val < k then ∑ i, B (s.val + k - q.val) m i * z' (ix L i q) else 0 := by
      intro m s
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · exact Finset.sum_congr rfl fun i _ => by rw [hz i q hq]
      · rfl
    rw [blk_eq_iff, blk_eq_iff]
    constructor
    · rintro h m s ⟨hs, hP⟩
      have := h m _ hP
      rw [V_shift m s hs, V_shift m s hs, hW] at this
      exact add_right_cancel this
    · intro h m s hP
      by_cases hs : s.val < k
      · refine V_congr fun i q hq => hz i q ?_
        exact lt_of_le_of_lt (show q.val ≤ s.val from hq) hs
      · have hs' : (⟨s.val - k, by omega⟩ : Fin T).val + k < T := by simp only; omega
        have he : (⟨(⟨s.val - k, by omega⟩ : Fin T).val + k, hs'⟩ : Fin T) = s := by
          apply Fin.ext; simp only; omega
        have := h m ⟨s.val - k, by omega⟩ ⟨hs', by rw [he]; exact hP⟩
        have e1 := V_shift (L := L) (B := B) m ⟨s.val - k, by omega⟩ hs' z
        have e2 := V_shift (L := L) (B := B) m ⟨s.val - k, by omega⟩ hs' z'
        rw [he] at e1 e2
        rw [e1, e2, this, hW]
  have h2 : Reads (cols b T L k)ᶜ (fun z => blk L B P' (z ∘ colRot b T L k)) := by
    intro z z' hz
    change blk L B P' (z ∘ colRot b T L k) = blk L B P' (z' ∘ colRot b T L k)
    rw [blk_eq_iff]
    rintro m s ⟨hs, -⟩
    refine V_congr fun i q hq => ?_
    have hq' : q.val ≤ s.val := hq
    rw [Function.comp_apply, Function.comp_apply, colRot_ix i q (by omega)]
    refine hz _ ?_
    rw [Finset.mem_compl, mem_cols]
    rintro ⟨i', q', hq'', he⟩
    have := congrArg Fin.val (ix_inj.1 he).2
    simp only at this
    omega
  have h3 : Reads (cols b T L k) (res (cols b T L k)) := fun z z' hz => (res_eq_iff _ _ _).2 hz
  rw [h1, Hc_indep R (disjoint_compl_left) h2 h3, Hc_perm R (colRot b T L k) (blk L B P'),
    Hc_res, card_cols hk]
  push_cast
  ring

/-! ### The profile functions -/

/-- Streams `< k`, times `< s`. -/
noncomputable def F (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (T : ℕ)
    (R : ReliabilityLabels K) (k s : ℕ) : ℝ :=
  Hc R (blk (T := T) L B fun m q => m.val < k ∧ q.val < s)

/-- Streams `< m₀` completely, and stream `m₀` up to time `s`. -/
noncomputable def J (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (T : ℕ)
    (R : ReliabilityLabels K) (m₀ s : ℕ) : ℝ :=
  Hc R (blk (T := T) L B fun m q => m.val < m₀ ∨ (m.val = m₀ ∧ q.val < s))

theorem Hc_blk_mono (R : ReliabilityLabels K) {P Q : Fin b → Fin T → Prop}
    (h : ∀ m s, P m s → Q m s) : Hc R (blk L B P) ≤ Hc R (blk L B Q) :=
  Hc_mono R fun z z' hz => blk_eq_iff.2 fun m s hP => blk_eq_iff.1 hz m s (h m s hP)

theorem Hc_blk_congr (R : ReliabilityLabels K) {P Q : Fin b → Fin T → Prop}
    (h : ∀ m s, P m s ↔ Q m s) : Hc R (blk L B P) = Hc R (blk L B Q) := by
  have : P = Q := by funext m s; exact propext (h m s)
  rw [this]

theorem F_zero_time (R : ReliabilityLabels K) (k : ℕ) : F L B T R k 0 = 0 := by
  unfold F
  rw [← Hc_const (n := b * T + L) R (0 : Fin 1)]
  exact Hc_congr R fun z z' => by simp [blk_eq_iff]

theorem J_zero (R : ReliabilityLabels K) (m₀ : ℕ) : J L B T R m₀ 0 = F L B T R m₀ T :=
  Hc_blk_congr R fun m s => by simp

theorem J_full (R : ReliabilityLabels K) (m₀ : ℕ) : J L B T R m₀ T = F L B T R (m₀ + 1) T :=
  Hc_blk_congr R fun m s => by have := s.2; constructor <;> intro _ <;> omega

/-- **Lemma 5(1), `d`.** One more time step adds at most `k` bits. -/
theorem F_succ_le_bits (R : ReliabilityLabels K) {k s : ℕ} (hk : k ≤ b) (hs : s < T) :
    F L B T R k (s + 1) ≤ k + F L B T R k s := by
  have h := Hc_bits_le R (fun z (m : Fin k) => V L B (Fin.castLE hk m) (⟨s, hs⟩ : Fin T) z)
    (blk L B fun m q => m.val < k ∧ q.val < s)
  rw [Fintype.card_fin] at h
  refine le_trans ?_ h
  refine Hc_mono R fun z z' hz => ?_
  simp only [Prod.mk.injEq, blk_eq_iff] at hz ⊢
  rintro m q ⟨hm, hq⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
  · exact hz.2 m q ⟨hm, hq⟩
  · have h1 := congrFun hz.1 ⟨m.val, hm⟩
    have h2 : (⟨s, hs⟩ : Fin T) = q := Fin.ext hq.symm
    have h3 : Fin.castLE hk ⟨m.val, hm⟩ = m := Fin.ext rfl
    simpa only [h2, h3] using h1

/-- **Lemma 5(1), `e`.** One more time step adds at most `b x` bits. -/
theorem F_succ_le_column (R : ReliabilityLabels K) {k s : ℕ} (hs : s < T) :
    F L B T R k (s + 1) ≤ b * R.channel.entropy + F L B T R k s := by
  haveI : NeZero T := ⟨by omega⟩
  have h := Hc_blk_cols (L := L) (B := B) R (k := 1) (T := T) (by omega)
    (fun m q => m.val < k ∧ q.val < s + 1)
  have h1 : F L B T R k (s + 1) ≤ Hc R (fun z =>
      (blk L B (fun (m : Fin b) (q : Fin T) => m.val < k ∧ q.val < s + 1) z,
        res (cols b T L 1) z)) :=
    Hc_mono R fun z z' hz => (Prod.mk.inj hz).1
  rw [h] at h1
  have h2 : Hc R (blk L B fun (m : Fin b) (q : Fin T) =>
      ∃ h : q.val + 1 < T, m.val < k ∧ (⟨q.val + 1, h⟩ : Fin T).val < s + 1) ≤ F L B T R k s :=
    Hc_blk_mono R fun m q ⟨_, hm, hq⟩ => ⟨hm, by simpa using hq⟩
  push_cast at h1
  linarith

/-- The increment of `J` as a conditional entropy of one output bit. -/
theorem J_succ (R : ReliabilityLabels K) {m₀ s : ℕ} (hm : m₀ < b) (hs : s < T) :
    J L B T R m₀ (s + 1) = Hc R (fun z => (V L B ⟨m₀, hm⟩ (⟨s, hs⟩ : Fin T) z,
      blk L B (fun (m : Fin b) (q : Fin T) => m.val < m₀ ∨ (m.val = m₀ ∧ q.val < s)) z)) := by
  refine Hc_congr R fun z z' => ?_
  simp only [Prod.mk.injEq, blk_eq_iff]
  constructor
  · intro h
    exact ⟨h _ _ (Or.inr ⟨rfl, Nat.lt_succ_self s⟩), fun m q hq => h m q (by omega)⟩
  · rintro ⟨h1, h2⟩ m q hq
    by_cases hc : m.val < m₀ ∨ (m.val = m₀ ∧ q.val < s)
    · exact h2 m q hc
    · have e1 : m = ⟨m₀, hm⟩ := Fin.ext (by simp only; omega)
      have e2 : q = ⟨s, hs⟩ := Fin.ext (by simp only; omega)
      rw [e1, e2]; exact h1

/-- **Lemma 5(2).** Within a stream the bit entropies are nondecreasing in time. -/
theorem stream_monotone (R : ReliabilityLabels K) {m₀ s : ℕ} (hm : m₀ < b) (hs : s + 1 < T) :
    J L B T R m₀ (s + 1) - J L B T R m₀ s ≤ J L B T R m₀ (s + 2) - J L B T R m₀ (s + 1) := by
  haveI : NeZero T := ⟨by omega⟩
  let Q : ℕ → Fin b → Fin T → Prop := fun a m q => m.val < m₀ ∨ (m.val = m₀ ∧ q.val < a)
  let Q' : ℕ → Fin b → Fin T → Prop := fun a m q =>
    (m.val < m₀ ∧ q.val + 1 < T) ∨ (m.val = m₀ ∧ q.val < a)
  have hJ : ∀ a, J L B T R m₀ a = Hc R (blk L B (Q a)) := fun a => rfl
  have hshift : ∀ a, a + 1 ≤ T → Hc R (fun z => (blk L B (Q (a + 1)) z, res (cols b T L 1) z)) =
      b * R.channel.entropy + Hc R (blk L B (Q' a)) := by
    intro a ha
    rw [Hc_blk_cols R (by omega)]
    push_cast
    rw [mul_one]
    congr 1
    refine Hc_blk_congr R fun m q => ?_
    simp only [Q, Q', exists_prop]
    constructor
    · rintro ⟨h, h1 | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr ⟨h1, by omega⟩⟩
  -- add the first column to the conditioning
  have h1 := Hc_submod R (fun z => V L B ⟨m₀, hm⟩ (⟨s + 1, hs⟩ : Fin T) z)
    (g := fun z => (blk L B (Q (s + 1)) z, res (cols b T L 1) z)) (g' := blk L B (Q (s + 1)))
    (fun z z' h => (Prod.mk.inj h).1)
  rw [← J_succ R hm hs, ← hJ, hshift s (by omega)] at h1
  have h2 : Hc R (fun z => (V L B ⟨m₀, hm⟩ (⟨s + 1, hs⟩ : Fin T) z,
      blk L B (Q (s + 1)) z, res (cols b T L 1) z)) =
      Hc R (fun z => (blk L B (Q (s + 2)) z, res (cols b T L 1) z)) := by
    refine Hc_congr R fun z z' => ?_
    simp only [Prod.mk.injEq, ← and_assoc]
    refine and_congr_left fun _ => ?_
    simp only [blk_eq_iff, Q]
    constructor
    · rintro ⟨h1, h2⟩ m q hq
      by_cases hc : m.val < m₀ ∨ (m.val = m₀ ∧ q.val < s + 1)
      · exact h2 m q hc
      · have e1 : m = ⟨m₀, hm⟩ := Fin.ext (by simp only; omega)
        have e2 : q = ⟨s + 1, hs⟩ := Fin.ext (by simp only; omega)
        rw [e1, e2]; exact h1
    · intro h
      exact ⟨h _ _ (Or.inr ⟨rfl, Nat.lt_succ_self _⟩), fun m q hq => h m q (by omega)⟩
  rw [h2, hshift (s + 1) (by omega)] at h1
  -- compare the shifted family with the original one
  have h3 := Hc_submod R (fun z => V L B ⟨m₀, hm⟩ (⟨s, by omega⟩ : Fin T) z)
    (g := blk L B (Q s)) (g' := blk L B (Q' s))
    (fun z z' h => blk_eq_iff.2 fun m q hq => blk_eq_iff.1 h m q (by simp only [Q, Q'] at hq ⊢; omega))
  rw [← J_succ R hm (by omega), ← hJ] at h3
  have h4 : Hc R (fun z => (V L B ⟨m₀, hm⟩ (⟨s, by omega⟩ : Fin T) z, blk L B (Q' s) z)) =
      Hc R (blk L B (Q' (s + 1))) := by
    refine Hc_congr R fun z z' => ?_
    simp only [Prod.mk.injEq, blk_eq_iff, Q']
    constructor
    · rintro ⟨h1, h2⟩ m q hq
      by_cases hc : (m.val < m₀ ∧ q.val + 1 < T) ∨ (m.val = m₀ ∧ q.val < s)
      · exact h2 m q hc
      · have e1 : m = ⟨m₀, hm⟩ := Fin.ext (by simp only; omega)
        have e2 : q = ⟨s, by omega⟩ := Fin.ext (by simp only; omega)
        rw [e1, e2]; exact h1
    · intro h
      exact ⟨h _ _ (Or.inr ⟨rfl, Nat.lt_succ_self _⟩), fun m q hq => h m q (by omega)⟩
  rw [h4] at h3
  linarith

/-- **Lemma 5(3), superadditive form.** -/
theorem J_ge (R : ReliabilityLabels K) {r k : ℕ} (hk : k ≤ T) :
    F L B T R (r + 1) k + F L B T R r (T - k) ≤ J L B T R r k := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h1 : F L B 0 R (r + 1) k = 0 := by
      rw [show k = 0 by omega]; exact F_zero_time R _
    have h2 : F L B 0 R r (0 - k) = 0 := by rw [Nat.zero_sub]; exact F_zero_time R _
    rw [h1, h2, add_zero]
    exact Hc_nonneg R _
  haveI : NeZero T := ⟨by omega⟩
  have h := Hc_submod R (blk L B fun (m : Fin b) (_ : Fin T) => m.val < r)
    (g := res (cols b T L k)) (g' := blk L B fun (m : Fin b) (q : Fin T) => m.val < r + 1 ∧ q.val < k)
    (fun z z' hz => blk_eq_iff.2 fun m q hq => V_congr fun i q' hq' =>
      (res_eq_iff _ _ _).1 hz _ (mem_cols.2 ⟨i, q', lt_of_le_of_lt (show q'.val ≤ q.val from hq') hq.2,
        rfl⟩))
  rw [Hc_blk_cols R hk, Hc_res, card_cols hk] at h
  have h1 : Hc R (fun z => (blk L B (fun (m : Fin b) (_ : Fin T) => m.val < r) z,
      blk L B (fun (m : Fin b) (q : Fin T) => m.val < r + 1 ∧ q.val < k) z)) = J L B T R r k := by
    refine Hc_congr R fun z z' => ?_
    simp only [Prod.mk.injEq, blk_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩ m q (hq | hq)
      · exact h1 m q hq
      · exact h2 m q ⟨by omega, hq.2⟩
    · intro h
      exact ⟨fun m q hq => h m q (Or.inl hq), fun m q hq => h m q (by omega)⟩
  have h2 : Hc R (blk L B fun (m : Fin b) (q : Fin T) => ∃ _ : q.val + k < T, m.val < r) =
      F L B T R r (T - k) :=
    Hc_blk_congr R fun m q => by simp only [exists_prop]; omega
  rw [h1, h2] at h
  have h3 : F L B T R (r + 1) k =
      Hc R (blk L B fun (m : Fin b) (q : Fin T) => m.val < r + 1 ∧ q.val < k) := rfl
  rw [h3]
  push_cast at h
  linarith

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
