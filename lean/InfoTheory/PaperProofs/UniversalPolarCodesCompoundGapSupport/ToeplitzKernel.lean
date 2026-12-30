import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzProfile
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CitedInputs

/-!
# The stream-major causal Toeplitz kernel and its `2D` profile bound

`KT L B` is the matrix of `X ↦ U` (row convention `u = x K`): the `bT`
Toeplitz outputs in stream-major order, then the trailing block, which adds
the last bit to the last but one. If `B 0` is invertible, `KT L B` has an
inverse kernel `G`, and `G` is polarizing because its last row has weight two.

`profile_bound` is Lemma 5(4) (eq. (2D-profile)) with the `L` trailing
positions included.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge NoiseEntropy
open InfoTheory.Problems.PolarCodeScalingExponent
open Classical

variable {b T L : ℕ} {B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)} {K : Type} [Fintype K]

/-- The trailing block: identity, plus the last bit added to the last but one. -/
def tailK (t t' : Fin L) : ZMod 2 :=
  if t = t' ∨ (t.val + 1 = L ∧ t'.val + 2 = L) then 1 else 0

/-- Entries of the inverse kernel on the split index set. -/
def KTs (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (T : ℕ) :
    (Fin b × Fin T) ⊕ Fin L → (Fin b × Fin T) ⊕ Fin L → ZMod 2
  | Sum.inl x, Sum.inl y => if x.2 ≤ y.2 then B (y.2.val - x.2.val) y.1 x.1 else 0
  | Sum.inr t, Sum.inr t' => tailK t t'
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0

/-- The map `X ↦ U` as a matrix in row convention. -/
def KT (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (T : ℕ) :
    Fin (b * T + L) → Fin (b * T + L) → ZMod 2 :=
  fun j a => KTs L B T ((I b T L).symm j) ((I b T L).symm a)

theorem kernelWord_KT_inl (m : Fin b) (s : Fin T) (z : Fin (b * T + L) → ZMod 2) :
    kernelWord (KT L B T) z (I b T L (Sum.inl (m, s))) = V L B m s z := by
  unfold kernelWord KT V
  rw [← (I b T L).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, KTs, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp

theorem kernelWord_KT_inr (hL : 2 ≤ L) (t' : Fin L) (z : Fin (b * T + L) → ZMod 2) :
    kernelWord (KT L B T) z (I b T L (Sum.inr t')) =
      z (I b T L (Sum.inr t')) +
        if t'.val + 2 = L then z (I b T L (Sum.inr ⟨L - 1, by omega⟩)) else 0 := by
  unfold kernelWord KT
  rw [← (I b T L).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, KTs, mul_zero, Finset.sum_const_zero, zero_add]
  have h : ∀ t : Fin L, z (I b T L (Sum.inr t)) * tailK t t' =
      (if t = t' then z (I b T L (Sum.inr t)) else 0) +
        if t = ⟨L - 1, by omega⟩ then (if t'.val + 2 = L then z (I b T L (Sum.inr t)) else 0)
          else 0 := by
    intro t
    unfold tailK
    by_cases h1 : t = t'
    · have h2 : ¬ (t = ⟨L - 1, by omega⟩ ∧ t'.val + 2 = L) := by
        rintro ⟨h3, h4⟩
        have := congrArg Fin.val h3
        rw [h1] at this
        simp only at this; omega
      by_cases h3 : t = ⟨L - 1, by omega⟩
      · have h4 : ¬ t'.val + 2 = L := fun h => h2 ⟨h3, h⟩
        simp [h1, h4]
      · simp [h1, h1 ▸ h3]
    · by_cases h3 : t = ⟨L - 1, by omega⟩
      · have h5 : t.val + 1 = L := by rw [h3]; simp only; omega
        by_cases h4 : t'.val + 2 = L
        · simp [h1, h3 ▸ h1, h4, h3, h5, show L - 1 + 1 = L by omega]
        · simp [h1, h4]
      · have h5 : ¬ t.val + 1 = L := fun h => h3 (Fin.ext (by simp only; omega))
        simp [h1, h3, h5]
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_add_distrib]
  simp

/-- With `B 0` invertible the map `X ↦ U` is injective. -/
theorem kernelWord_KT_injective (hL : 2 ≤ L) (hB : IsUnit (B 0)) :
    Function.Injective (kernelWord (KT L B T)) := by
  have h0 : ∀ z, kernelWord (KT L B T) z = 0 → z = 0 := by
    intro z hz
    have hcol : ∀ n : ℕ, ∀ q : Fin T, q.val = n → ∀ i, z (ix L i q) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro q hq
        have hV : ∀ m, V L B m q z = 0 := fun m => by
          rw [← kernelWord_KT_inl, hz]; rfl
        have hmv : (B 0).mulVec (fun i => z (ix L i q)) = 0 := by
          funext m
          have := hV m
          unfold V at this
          rw [Finset.sum_eq_single q] at this
          · simpa [Matrix.mulVec, dotProduct] using this
          · intro q' _ hq'
            split_ifs with hle
            · refine Finset.sum_eq_zero fun i _ => ?_
              have hlt : q'.val < q.val := lt_of_le_of_ne hle fun h => hq' (Fin.ext h)
              rw [ih q'.val (by omega) q' rfl i, mul_zero]
            · rfl
          · simp
        have hinj := Matrix.mulVec_injective_of_isUnit hB
        have := hinj (hmv.trans (Matrix.mulVec_zero _).symm)
        exact fun i => congrFun this i
    have hlast : z (I b T L (Sum.inr ⟨L - 1, by omega⟩)) = 0 := by
      have h := kernelWord_KT_inr (B := B) (T := T) hL ⟨L - 1, by omega⟩ z
      rw [hz, ite_eq_right (by simp only; omega), add_zero] at h
      exact h.symm
    funext j
    obtain ⟨x, rfl⟩ := (I b T L).surjective j
    rcases x with ⟨i, q⟩ | t
    · exact hcol q.val q rfl i
    · have h := kernelWord_KT_inr (B := B) (T := T) hL t z
      rw [hz, hlast, ite_self, add_zero] at h
      exact h.symm
  intro x y hxy
  have h : kernelWord (KT L B T) (x + y) = 0 := by
    rw [kernelWord_additive, hxy, binaryWord_double]
  have h2 := h0 _ h
  calc x = x + (y + y) := by rw [binaryWord_double, add_zero]
    _ = y := by rw [← add_assoc, h2, zero_add]

/-- **The Toeplitz kernel.** The inverse kernel exists and is polarizing. -/
theorem exists_kernel (hL : 2 ≤ L) (hB : IsUnit (B 0)) :
    ∃ G : Fin (b * T + L) → Fin (b * T + L) → ZMod 2, IsPolarizing (b * T + L) G ∧
      Function.LeftInverse (kernelWord (KT L B T)) (kernelWord G) := by
  have hinj := kernelWord_KT_injective (T := T) hL hB
  have hsurj := Finite.surjective_of_injective hinj
  choose g hg using hsurj
  let e : Fin (b * T + L) → Fin (b * T + L) → ZMod 2 := fun i j => if i = j then 1 else 0
  let G : Fin (b * T + L) → Fin (b * T + L) → ZMod 2 := fun i => g (e i)
  have hinv : ∀ i j, ∑ k, G i k * KT L B T k j = if i = j then 1 else 0 := by
    intro i j
    exact congrFun (hg (e i)) j
  refine ⟨G, ⟨⟨KT L B T, hinv⟩, ?_⟩, UniversalPolarCodesCompoundGap.kernelWord_leftInverse hinv⟩
  -- the last row
  let j₁ : Fin (b * T + L) := I b T L (Sum.inr ⟨L - 2, by omega⟩)
  let j₂ : Fin (b * T + L) := I b T L (Sum.inr ⟨L - 1, by omega⟩)
  have hj : j₁ ≠ j₂ := by
    intro h
    have := Sum.inr.inj ((I b T L).injective h)
    have := congrArg Fin.val this
    simp only at this; omega
  have hrow : G j₂ = e j₁ + e j₂ := by
    apply hinj
    change kernelWord (KT L B T) (g (e j₂)) = _
    rw [hg]
    funext a
    obtain ⟨x, rfl⟩ := (I b T L).surjective a
    rcases x with ⟨m, s⟩ | t
    · rw [kernelWord_KT_inl]
      have h1 : V L B m s (e j₁ + e j₂) = 0 := by
        unfold V
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs
        · refine Finset.sum_eq_zero fun i _ => ?_
          simp [e, j₁, j₂, ix]
        · rfl
      rw [h1]
      simp [e, j₂]
    · rw [kernelWord_KT_inr hL]
      have hv : ∀ t : Fin L, (e j₁ + e j₂) (I b T L (Sum.inr t)) =
          (if t.val + 2 = L then 1 else 0) + if t.val + 1 = L then 1 else 0 := by
        intro t
        have e1 : (j₁ = I b T L (Sum.inr t)) ↔ t.val + 2 = L := by
          simp only [j₁, (I b T L).apply_eq_iff_eq, Sum.inr.injEq, Fin.ext_iff]; omega
        have e2 : (j₂ = I b T L (Sum.inr t)) ↔ t.val + 1 = L := by
          simp only [j₂, (I b T L).apply_eq_iff_eq, Sum.inr.injEq, Fin.ext_iff]; omega
        simp only [Pi.add_apply, e, e1, e2]
      have e2 : (j₂ = I b T L (Sum.inr t)) ↔ t.val + 1 = L := by
        simp only [j₂, (I b T L).apply_eq_iff_eq, Sum.inr.injEq, Fin.ext_iff]; omega
      rw [hv, hv]
      simp only [e, e2]
      by_cases h1 : t.val + 2 = L
      · have h2 : ¬ t.val + 1 = L := by omega
        simp [h1, h2, show ¬ L - 1 + 2 = L by omega, show L - 1 + 1 = L by omega,
          show (1 : ZMod 2) + 1 = 0 by decide]
      · by_cases h2 : t.val + 1 = L <;> simp [h1, h2]
  have hG1 : G j₂ j₁ ≠ 0 := by rw [hrow]; simp [e, hj.symm]
  have hG2 : G j₂ j₂ ≠ 0 := by rw [hrow]; simp [e, hj]
  have hmax : ∀ j : Fin (b * T + L), j ≠ j₂ → j < j₂ := by
    intro j hne
    have h2 : j₂.val = b * T + (L - 1) := I_inr_val _
    have h3 := j.2
    have h4 : j.val ≠ j₂.val := fun h => hne (Fin.ext h)
    exact Fin.lt_def.2 (by omega)
  intro σ
  by_cases h : σ.symm j₁ = j₂
  · refine ⟨j₂, σ.symm j₂, hmax _ fun h2 => hj ?_, by simpa using hG2⟩
    exact σ.symm.injective (h.trans h2.symm)
  · exact ⟨j₂, σ.symm j₁, hmax _ h, by simpa using hG1⟩

/-! ### Prefix entropies of the kernel -/

theorem labelPrefixEntropy_KT (R : ReliabilityLabels K) {m₀ s₀ k : ℕ} (hs : s₀ ≤ T) (hm : m₀ < b)
    (hk : k ≤ b * T + L) (hkv : k = T * m₀ + s₀) :
    R.labelPrefixEntropy (KT L B T) hk = J L B T R m₀ s₀ := by
  rw [labelPrefixEntropy_eq_Hc]
  refine Hc_congr R fun z z' => ?_
  rw [blk_eq_iff]
  have hlt : ∀ (m : Fin b) (s : Fin T), s.val + T * m.val < k ↔
      m.val < m₀ ∨ (m.val = m₀ ∧ s.val < s₀) := by
    intro m s
    have hs2 := s.2
    constructor
    · intro h
      rcases lt_trichotomy m.val m₀ with h1 | h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩; rw [h1] at h; omega
      · have : T * (m₀ + 1) ≤ T * m.val := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_succ] at this; omega
    · rintro (h | ⟨h, h2⟩)
      · have : T * (m.val + 1) ≤ T * m₀ := Nat.mul_le_mul_left _ h
        rw [Nat.mul_succ] at this; omega
      · rw [h]; omega
  constructor
  · intro h m s hP
    have hlt' := (hlt m s).2 hP
    have := congrFun h ⟨s.val + T * m.val, hlt'⟩
    have he : Fin.castLE hk ⟨s.val + T * m.val, hlt'⟩ = I b T L (Sum.inl (m, s)) :=
      Fin.ext (I_inl_val m s).symm
    simp only [restrictWord, he, kernelWord_KT_inl] at this
    exact this
  · intro h
    funext a
    unfold restrictWord
    obtain ⟨x, hx⟩ := (I b T L).surjective (Fin.castLE hk a)
    have hval := congrArg Fin.val hx
    rw [← hx]
    rcases x with ⟨m, s⟩ | t
    · rw [kernelWord_KT_inl, kernelWord_KT_inl]
      rw [I_inl_val] at hval
      exact h m s ((hlt m s).1 (by rw [hval]; exact a.2))
    · exfalso
      rw [I_inr_val] at hval
      have h1 := a.2
      have h2 : T * (m₀ + 1) ≤ T * b := Nat.mul_le_mul_left _ hm
      rw [Nat.mul_succ, mul_comm T b] at h2
      simp only [Fin.val_castLE] at hval
      omega

/-- The entropy of the synthetic channel at `(stream m, time s)`. -/
theorem child_entropy_stream (R : ReliabilityLabels K)
    {G : Fin (b * T + L) → Fin (b * T + L) → ZMod 2}
    (hG : Function.LeftInverse (kernelWord (KT L B T)) (kernelWord G)) (m : Fin b) (s : Fin T) :
    (R.channel.child G (I b T L (Sum.inl (m, s)))).entropy =
      J L B T R m.val (s.val + 1) - J L B T R m.val s.val := by
  rw [ReliabilityLabels.child_entropy_eq_prefix_increment R G (KT L B T) hG,
    labelPrefixEntropy_KT R (m₀ := m.val) (s₀ := s.val + 1) s.2 m.2 _
      (by rw [Nat.succ_eq_add_one, I_inl_val]; omega),
    labelPrefixEntropy_KT R (m₀ := m.val) (s₀ := s.val) s.2.le m.2 _
      (by rw [I_inl_val]; omega)]

/-! ### The `ℓ¹` profile bound -/

/-- A nondecreasing sequence with prefix sums at least `k z - e` and total
`N z + d - e` is within `d + e` of the constant `z` in `ℓ¹`. -/
theorem l1_of_monotone (v : ℕ → ℝ) (N : ℕ) (z d e : ℝ)
    (hmono : ∀ s, s + 1 < N → v s ≤ v (s + 1))
    (hpre : ∀ k ≤ N, (k : ℝ) * z - e ≤ ∑ s ∈ Finset.range k, v s)
    (htot : ∑ s ∈ Finset.range N, v s = N * z + d - e) :
    ∑ s ∈ Finset.range N, |v s - z| ≤ d + e := by
  have hneg : ∀ k ≤ N, ∑ s ∈ Finset.range k, max (z - v s) 0 ≤ e := by
    intro k
    induction k with
    | zero => intro _; have := hpre 0 (Nat.zero_le _); simp at this ⊢; linarith
    | succ k ih =>
      intro hk
      rcases le_or_gt z (v k) with h | h
      · rw [Finset.sum_range_succ, max_eq_right (by linarith), add_zero]
        exact ih (by omega)
      · have hle : ∀ j, ∀ s, s + j = k → v s ≤ v k := by
          intro j
          induction j with
          | zero => intro s hs; rw [show s = k by omega]
          | succ j ihj => intro s hs; exact (hmono s (by omega)).trans (ihj (s + 1) (by omega))
        have h1 : ∑ s ∈ Finset.range (k + 1), max (z - v s) 0 =
            ∑ s ∈ Finset.range (k + 1), (z - v s) := by
          refine Finset.sum_congr rfl fun s hs => max_eq_left ?_
          have := hle (k - s) s (by have := Finset.mem_range.1 hs; omega)
          linarith
        have h2 := hpre (k + 1) hk
        rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith
  have h1 : ∀ s, |v s - z| = (v s - z) + 2 * max (z - v s) 0 := by
    intro s
    rcases le_total z (v s) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, htot, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  linarith [hneg N le_rfl]

/-- `D_G(W) = d_T + e_T` with `d_T = r T - F_r(T)` and `e_T = b x T - F_{r+1}(T)`. -/
noncomputable def DG (L : ℕ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (T : ℕ)
    (R : ReliabilityLabels K) (r : ℕ) : ℝ :=
  (r * T - F L B T R r T) + (b * R.channel.entropy * T - F L B T R (r + 1) T)

theorem F_zero_stream (R : ReliabilityLabels K) (s : ℕ) : F L B T R 0 s = 0 := by
  unfold F
  rw [← Hc_const (n := b * T + L) R (0 : Fin 1)]
  exact Hc_congr R fun z z' => by simp [blk_eq_iff]

theorem F_le_bits (R : ReliabilityLabels K) {k : ℕ} (hk : k ≤ b) (j : ℕ) {s : ℕ} (h : s + j ≤ T) :
    F L B T R k (s + j) ≤ k * j + F L B T R k s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := F_succ_le_bits (L := L) (B := B) (T := T) R hk (s := s + j) (by omega)
    have h2 := ih (by omega)
    push_cast
    rw [← add_assoc]
    linarith

theorem F_le_column (R : ReliabilityLabels K) {k : ℕ} (j : ℕ) {s : ℕ} (h : s + j ≤ T) :
    F L B T R k (s + j) ≤ b * R.channel.entropy * j + F L B T R k s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := F_succ_le_column (L := L) (B := B) (T := T) R (k := k) (s := s + j) (by omega)
    have h2 := ih (by omega)
    push_cast
    rw [← add_assoc]
    linarith

/-- The ideal profile value of stream `m`. -/
noncomputable def idealStream (r : ℕ) (z : ℝ) (m : ℕ) : ℝ :=
  if m < r then 1 else if m = r then z else 0

theorem sum_J (R : ReliabilityLabels K) (m k : ℕ) :
    ∑ s ∈ Finset.range k, (J L B T R m (s + 1) - J L B T R m s) =
      J L B T R m k - F L B T R m T := by
  rw [Finset.sum_range_sub, J_zero]

/-- **Lemma 5(3).** Prefix sums of the fractional stream:
`Σ_{s ≤ k} v_s ≥ k z - e_T` for every `0 ≤ k ≤ T`. -/
theorem stream_prefix_ge (R : ReliabilityLabels K) {r : ℕ} (hr : r < b) {z : ℝ}
    (hx : b * R.channel.entropy = r + z) {k : ℕ} (hk : k ≤ T) :
    (k : ℝ) * z - (b * R.channel.entropy * T - F L B T R (r + 1) T) ≤
      ∑ s ∈ Finset.range k, (J L B T R r (s + 1) - J L B T R r s) := by
  rw [sum_J]
  have h1 := J_ge (L := L) (B := B) (T := T) R (r := r) hk
  have h2 := F_le_bits (L := L) (B := B) (T := T) R hr.le k (s := T - k) (by omega)
  rw [Nat.sub_add_cancel hk] at h2
  have h3 := F_le_column (L := L) (B := B) (T := T) R (k := r + 1) (T - k) (s := k) (by omega)
  rw [Nat.add_sub_cancel' hk, Nat.cast_sub hk, hx] at h3
  rw [hx]
  linarith

/-- **Lemma 5(4), eq. (2D-profile).** The stream entropies are within
`2 D_G(W)` of the ideal profile in `ℓ¹`. -/
theorem stream_profile (R : ReliabilityLabels K) {r : ℕ} (hr : r < b) {z : ℝ}
    (hx : b * R.channel.entropy = r + z) :
    ∑ m ∈ Finset.range b, ∑ s ∈ Finset.range T,
      |J L B T R m (s + 1) - J L B T R m s - idealStream r z m| ≤ 2 * DG L B T R r := by
  set d := (r : ℝ) * T - F L B T R r T with hd
  set e := b * R.channel.entropy * T - F L B T R (r + 1) T with he
  -- the fractional stream
  have hmid : ∑ s ∈ Finset.range T, |J L B T R r (s + 1) - J L B T R r s - z| ≤ d + e := by
    refine l1_of_monotone (fun s => J L B T R r (s + 1) - J L B T R r s) T z d e
      (fun s hs => stream_monotone R hr hs) ?_ ?_
    · exact fun k hk => stream_prefix_ge R hr hx hk
    · rw [sum_J, J_full, hd, he, hx]; ring
  -- each increment is an entropy of a synthetic bit, hence in `[0, 1]`
  have hinc : ∀ m < b, ∀ s < T, 0 ≤ J L B T R m (s + 1) - J L B T R m s ∧
      J L B T R m (s + 1) - J L B T R m s ≤ 1 := by
    intro m hm s hs
    constructor
    · exact sub_nonneg.2 (Hc_blk_mono R fun m' q h => by omega)
    · rw [J_succ R hm hs]
      have h := Hc_bits_le R (fun z (_ : Fin 1) => V L B ⟨m, hm⟩ (⟨s, hs⟩ : Fin T) z)
        (blk L B fun (m' : Fin b) (q : Fin T) => m'.val < m ∨ (m'.val = m ∧ q.val < s))
      have h2 : Hc R (fun z => ((fun (_ : Fin 1) => V L B ⟨m, hm⟩ (⟨s, hs⟩ : Fin T) z),
          blk L B (fun (m' : Fin b) (q : Fin T) => m'.val < m ∨ (m'.val = m ∧ q.val < s)) z)) =
          Hc R (fun z => (V L B ⟨m, hm⟩ (⟨s, hs⟩ : Fin T) z,
            blk L B (fun (m' : Fin b) (q : Fin T) => m'.val < m ∨ (m'.val = m ∧ q.val < s)) z)) :=
        Hc_congr R fun z z' => by simp [funext_iff]
      rw [h2] at h
      simp only [Fintype.card_fin, Nat.cast_one] at h
      unfold J
      linarith
  have hstream : ∀ m < b, ∑ s ∈ Finset.range T,
      |J L B T R m (s + 1) - J L B T R m s - idealStream r z m| ≤
      if m < r then T - (F L B T R (m + 1) T - F L B T R m T)
      else if m = r then d + e else F L B T R (m + 1) T - F L B T R m T := by
    intro m hm
    unfold idealStream
    split_ifs with h1 h2
    · refine le_of_eq ?_
      have : ∀ s ∈ Finset.range T, |J L B T R m (s + 1) - J L B T R m s - 1| =
          1 - (J L B T R m (s + 1) - J L B T R m s) := fun s hs => by
        rw [abs_of_nonpos (by linarith [(hinc m hm s (Finset.mem_range.1 hs)).2])]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_J, J_full]
      simp
    · subst h2; exact hmid
    · refine le_of_eq ?_
      have : ∀ s ∈ Finset.range T, |J L B T R m (s + 1) - J L B T R m s - 0| =
          J L B T R m (s + 1) - J L B T R m s := fun s hs => by
        rw [sub_zero, abs_of_nonneg (hinc m hm s (Finset.mem_range.1 hs)).1]
      rw [Finset.sum_congr rfl this, sum_J, J_full]
  have hsum : ∀ N, ∑ m ∈ Finset.range N,
      (if m < r then T - (F L B T R (m + 1) T - F L B T R m T)
        else if m = r then d + e else F L B T R (m + 1) T - F L B T R m T) =
      if N ≤ r then (N : ℝ) * T - F L B T R N T
        else d + (d + e) + (F L B T R N T - F L B T R (r + 1) T) := by
    intro N
    induction N with
    | zero => simp [F_zero_stream]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rcases lt_trichotomy N r with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_left (by omega : N + 1 ≤ r)]
        push_cast; ring
      · subst h
        rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
          ite_eq_right (by omega), hd]
        ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        ring
  have hb := F_le_column (L := L) (B := B) (T := T) R (k := b) T (s := 0) (by omega)
  rw [zero_add, F_zero_time, add_zero] at hb
  refine (Finset.sum_le_sum fun m hm => hstream m (Finset.mem_range.1 hm)).trans ?_
  rw [hsum b, ite_eq_right (by omega)]
  unfold DG
  rw [← hd, ← he]
  rw [he]
  linarith

/-- The ideal value at each kernel position: the stream profile, then `0`. -/
noncomputable def ideal (b T L r : ℕ) (z : ℝ) (a : Fin (b * T + L)) : ℝ :=
  match (I b T L).symm a with
  | Sum.inl x => idealStream r z x.1.val
  | Sum.inr _ => 0

/-- **One-level profile bound for the kernel**, trailing positions included. -/
theorem profile_bound (R : ReliabilityLabels K)
    {G : Fin (b * T + L) → Fin (b * T + L) → ZMod 2}
    (hG : Function.LeftInverse (kernelWord (KT L B T)) (kernelWord G))
    {r : ℕ} (hr : r < b) {z : ℝ} (hx : b * R.channel.entropy = r + z) :
    ∑ a, |(R.channel.child G a).entropy - ideal b T L r z a| ≤ 2 * DG L B T R r + L := by
  rw [← (I b T L).sum_comp, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (stream_profile (L := L) (B := B) (T := T) R hr hx)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [child_entropy_stream R hG]
    simp [ideal]
  · calc ∑ t : Fin L, |(R.channel.child G (I b T L (Sum.inr t))).entropy -
          ideal b T L r z (I b T L (Sum.inr t))| ≤ ∑ _t : Fin L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have h := FiniteBMS.entropy_mem_Icc (R.channel.child G (I b T L (Sum.inr t)))
          simp only [ideal, Equiv.symm_apply_apply, sub_zero]
          rw [abs_of_nonneg h.1]; exact h.2
      _ = L := by simp

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
