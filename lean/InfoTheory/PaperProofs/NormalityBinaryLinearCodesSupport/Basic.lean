import InfoTheory.PaperProofs.NormalityHalfFlip

/-!
# Normality of binary linear codes: basic tools

Weight identities on `𝔽₂ⁿ`, the repeated-coordinate class of a coordinate, and the *norm witness
lemma*: an unacceptable coordinate `i` that is constant on a block `T` has a witness `x` that
vanishes on `T`, has `wt(x) + |T| ≤ R`, is at distance `≥ wt(x)` from every codeword of
`C₀⁽ⁱ⁾` and satisfies `wt(x) + d(x, c) ≥ 2R + 2` for every codeword `c ∈ C₁⁽ⁱ⁾`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-! ### Weights -/

theorem hd_comm (x y : Fin n → ZMod 2) : hammingDistVec x y = hammingDistVec y x :=
  InfoTheory.Known.Certificates.NormalityBinaryLinearCodes.dist_comm x y

/-- `[a ≠ 0]` as a natural number. -/
def nz (a : ZMod 2) : ℕ := if a = 0 then 0 else 1

theorem weight_eq_sum (x : Fin n → ZMod 2) : weight x = ∑ k, nz (x k) := by
  unfold weight nz
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : x k = 0 <;> simp [h]

theorem dist_eq_sum (x y : Fin n → ZMod 2) : hammingDistVec x y = ∑ k, nz (x k + y k) := by
  unfold hammingDistVec nz
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize x k = a
  generalize y k = b
  revert a b; decide

theorem dist_eq_weight (x y : Fin n → ZMod 2) : hammingDistVec x y = weight (x + y) := by
  rw [dist_eq_sum, weight_eq_sum]; rfl

/-- Size of the common support. -/
def ov (x y : Fin n → ZMod 2) : ℕ := ∑ k, nz (x k) * nz (y k)

theorem weight_add_add_ov (x y : Fin n → ZMod 2) :
    weight (x + y) + 2 * ov x y = weight x + weight y := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, ov, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  generalize x k = a
  generalize y k = b
  revert a b; decide

theorem ov_le_left (x y : Fin n → ZMod 2) : ov x y ≤ weight x := by
  rw [ov, weight_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  generalize x k = a
  generalize y k = b
  revert a b; decide

theorem ov_le_right (x y : Fin n → ZMod 2) : ov x y ≤ weight y := by
  rw [ov, weight_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  generalize x k = a
  generalize y k = b
  revert a b; decide

theorem weight_add_le (x y : Fin n → ZMod 2) : weight (x + y) ≤ weight x + weight y := by
  have := weight_add_add_ov x y; omega

theorem weight_le_add (x y : Fin n → ZMod 2) : weight x ≤ weight (x + y) + weight y := by
  have := weight_add_le (x + y) y
  rwa [add_add_cancel] at this

theorem ov_pos {x y : Fin n → ZMod 2} {k : Fin n} (hx : x k ≠ 0) (hy : y k ≠ 0) : 0 < ov x y := by
  rw [ov]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ _, ?_⟩
  show 0 < nz (x k) * nz (y k)
  rw [nz, nz, if_neg hx, if_neg hy]; decide

/-- If `wt(x) ≤ ov(x, y)` then the support of `x` is contained in that of `y`. -/
theorem supp_sub_of_ov {x y : Fin n → ZMod 2} (h : weight x ≤ ov x y) {k : Fin n}
    (hk : x k ≠ 0) : y k ≠ 0 := by
  intro hyk
  rw [ov, weight_eq_sum] at h
  have hle : ∀ j ∈ Finset.univ, nz (x j) * nz (y j) ≤ nz (x j) := fun j _ => by
    generalize x j = a; generalize y j = b; revert a b; decide
  have hlt : nz (x k) * nz (y k) < nz (x k) := by simp [nz, hk, hyk]
  have := Finset.sum_lt_sum hle ⟨k, Finset.mem_univ _, hlt⟩
  omega

theorem weight_eq_zero_iff {x : Fin n → ZMod 2} : weight x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    by_contra hk
    have : 0 < (Finset.univ.filter fun j => x j ≠ 0).card := Finset.card_pos.2 ⟨k, by simpa using hk⟩
    unfold weight at h; omega
  · rintro rfl; simp [weight]

theorem weight_pos_of_ne {x : Fin n → ZMod 2} {k : Fin n} (hk : x k ≠ 0) : 0 < weight x :=
  Nat.pos_of_ne_zero fun h => hk (by rw [weight_eq_zero_iff.1 h]; rfl)

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem vec_add_self (x : Fin n → ZMod 2) : x + x = 0 := by
  funext k; exact zmod2_add_self _

theorem dist_add_cancel_left (x y z : Fin n → ZMod 2) :
    hammingDistVec (x + y) (x + z) = hammingDistVec y z := by
  rw [dist_eq_weight, dist_eq_weight]
  congr 1
  funext k; simp only [Pi.add_apply]
  generalize x k = a; generalize y k = b; generalize z k = c
  revert a b c; decide

theorem z2_a (p q r : ZMod 2) : p + q = p + r + (q + r) := by revert p q r; decide

theorem z2_b (p q r s : ZMod 2) : p + q + s = p + (q + r) + (s + r) := by revert p q r s; decide

theorem z2_c (p q r s : ZMod 2) : p + q + (q + r + s) = p + (s + r) := by revert p q r s; decide

theorem z2_d (p q r s : ZMod 2) : p + s + (q + r + s) = r + p + q := by revert p q r s; decide

theorem z2_e (p q r : ZMod 2) : p + r + (q + r) = p + q := by revert p q r; decide

theorem mem_of_eq' {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {x y : Fin n → ZMod 2}
    (hx : x ∈ C) (h : x = y) : y ∈ C := h ▸ hx

theorem dist_add_shift (u a b : Fin n → ZMod 2) :
    hammingDistVec (u + a) b = hammingDistVec u (a + b) := by
  rw [dist_eq_weight, dist_eq_weight, add_assoc]

/-- Indicator of a single coordinate. -/
theorem ind_singleton_apply (j k : Fin n) : ind {j} k = if k = j then 1 else 0 := by
  simp [ind]

theorem weight_ind_singleton (j : Fin n) : weight (ind {j} : Fin n → ZMod 2) = 1 := by
  rw [weight_ind]; simp

/-! ### The repeated-coordinate class -/

/-- `T_i = {k : c_k = c_i for all c ∈ C}`. -/
noncomputable def repClass (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun k => ∀ c ∈ C, c k = c i

theorem mem_repClass {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i k : Fin n} :
    k ∈ repClass C i ↔ ∀ c ∈ C, c k = c i := by
  classical
  unfold repClass; simp

theorem self_mem_repClass (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    i ∈ repClass C i := mem_repClass.2 fun _ _ => rfl

theorem repClass_const (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    ∀ c ∈ C, ∀ k ∈ repClass C i, c k = c i := fun c hc _ hk => mem_repClass.1 hk c hc

/-! ### The local minimum weight -/

/-- `w_i`: the least weight of a codeword with a one at `i` (`0` if there is none). -/
noncomputable def localMinWeight (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) : ℕ :=
  sInf {w | ∃ c ∈ C, c i = 1 ∧ weight c = w}

theorem localMinWeight_spec {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (h : ∃ c ∈ C, c i = 1) :
    (∃ c ∈ C, c i = 1 ∧ weight c = localMinWeight C i) ∧
      ∀ c ∈ C, c i = 1 → localMinWeight C i ≤ weight c := by
  obtain ⟨c, hc, hci⟩ := h
  have hne : {w | ∃ c ∈ C, c i = 1 ∧ weight c = w}.Nonempty := ⟨_, c, hc, hci, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun c' hc' hci' => Nat.sInf_le ⟨c', hc', hci', rfl⟩⟩

/-! ### Witnesses for unacceptable coordinates -/

theorem exists_bad_word {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} {m : ℕ}
    (h : ¬ normAt C i ≤ m) :
    ∃ x, ∀ c₀ ∈ C, c₀ i = 0 → ∀ c₁ ∈ C, c₁ i = 1 →
      m + 1 ≤ hammingDistVec x c₀ + hammingDistVec x c₁ := by
  rw [normAt_le_iff] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun c₀ h₀ h₀i c₁ h₁ h₁i => hx c₀ h₀ h₀i c₁ h₁ h₁i⟩

theorem not_normAt_le_iff {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} :
    ¬ normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1 ↔
      ¬ normAt C i ≤ ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := by
  have hcast : 2 * (coveringRadius C : ℕ∞) + 1 = ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := by
    push_cast; rfl
  rw [hcast]

theorem outDist_add_eq (T : Finset (Fin n)) (x g c : Fin n → ZMod 2) :
    outDist T (x + g) c = outDist T x (g + c) := by
  unfold outDist
  congr 1
  apply Finset.filter_congr
  intro k _
  simp only [Pi.add_apply]
  generalize x k = a; generalize g k = b; generalize c k = d
  revert a b d; decide

theorem inDist_rewrite_empty_zero (T : Finset (Fin n)) (x : Fin n → ZMod 2) :
    inDist T (rewrite T ∅ x) 0 = 0 := by
  rw [inDist_rewrite_zero T ∅ (Finset.empty_subset T)]; rfl

theorem inDist_rewrite_empty_one (T : Finset (Fin n)) (x : Fin n → ZMod 2) :
    inDist T (rewrite T ∅ x) 1 = T.card := by
  have := inDist_rewrite_one T ∅ (Finset.empty_subset T) x
  simpa using this

theorem rewrite_empty_on (T : Finset (Fin n)) (x : Fin n → ZMod 2) :
    ∀ k ∈ T, rewrite T ∅ x k = 0 := by
  intro k hk; simp [rewrite, hk]

/-- Translating a word by a codeword `g` and clearing it on `T`. -/
theorem translate_clear (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i) (x g : Fin n → ZMod 2) :
    weight (rewrite T ∅ (x + g)) = outDist T x g ∧
      ∀ c ∈ C, hammingDistVec (rewrite T ∅ (x + g)) c =
        outDist T x (g + c) + (if c i = 0 then 0 else T.card) := by
  have hT0 : ∀ k ∈ T, (0 : Fin n → ZMod 2) k = 0 := fun _ _ => rfl
  constructor
  · rw [weight_eq_dist_zero, hd_comm, dist_split T _ 0 0 hT0, inDist_rewrite_empty_zero,
      outDist_rewrite T ∅ (Finset.empty_subset T), outDist_add_eq, add_zero, add_zero]
  · intro c hc
    rcases zmod2_cases (c i) with hci | hci
    · rw [dist_split T _ c 0 (fun k hk => (hT c hc k hk).trans hci),
        inDist_rewrite_empty_zero, outDist_rewrite T ∅ (Finset.empty_subset T), outDist_add_eq]
      simp [hci]
    · rw [dist_split T _ c 1 (fun k hk => (hT c hc k hk).trans hci),
        inDist_rewrite_empty_one, outDist_rewrite T ∅ (Finset.empty_subset T), outDist_add_eq]
      simp [hci]

/-- **Norm witness lemma.**  If coordinate `i` is constant on a block `T` and unacceptable, there
    is a word `x` vanishing on `T` with `wt(x) + |T| ≤ R`, `d(x, c) ≥ wt(x)` for `c ∈ C₀⁽ⁱ⁾`, and
    `wt(x) + d(x, c) ≥ 2R + 2` for `c ∈ C₁⁽ⁱ⁾`. -/
theorem exists_witness (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1)
    (hN : ¬ normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1) :
    ∃ x : Fin n → ZMod 2, (∀ k ∈ T, x k = 0) ∧ weight x + T.card ≤ coveringRadius C ∧
      (∀ c ∈ C, c i = 0 → weight x ≤ hammingDistVec x c) ∧
      (∀ c ∈ C, c i = 1 → 2 * coveringRadius C + 2 ≤ weight x + hammingDistVec x c) := by
  classical
  rw [not_normAt_le_iff] at hN
  obtain ⟨xf, hxf⟩ := exists_bad_word hN
  set R := coveringRadius C
  set t := T.card
  set S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 0
  set S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 1
  have hS₀ : S₀.Nonempty := ⟨0, by simp [S₀, C.zero_mem]⟩
  have hS₁ : S₁.Nonempty := ⟨w, by simp [S₁, hwC, hw]⟩
  obtain ⟨c₀, hc₀S, hc₀min⟩ := Finset.exists_min_image S₀ (outDist T xf) hS₀
  obtain ⟨c₁, hc₁S, hc₁min⟩ := Finset.exists_min_image S₁ (outDist T xf) hS₁
  simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀S hc₁S hc₀min hc₁min
  set A := outDist T xf c₀
  set B := outDist T xf c₁
  have hblock : ∀ c ∈ C, ∀ a : ZMod 2, c i = a → ∀ k ∈ T, c k = a := fun c hc a ha k hk =>
    (hT c hc k hk).trans ha
  have hd₀ := dist_split T xf c₀ 0 (hblock c₀ hc₀S.1 0 hc₀S.2)
  have hd₁ := dist_split T xf c₁ 1 (hblock c₁ hc₁S.1 1 hc₁S.2)
  have hsum : hammingDistVec xf c₀ + hammingDistVec xf c₁ = A + B + t := by
    rw [hd₀, hd₁]; have := inDist_add T xf; omega
  have hbig := hxf c₀ hc₀S.1 hc₀S.2 c₁ hc₁S.1 hc₁S.2
  have hcov : ∀ s ≤ t, A + s ≤ R ∨ B + t ≤ R + s := by
    intro s hs
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hs
    obtain ⟨c, hcC, hc⟩ := coveringRadius_mem C (rewrite T U xf)
    rcases zmod2_cases (c i) with hci | hci
    · left
      have := dist_split T (rewrite T U xf) c 0 (hblock c hcC 0 hci)
      rw [outDist_rewrite T U hUT, inDist_rewrite_zero T U hUT, hUcard] at this
      have := hc₀min c ⟨hcC, hci⟩
      omega
    · right
      have := dist_split T (rewrite T U xf) c 1 (hblock c hcC 1 hci)
      rw [outDist_rewrite T U hUT] at this
      have h1 := inDist_rewrite_one T U hUT xf
      have := hc₁min c ⟨hcC, hci⟩
      omega
  have hcase : A + t ≤ R ∨ B + t ≤ R := by
    by_contra hcon
    push Not at hcon
    by_cases hAR : A ≤ R
    · rcases hcov (R - A + 1) (by omega) with h | h <;> omega
    · rcases hcov 0 (by omega) with h | h <;> omega
  rcases hcase with hA | hB
  · obtain ⟨hwt, hdist⟩ := translate_clear C i T hT xf c₀
    refine ⟨rewrite T ∅ (xf + c₀), rewrite_empty_on T _, by rw [hwt]; exact hA, ?_, ?_⟩
    · intro c hc hci
      rw [hwt, hdist c hc, if_pos hci]
      have := hc₀min (c₀ + c) ⟨C.add_mem hc₀S.1 hc, by simp [hc₀S.2, hci]⟩
      omega
    · intro c hc hci
      rw [hwt, hdist c hc, if_neg (by rw [hci]; decide)]
      have := hc₁min (c₀ + c) ⟨C.add_mem hc₀S.1 hc, by simp [hc₀S.2, hci]⟩
      omega
  · obtain ⟨hwt, hdist⟩ := translate_clear C i T hT xf c₁
    refine ⟨rewrite T ∅ (xf + c₁), rewrite_empty_on T _, by rw [hwt]; exact hB, ?_, ?_⟩
    · intro c hc hci
      rw [hwt, hdist c hc, if_pos hci]
      have := hc₁min (c₁ + c) ⟨C.add_mem hc₁S.1 hc, by simp [hc₁S.2, hci]⟩
      omega
    · intro c hc hci
      rw [hwt, hdist c hc, if_neg (by rw [hci]; decide)]
      have := hc₀min (c₁ + c) ⟨C.add_mem hc₁S.1 hc, by
        rw [Pi.add_apply, hc₁S.2, hci]; decide⟩
      omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
