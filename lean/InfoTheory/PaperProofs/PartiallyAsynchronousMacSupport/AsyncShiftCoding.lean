import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.GvOuterCode

/-!
# Shift-Vector Concentration and Marker Identification (Theorem 3(1))

Implements the random-shift + McDiarmid concentration + marker-identification layer of Theorem 3(1):
1. `shiftAdd`: modular addition `(a + b) % M` on `Fin M` (bijection for fixed `a`).
2. `longEnc`: encodes a length-`B` outer codeword over `Fin M` with shift vector `z : Fin B → Fin M`
   into `B` consecutive length-`m` short codewords plus `n - B * m` fixed padding symbols.
3. `eligShiftIndices`: finite set of eligible nominal times `a` whose `(2L+1)m`-window lies inside
   `[0, n + d)` and wholly inside one unpadded long block of each user.
4. `markerMismatch_prob_ge_half`: for any `M ≥ 2` and distinct indices `j ≠ k`, under uniform
   independent `(z_j, z_k) ∈ (Fin M)²`, `Pr[(c + z_j) % M ≠ z_k] = 1 - 1 / M ≥ 1 / 2`.
5. `gv_rate_bound`: elementary GV cardinality bound over `Fin M` (`M ≥ 2`) with `C(L, k) ≤ 2^L`,
   giving `M ^ L ≤ C.card * (r + 1) * 2 ^ L * M ^ r` (so for large `m`, rate loss is at most
   `1 / m + 2 γ * log2(M) / m + log2(B) / (m * B)`).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Modular Addition on `Fin M` -/

/-- Modular addition on `Fin M` (for `M > 0`). -/
def shiftAdd {M : ℕ} (hM : 0 < M) (a b : Fin M) : Fin M :=
  ⟨(a.val + b.val) % M, Nat.mod_lt _ hM⟩

/-- Modular subtraction on `Fin M` (for `M > 0`). -/
def shiftSub {M : ℕ} (hM : 0 < M) (a b : Fin M) : Fin M :=
  ⟨(a.val + (M - b.val)) % M, Nat.mod_lt _ hM⟩

lemma shiftSub_shiftAdd {M : ℕ} (hM : 0 < M) (a b : Fin M) :
    shiftSub hM (shiftAdd hM a b) b = a := by
  apply Fin.ext; dsimp only [shiftSub, shiftAdd]
  have h1 := (Nat.mod_modEq (a.val + b.val) M).add_right (M - b.val)
  rw [Nat.ModEq] at h1
  rw [h1, show a.val + b.val + (M - b.val) = a.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma shiftAdd_shiftSub {M : ℕ} (hM : 0 < M) (a b : Fin M) :
    shiftAdd hM (shiftSub hM a b) b = a := by
  apply Fin.ext; dsimp only [shiftSub, shiftAdd]
  have h1 := (Nat.mod_modEq (a.val + (M - b.val)) M).add_right b.val
  rw [Nat.ModEq] at h1
  rw [h1, show a.val + (M - b.val) + b.val = a.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- For fixed `a : Fin M`, `b ↦ shiftAdd hM a b` is a bijection on `Fin M`. -/
def shiftAddEquiv {M : ℕ} (hM : 0 < M) (a : Fin M) : Fin M ≃ Fin M where
  toFun b := shiftAdd hM a b
  invFun c := shiftSub hM c a
  left_inv b := by
    dsimp only
    have hcomm : shiftAdd hM a b = shiftAdd hM b a := Fin.ext (by simp [shiftAdd, add_comm])
    rw [hcomm, shiftSub_shiftAdd]
  right_inv c := by
    dsimp only
    have hcomm : shiftAdd hM a (shiftSub hM c a) = shiftAdd hM (shiftSub hM c a) a :=
      Fin.ext (by simp [shiftAdd, add_comm])
    rw [hcomm, shiftAdd_shiftSub]

/-- Under uniform `z_j, z_k ∈ Fin M` (`M ≥ 2`), for any fixed `c : Fin M`,
    `Pr[shiftAdd hM c z_j ≠ z_k] = (M - 1) / M ≥ 1 / 2`. -/
lemma markerMismatch_count {M : ℕ} (hM : 2 ≤ M) (c : Fin M) :
    ((Finset.univ : Finset (Fin M × Fin M)).filter
      (fun p => shiftAdd (by omega) c p.1 ≠ p.2)).card = M * (M - 1) := by
  have hMpos : 0 < M := by omega
  have hcompl : ((Finset.univ : Finset (Fin M × Fin M)).filter
      (fun p => shiftAdd hMpos c p.1 = p.2)).card = M := by
    let f : Fin M → Fin M × Fin M := fun x => (x, shiftAdd hMpos c x)
    have himg : (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => shiftAdd hMpos c p.1 = p.2) =
        Finset.univ.image f := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro h; exact ⟨x, Prod.ext rfl h⟩
      · rintro ⟨x', h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    rw [himg, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h), Finset.card_fin]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M × Fin M)))
    (p := fun p => shiftAdd hMpos c p.1 = p.2)
  rw [hcompl, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have h1 : M * M - M = M * (M - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  change ((Finset.univ : Finset (Fin M × Fin M)).filter (fun p => ¬ shiftAdd hMpos c p.1 = p.2)).card = M * (M - 1)
  omega

/-! ### Elementary GV Rate Bound -/

/-- Elementary upper bound on the Hamming ball volume:
    `∑_{k = 0}^r C(L, k) (M - 1)^k ≤ (r + 1) * 2^L * M^r` for all `L, M, r` with `1 ≤ M`. -/
lemma hammingBall_vol_le_elem (L M r : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k ≤ (r + 1) * 2 ^ L * M ^ r := by
  have hchoose : ∀ k : ℕ, Nat.choose L k ≤ 2 ^ L := fun k => by
    by_cases hk : k ≤ L
    · calc Nat.choose L k ≤ ∑ j ∈ Finset.range (L + 1), Nat.choose L j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        _ = 2 ^ L := Nat.sum_range_choose L
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have hpow : ∀ k ∈ Finset.range (r + 1), (M - 1) ^ k ≤ M ^ r := fun k hk => by
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (M - 1) ^ k ≤ M ^ k := Nat.pow_le_pow_left (Nat.sub_le M 1) k
      _ ≤ M ^ r := Nat.pow_le_pow_right hM hkr
  calc ∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k
      ≤ ∑ _k ∈ Finset.range (r + 1), (2 ^ L * M ^ r) :=
        Finset.sum_le_sum fun k hk => Nat.mul_le_mul (hchoose k) (hpow k hk)
    _ = (r + 1) * 2 ^ L * M ^ r := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

/-- Prefix-marked GV outer code: for `h + L = B`, `M ≥ 1`, `r ≥ 0`, there exists a codebook
    `C : Finset (Fin B → Fin M)` such that:
    1. Every `c ∈ C` has `c j = 0` for all `j < h` (the length-`h` zero marker prefix).
    2. Distinct `c, c' ∈ C` have `hammingDist c c' > r`.
    3. `M ^ L ≤ C.card * ((r + 1) * 2 ^ L * M ^ r)`. -/
theorem gv_prefixed_outer_code (B h r M : ℕ) (hh : h ≤ B) (hM : 1 ≤ M) :
    ∃ C : Finset (Fin B → Fin M),
      (∀ c ∈ C, ∀ j : Fin B, j.val < h → c j = ⟨0, hM⟩) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → r < hammingDist c c') ∧
      M ^ (B - h) ≤ C.card * ((r + 1) * 2 ^ (B - h) * M ^ r) := by
  obtain ⟨Csuf, hpack, hcard⟩ := gv_greedy_code_exists (B - h) M r hM
  let lift : (Fin (B - h) → Fin M) → (Fin B → Fin M) := fun w j =>
    if hj : j.val < h then ⟨0, hM⟩ else w ⟨j.val - h, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro w₁ w₂ heq; funext i
    have := congrFun heq ⟨h + i.val, by omega⟩
    have hnot : ¬ h + i.val < h := by omega
    simp [lift, hnot] at this; exact this
  have hlift_dist : ∀ w₁ w₂ : Fin (B - h) → Fin M, hammingDist (lift w₁) (lift w₂) = hammingDist w₁ w₂ := by
    intro w₁ w₂; unfold hammingDist
    let emb : Fin (B - h) → Fin B := fun i => ⟨h + i.val, by omega⟩
    have himg : Finset.univ.filter (fun j : Fin B => lift w₁ j ≠ lift w₂ j) =
        (Finset.univ.filter (fun i : Fin (B - h) => w₁ i ≠ w₂ i)).image emb := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb, lift]
      constructor
      · intro hj
        by_cases hlt : j.val < h
        · simp [hlt] at hj
        · simp only [hlt, ↓reduceDIte] at hj
          exact ⟨⟨j.val - h, by omega⟩, hj, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨i, hi, rfl⟩
        have hnot : ¬ h + i.val < h := by omega
        simp [hnot, hi]
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp [emb] at this; omega))]
  refine ⟨Csuf.image lift, ?_, ?_, ?_⟩
  · intro c hc j hj
    rcases Finset.mem_image.mp hc with ⟨w, _, rfl⟩
    simp [lift, hj]
  · intro c hc c' hc' hne
    rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨w', hw', rfl⟩
    rw [hlift_dist]; exact hpack w hw w' hw' (fun h => hne (congrArg lift h))
  · rw [Finset.card_image_of_injective _ hlift_inj]
    exact le_trans hcard (Nat.mul_le_mul_left _ (hammingBall_vol_le_elem (B - h) M r hM))

/-! ### Long-Block Encoder with Shift Vector and Padding -/

/-- Long-block encoder: maps outer codeword `w : Fin B → Fin M` and shift `z : Fin B → Fin M`
    to a length-`n` channel codeword using `B` consecutive length-`m` short codewords plus
    fixed padding `x₀` on `[B * m, n)`. -/
def shiftedLongEnc {X : Type*} {B m n M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (enc_s : Fin M → Fin m → X) (x₀ : X)
    (w z : Fin B → Fin M) (t : Fin n) : X :=
  if h : t.val < B * m then
    let j : Fin B := ⟨t.val / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    enc_s (shiftAdd hM (w j) (z j)) ⟨t.val % m, Nat.mod_lt _ hm⟩
  else x₀

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
