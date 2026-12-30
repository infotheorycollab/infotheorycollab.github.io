import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.LinialMarkers

/-!
# Marker Recovery via Gap-Difference Moments

Formalizes Lemma 6 (`lem:marker-recovery`):
- Prime `F ∈ [1300b, 2600b]` (`markerRecoveryPrime`).
- Marker-recovery check `Φ_M(x) = (w(x) mod 21, V(x) mod (350n + 1), (∑ j^k g_j(x) mod F)_{0 ≤ k < 309})`.
- `marker_recovery`: if `x, z ∈ Σ_q^n` share `y ∈ D_s(x) ∩ D_s(z)` (`1 ≤ s ≤ b`) and
  `Φ_M(x) = Φ_M(z)`, then `M(x) = M(z)`.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators Classical

section PackingAndVandermonde

/-- Any `d`-separated finite set `S ⊆ ℕ` (`d ≥ 1`) satisfies
    `#(S ∩ [lo, hi)) * d ≤ (hi - lo) + (d - 1)`. -/
lemma card_separated_inter_Ico {S : Finset ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ Int.natAbs ((a : ℤ) - b))
    (lo hi : ℕ) :
    (S.filter (fun i => lo ≤ i ∧ i < hi)).card * d ≤ (hi - lo) + (d - 1) := by
  let T := S.filter (fun i => lo ≤ i ∧ i < hi)
  let L := T.sort (· ≤ ·)
  have hlen : L.length = T.card := Finset.length_sort _
  have hsorted : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
    have h2 : L.Nodup := Finset.sort_nodup T (· ≤ ·)
    exact h1.imp_of_mem (by
      intro a b _ _ hle
      exact hle) |> fun _ => by
      -- Combine `Pairwise (· ≤ ·)` and `Nodup` into `Pairwise (· < ·)`
      clear h1 h2
      have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
      have hnd : L.Nodup := Finset.sort_nodup T (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hpw ⊢
      intro i j hi' hj' hij
      have hle := hpw i j hi' hj' hij
      have hne : L[i] ≠ L[j] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      omega
  by_cases h0 : L.length = 0
  · rw [← hlen, h0, Nat.zero_mul]; exact Nat.zero_le _
  · have hpos : 0 < L.length := by omega
    -- Show by induction on `k < L.length` that `L[0] + k * d ≤ L[k]`
    have hstep : ∀ k (hk : k < L.length), L[0]'hpos + k * d ≤ L[k]'hk := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk_prev := ih (by omega)
        have hlt : L[k]'(by omega) < L[k + 1]'hk := by
          rw [List.pairwise_iff_getElem] at hsorted
          exact hsorted k (k + 1) (by omega) hk (by omega)
        have hk_lt : k < L.length := by omega
        have hm1 : L[k]'hk_lt ∈ S :=
          (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_lt))).1
        have hm2 : L[k + 1]'hk ∈ S :=
          (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk))).1
        have hgap := hsep _ hm1 _ hm2 (by omega)
        have hadd : L[k]'hk_lt + d ≤ L[k + 1]'hk := by omega
        calc L[0]'hpos + (k + 1) * d = (L[0]'hpos + k * d) + d := by ring
          _ ≤ L[k]'hk_lt + d := Nat.add_le_add_right hk_prev d
          _ ≤ L[k + 1]'hk := hadd
    have hlast_lt : L.length - 1 < L.length := by omega
    have hlast := hstep (L.length - 1) hlast_lt
    have h0_mem : L[0]'hpos ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos)
    have hlast_mem : L[L.length - 1]'hlast_lt ∈ T :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast_lt)
    have hlo : lo ≤ L[0]'hpos := (Finset.mem_filter.mp h0_mem).2.1
    have hhi : L[L.length - 1]'(by omega) < hi := (Finset.mem_filter.mp hlast_mem).2.2
    rw [← hlen]
    have hmul : L.length * d = (L.length - 1) * d + d := by
      cases hL : L.length with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega

/-- Vandermonde uniqueness over `ZMod F` (`F` prime): if `δ : Fin w → ZMod F` is supported on
    a set `T` of size `≤ K` whose shifted indices `(j + 1) mod F` are pairwise distinct, and
    `∑ j, (j + 1)^k * δ j = 0` for all `k < K`, then `δ = 0`. -/
lemma vandermonde_zero_of_moments_zero {F w K : ℕ} (hF : F.Prime)
    (δ : Fin w → ZMod F) (T : Finset (Fin w))
    (hsupp : ∀ j, j ∉ T → δ j = 0)
    (hcard : T.card ≤ K)
    (hinj : ∀ j1 ∈ T, ∀ j2 ∈ T,
      ((j1.val + 1 : ℕ) : ZMod F) = ((j2.val + 1 : ℕ) : ZMod F) → j1 = j2)
    (hmom : ∀ k : Fin K, ∑ j : Fin w, (((j.val + 1 : ℕ) : ZMod F) ^ k.val) * δ j = 0) :
    ∀ j : Fin w, δ j = 0 := by
  haveI : Fact F.Prime := ⟨hF⟩
  let t := T.card
  let e : Fin t ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let v : Fin t → ZMod F := fun r => (((e r).1.val + 1 : ℕ) : ZMod F)
  let u : Fin t → ZMod F := fun r => δ (e r).1
  have hv_inj : Function.Injective v := by
    intro r1 r2 heq
    have h1 := hinj (e r1).1 (e r1).2 (e r2).1 (e r2).2 heq
    exact e.injective (Subtype.ext h1)
  have hmul : (Matrix.vandermonde v).transpose.mulVec u = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hsum_T : ∑ r : Fin t, v r ^ k.val * u r =
        ∑ j ∈ T, (((j.val + 1 : ℕ) : ZMod F) ^ k.val) * δ j := by
      rw [← Finset.sum_coe_sort T]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_T]
    have hsum_all : ∑ j ∈ T, (((j.val + 1 : ℕ) : ZMod F) ^ k.val) * δ j =
        ∑ j : Fin w, (((j.val + 1 : ℕ) : ZMod F) ^ k.val) * δ j := by
      refine Finset.sum_subset (Finset.subset_univ T) ?_
      intro j _ hj; rw [hsupp j hj, mul_zero]
    rw [hsum_all]
    exact hmom ⟨k.val, by omega⟩
  have hdet_ne : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun heq => (ne_of_gt hj) (hv_inj heq))
  have hu0 : u = 0 := by
    have hunit : IsUnit (Matrix.vandermonde v).transpose.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hinv := Matrix.nonsing_inv_mul _ hunit
    calc u = Matrix.mulVec 1 u := (Matrix.one_mulVec u).symm
      _ = Matrix.mulVec ((Matrix.vandermonde v).transpose⁻¹ * (Matrix.vandermonde v).transpose) u := by
          rw [hinv]
      _ = Matrix.mulVec (Matrix.vandermonde v).transpose⁻¹ (Matrix.mulVec (Matrix.vandermonde v).transpose u) := by
          rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (Matrix.vandermonde v).transpose⁻¹ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  intro j
  by_cases hj : j ∈ T
  · have h := congr_fun hu0 (e.symm ⟨j, hj⟩)
    simpa [u] using h
  · exact hsupp j hj

end PackingAndVandermonde

section MarkerCheckDefs

/-- Prime `F ∈ [1300b, 2600b]` for the marker-recovery check. -/
noncomputable def markerRecoveryPrime (b : ℕ) (hb : 1 ≤ b) : ℕ :=
  primeInInterval (1300 * b) (by omega)

lemma markerRecoveryPrime_spec {b : ℕ} (hb : 1 ≤ b) :
    (markerRecoveryPrime b hb).Prime ∧
    1300 * b ≤ markerRecoveryPrime b hb ∧
    markerRecoveryPrime b hb ≤ 2600 * b := by
  have h := primeInInterval_spec (k := 1300 * b) (by omega)
  exact ⟨h.1, h.2.1, by dsimp [markerRecoveryPrime]; linarith⟩

/-- Sorted list of marks of `x`. -/
noncomputable def sortedMarks {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) : List ℕ :=
  (markerSet hq hb x).sort (· ≤ ·)

/-- 1-indexed mark position `a_j(x)` (`a_0 = -1`). -/
noncomputable def markAt {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) (j : ℕ) : ℤ :=
  if j = 0 then -1 else ((sortedMarks hq hb x).getD (j - 1) 0 : ℤ)

/-- Marker gap `g_j(x) = a_j(x) - a_{j-1}(x)` for `1 ≤ j ≤ w(x)`. -/
noncomputable def markGap {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) (j : ℕ) : ℤ :=
  markAt hq hb x j - markAt hq hb x (j - 1)

/-- The marker-recovery check `Φ_M(x)`. -/
noncomputable def phiM {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) :
    ZMod 21 × ZMod (350 * n + 1) × (Fin 309 → ZMod (markerRecoveryPrime b hb)) :=
  let M := markerSet hq hb x
  let F := markerRecoveryPrime b hb
  ((M.card : ZMod 21),
   ((∑ i ∈ M, i : ℕ) : ZMod (350 * n + 1)),
   fun k => ∑ j ∈ Finset.range M.card,
     (((j + 1 : ℕ) : ZMod F) ^ k.val) * (markGap hq hb x (j + 1) : ZMod F))

end MarkerCheckDefs

section Lemma6

/-- Helper: integer congruence `a ≡ b [ZMOD Q]` with `|a - b| < Q` implies `a = b`. -/
private lemma eq_of_zmod_eq_abs_lt {Q : ℕ} {a b : ℤ} (hQ : 0 < Q)
    (hmod : (a : ZMod Q) = (b : ZMod Q)) (habs : |a - b| < (Q : ℤ)) : a = b := by
  have hdvd : (Q : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hmod
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; omega
  have habs_k : 1 ≤ |k| := Int.one_le_abs hk0
  have h1 : (Q : ℤ) ≤ |a - b| := by
    rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hQ : (0 : ℤ) < Q)]
    nlinarith
  omega

/-- Helper: for a `Finset ℕ` `S`, the number of elements strictly less than `a` in `S`
    equals the index of `a` in `S.sort (· ≤ ·)`. -/
lemma sorted_getElem_eq_iff {S : Finset ℕ} {idx : ℕ} (hidx : idx < (S.sort (· ≤ ·)).length) :
    (S.filter (· < (S.sort (· ≤ ·))[idx]'hidx)).card = idx := by
  let L := S.sort (· ≤ ·)
  have hidxL : idx < L.length := hidx
  have hpw : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have h2 : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    rw [List.pairwise_iff_getElem] at h1 ⊢
    intro i j hi hj hij
    have hle := h1 i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq => by
      have := (List.Nodup.getElem_inj_iff h2).mp heq; omega
    omega
  have hbij : S.filter (· < L[idx]'hidxL) =
      (Finset.range idx).attach.image (fun r => L[r.val]'(by have := Finset.mem_range.mp r.2; omega)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_range]
    constructor
    · rintro ⟨haS, halt⟩
      have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr haS
      rw [List.mem_iff_getElem] at haL
      rcases haL with ⟨r, hr, rfl⟩
      refine ⟨r, ?_, rfl⟩
      by_contra hge; push_neg at hge
      by_cases heq : r = idx
      · subst heq; omega
      · rw [List.pairwise_iff_getElem] at hpw
        have := hpw idx r hidxL hr (by omega); omega
    · rintro ⟨r, hr, rfl⟩
      have hrL : r < L.length := by omega
      refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hrL), ?_⟩
      rw [List.pairwise_iff_getElem] at hpw
      exact hpw r idx hrL hidxL hr
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro ⟨r1, hr1⟩ ⟨r2, hr2⟩ heq
    have hnd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    exact Subtype.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-- Position-sum identity relating `M(x)` and `M(y)` where `y = burstDelete s x p hp`. -/
lemma marker_pos_sum_identity {q n b s : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hs1 : 1 ≤ s) (hsb : s ≤ b) (x : Word q n) (p : ℕ) (hp : p + s ≤ n) :
    let y := burstDelete s x p hp
    let Mx := markerSet hq hb x
    let My := markerSet hq hb y
    let Ix := Mx.filter (fun i => p - 8 * b ≤ i ∧ i < p + s + 8 * b)
    let Iy := My.filter (fun i => p - 8 * b ≤ i ∧ i < p + 8 * b)
    let Δ : ℤ := (Mx.card : ℤ) - (My.card : ℤ)
    Ix.card ≤ 9 ∧ Iy.card ≤ 8 ∧
    (My.filter (fun i => p ≤ i ∧ i < p + 8 * b)).card ≤ 4 ∧
    -8 ≤ Δ ∧ Δ ≤ 9 ∧
    ∃ ep : ℤ, |ep| ≤ 149 * (b : ℤ) ∧
      ((∑ i ∈ Mx, i : ℕ) : ℤ) - ((∑ i ∈ My, i : ℕ) : ℤ) =
        (p : ℤ) * Δ + (s : ℤ) * ((My.filter (fun i => p ≤ i)).card : ℤ) + ep := by
  intro y Mx My Ix Iy Δ
  -- Packing bounds from `marker_spacing`
  have hIx_card : Ix.card ≤ 9 := by
    have h := card_separated_inter_Ico (S := Mx) (d := 2 * b + 1) (by omega)
      (fun a ha c hc hne => marker_spacing hq hb x ha hc hne) (p - 8 * b) (p + s + 8 * b)
    have hlen : (p + s + 8 * b) - (p - 8 * b) ≤ 17 * b := by omega
    by_contra hgt
    have hmul : 10 * (2 * b + 1) ≤ Ix.card * (2 * b + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp [Ix] at hmul; omega
  have hIy_card : Iy.card ≤ 8 := by
    have h := card_separated_inter_Ico (S := My) (d := 2 * b + 1) (by omega)
      (fun a ha c hc hne => marker_spacing hq hb y ha hc hne) (p - 8 * b) (p + 8 * b)
    have hlen : (p + 8 * b) - (p - 8 * b) ≤ 16 * b := by omega
    by_contra hgt
    have hmul : 9 * (2 * b + 1) ≤ Iy.card * (2 * b + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp [Iy] at hmul; omega
  have hIyR_card : (My.filter (fun i => p ≤ i ∧ i < p + 8 * b)).card ≤ 4 := by
    have h := card_separated_inter_Ico (S := My) (d := 2 * b + 1) (by omega)
      (fun a ha c hc hne => marker_spacing hq hb y ha hc hne) p (p + 8 * b)
    have hlen : (p + 8 * b) - p = 8 * b := by omega
    by_contra hgt
    have hmul : 5 * (2 * b + 1) ≤ (My.filter (fun i => p ≤ i ∧ i < p + 8 * b)).card * (2 * b + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Partition `Mx` into `Lx = (< p - 8b)`, `Ix`, `Rx = (≥ p + s + 8b)`
  -- and `My` into `Ly = (< p - 8b)`, `Iy`, `Ry = (≥ p + 8b)`.
  let Lx := Mx.filter (fun i => i < p - 8 * b)
  let Rx := Mx.filter (fun i => p + s + 8 * b ≤ i)
  let Ly := My.filter (fun i => i < p - 8 * b)
  let Ry := My.filter (fun i => p + 8 * b ≤ i)
  have hLx_eq_Ly : Lx = Ly := by
    ext i
    simp only [Lx, Ly, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hlt⟩
      exact ⟨(marker_deletion_invariance_left hq hb hs1 hsb x p hp (by omega)).mp hi, hlt⟩
    · rintro ⟨hi, hlt⟩
      exact ⟨(marker_deletion_invariance_left hq hb hs1 hsb x p hp (by omega)).mpr hi, hlt⟩
  have hRx_eq_Ry : Rx = Ry.image (· + s) := by
    ext i
    simp only [Rx, Ry, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hi, hge⟩
      refine ⟨i - s, ⟨(marker_deletion_invariance_right hq hb hs1 hsb x p hp hge).mp hi,
        by omega⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hge⟩, rfl⟩
      have hiff := marker_deletion_invariance_right hq hb hs1 hsb x p hp (i := j + s) (by omega)
      simp only [Nat.add_sub_cancel] at hiff
      exact ⟨hiff.mpr hj, by omega⟩
  have hMx_part : Mx = Lx ∪ Ix ∪ Rx := by
    ext i
    simp only [Finset.mem_union, Lx, Ix, Rx, Finset.mem_filter]
    constructor
    · intro hi
      by_cases h1 : i < p - 8 * b
      · left; left; exact ⟨hi, h1⟩
      · by_cases h2 : i < p + s + 8 * b
        · left; right; exact ⟨hi, by omega, h2⟩
        · right; exact ⟨hi, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hMy_part : My = Ly ∪ Iy ∪ Ry := by
    ext i
    simp only [Finset.mem_union, Ly, Iy, Ry, Finset.mem_filter]
    constructor
    · intro hi
      by_cases h1 : i < p - 8 * b
      · left; left; exact ⟨hi, h1⟩
      · by_cases h2 : i < p + 8 * b
        · left; right; exact ⟨hi, by omega, h2⟩
        · right; exact ⟨hi, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hdx1 : Disjoint Lx Ix := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hdx2 : Disjoint (Lx ∪ Ix) Rx := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hdy1 : Disjoint Ly Iy := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hdy2 : Disjoint (Ly ∪ Iy) Ry := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hRx_card : Rx.card = Ry.card := by
    rw [hRx_eq_Ry, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hMx_card : Mx.card = Lx.card + Ix.card + Rx.card := by
    conv_lhs => rw [hMx_part]
    rw [Finset.card_union_of_disjoint hdx2, Finset.card_union_of_disjoint hdx1]
  have hMy_card : My.card = Ly.card + Iy.card + Ry.card := by
    conv_lhs => rw [hMy_part]
    rw [Finset.card_union_of_disjoint hdy2, Finset.card_union_of_disjoint hdy1]
  have hΔ_eq : Δ = (Ix.card : ℤ) - (Iy.card : ℤ) := by
    dsimp [Δ]; rw [hMx_card, hMy_card, hLx_eq_Ly, hRx_card]; push_cast; ring
  -- Split `My.filter (p ≤ ·)` into `My.filter (p ≤ · < p + 8b)` and `Ry`
  let MyMid := My.filter (fun i => p ≤ i ∧ i < p + 8 * b)
  have hMy_ge_p : My.filter (fun i => p ≤ i) = MyMid ∪ Ry := by
    ext i
    simp only [Finset.mem_union, MyMid, Ry, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hge⟩
      by_cases hlt : i < p + 8 * b
      · left; exact ⟨hi, hge, hlt⟩
      · right; exact ⟨hi, by omega⟩
    · rintro (⟨hi, hge, _⟩ | ⟨hi, hge⟩)
      · exact ⟨hi, hge⟩
      · exact ⟨hi, by omega⟩
  have hMyMid_disj : Disjoint MyMid Ry := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hMy_ge_card : (My.filter (fun i => p ≤ i)).card = MyMid.card + Ry.card := by
    rw [hMy_ge_p, Finset.card_union_of_disjoint hMyMid_disj]
  -- Sum identity
  have hMx_sum : ∑ i ∈ Mx, i = (∑ i ∈ Lx, i) + (∑ i ∈ Ix, i) + (∑ i ∈ Rx, i) := by
    conv_lhs => rw [hMx_part]
    rw [Finset.sum_union hdx2, Finset.sum_union hdx1]
  have hMy_sum : ∑ i ∈ My, i = (∑ i ∈ Ly, i) + (∑ i ∈ Iy, i) + (∑ i ∈ Ry, i) := by
    conv_lhs => rw [hMy_part]
    rw [Finset.sum_union hdy2, Finset.sum_union hdy1]
  have hRx_sum : ∑ i ∈ Rx, i = (∑ j ∈ Ry, j) + s * Ry.card := by
    rw [hRx_eq_Ry, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_comm]
  let ep : ℤ := (∑ i ∈ Ix, ((i : ℤ) - p)) - (∑ i ∈ Iy, ((i : ℤ) - p)) - (s : ℤ) * (MyMid.card : ℤ)
  have hep_abs : |ep| ≤ 149 * (b : ℤ) := by
    have h1 : |∑ i ∈ Ix, ((i : ℤ) - p)| ≤ 9 * (9 * (b : ℤ)) := by
      calc |∑ i ∈ Ix, ((i : ℤ) - p)|
          ≤ ∑ i ∈ Ix, |(i : ℤ) - p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Ix, (9 * (b : ℤ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h := (Finset.mem_filter.mp hi).2
            rw [abs_le]; constructor <;> omega
        _ = (Ix.card : ℤ) * (9 * (b : ℤ)) := by simp
        _ ≤ 9 * (9 * (b : ℤ)) := by nlinarith
    have h2 : |∑ i ∈ Iy, ((i : ℤ) - p)| ≤ 8 * (8 * (b : ℤ)) := by
      calc |∑ i ∈ Iy, ((i : ℤ) - p)|
          ≤ ∑ i ∈ Iy, |(i : ℤ) - p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Iy, (8 * (b : ℤ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h := (Finset.mem_filter.mp hi).2
            rw [abs_le]; constructor <;> omega
        _ = (Iy.card : ℤ) * (8 * (b : ℤ)) := by simp
        _ ≤ 8 * (8 * (b : ℤ)) := by nlinarith
    have h3 : |(s : ℤ) * (MyMid.card : ℤ)| ≤ 4 * (b : ℤ) := by
      rw [abs_of_nonneg (Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have : (MyMid.card : ℤ) ≤ 4 := by exact_mod_cast hIyR_card
      have : (s : ℤ) ≤ (b : ℤ) := by exact_mod_cast hsb
      nlinarith
    have htri : |ep| ≤ |∑ i ∈ Ix, ((i : ℤ) - p)| + |∑ i ∈ Iy, ((i : ℤ) - p)| +
        |(s : ℤ) * (MyMid.card : ℤ)| := by
      dsimp [ep]
      have ha := abs_sub ((∑ i ∈ Ix, ((i : ℤ) - p)) - (∑ i ∈ Iy, ((i : ℤ) - p)))
        ((s : ℤ) * (MyMid.card : ℤ))
      have hb' := abs_sub (∑ i ∈ Ix, ((i : ℤ) - p)) (∑ i ∈ Iy, ((i : ℤ) - p))
      linarith
    linarith
  have hsum_eq : ((∑ i ∈ Mx, i : ℕ) : ℤ) - ((∑ i ∈ My, i : ℕ) : ℤ) =
      (p : ℤ) * Δ + (s : ℤ) * ((My.filter (fun i => p ≤ i)).card : ℤ) + ep := by
    rw [hMx_sum, hMy_sum, hLx_eq_Ly, hRx_sum, hMy_ge_card, hΔ_eq]
    dsimp [ep]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  refine ⟨hIx_card, hIy_card, hIyR_card, by omega, by omega, ep, hep_abs, hsum_eq⟩

set_option maxHeartbeats 800000 in
/-- **Lemma 6 (Marker Recovery).**
    Suppose `x, z ∈ Σ_q^n` share a common output `y ∈ D_s(x) ∩ D_s(z)` (`1 ≤ s ≤ b`)
    and satisfy `Φ_M(x) = Φ_M(z)`. Then `M(x) = M(z)`. -/
theorem marker_recovery {q n b s : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hs1 : 1 ≤ s) (hsb : s ≤ b) (hbn : b ≤ n)
    {x z : Word q n}
    (hshared : ∃ y : Word q (n - s), y ∈ burstDelBall s x ∧ y ∈ burstDelBall s z)
    (hphi : phiM hq hb x = phiM hq hb z) :
    markerSet hq hb x = markerSet hq hb z := by
  rcases hshared with ⟨y, hyx, hyz⟩
  rw [mem_burstDelBall (by omega)] at hyx hyz
  rcases hyx with ⟨p, hp, hpx⟩
  rcases hyz with ⟨r, hr, hrz⟩
  -- WLOG `p ≤ r`
  suffices hWLOG : ∀ {x1 z1 : Word q n} {p1 r1 : ℕ}
      (hp1 : p1 + s ≤ n) (hr1 : r1 + s ≤ n) (hpr : p1 ≤ r1)
      (heq : burstDelete s x1 p1 hp1 = burstDelete s z1 r1 hr1)
      (hphi1 : phiM hq hb x1 = phiM hq hb z1),
      markerSet hq hb x1 = markerSet hq hb z1 by
    by_cases hpr : p ≤ r
    · exact hWLOG hp hr hpr (hpx.trans hrz.symm) hphi
    · exact (hWLOG hr hp (by omega) (hrz.trans hpx.symm) hphi.symm).symm
  intro x1 z1 p1 r1 hp1 hr1 hpr heq hphi1
  let y1 := burstDelete s x1 p1 hp1
  let Mx := markerSet hq hb x1
  let Mz := markerSet hq hb z1
  let My := markerSet hq hb y1
  have hpx_id := marker_pos_sum_identity hq hb hs1 hsb x1 p1 hp1
  have hrz_id := marker_pos_sum_identity hq hb hs1 hsb z1 r1 hr1
  dsimp only at hpx_id hrz_id
  rw [← heq] at hrz_id
  rcases hpx_id with ⟨hIx_c, hIyp_c, hIypR_c, hΔx_lo, hΔx_hi, ep, hep_abs, hVx_eq⟩
  rcases hrz_id with ⟨hIz_c, hIyr_c, hIyrR_c, hΔz_lo, hΔz_hi, er, her_abs, hVz_eq⟩
  change -8 ≤ (Mx.card : ℤ) - (My.card : ℤ) at hΔx_lo
  change (Mx.card : ℤ) - (My.card : ℤ) ≤ 9 at hΔx_hi
  change -8 ≤ (Mz.card : ℤ) - (My.card : ℤ) at hΔz_lo
  change (Mz.card : ℤ) - (My.card : ℤ) ≤ 9 at hΔz_hi
  change ((∑ i ∈ Mx, i : ℕ) : ℤ) - ((∑ i ∈ My, i : ℕ) : ℤ) =
    (p1 : ℤ) * ((Mx.card : ℤ) - (My.card : ℤ)) +
      (s : ℤ) * ((My.filter (fun i => p1 ≤ i)).card : ℤ) + ep at hVx_eq
  change ((∑ i ∈ Mz, i : ℕ) : ℤ) - ((∑ i ∈ My, i : ℕ) : ℤ) =
    (r1 : ℤ) * ((Mz.card : ℤ) - (My.card : ℤ)) +
      (s : ℤ) * ((My.filter (fun i => r1 ≤ i)).card : ℤ) + er at hVz_eq
  -- Step 1: Deduce `Mx.card = Mz.card` from `w(x1) ≡ w(z1) (mod 21)`
  have hw_mod : (((Mx.card : ℤ) - (My.card : ℤ) : ℤ) : ZMod 21) =
      (((Mz.card : ℤ) - (My.card : ℤ) : ℤ) : ZMod 21) := by
    have h1 := congr_arg Prod.fst hphi1
    simp only [phiM] at h1
    push_cast; rw [h1]
  have hΔ_eq : (Mx.card : ℤ) - (My.card : ℤ) = (Mz.card : ℤ) - (My.card : ℤ) :=
    eq_of_zmod_eq_abs_lt (Q := 21) (by omega) hw_mod
      (by rw [abs_lt]; constructor <;> push_cast <;> linarith)
  have hw_eq : Mx.card = Mz.card := by omega
  let w := Mx.card
  let Δ : ℤ := (Mx.card : ℤ) - (My.card : ℤ)
  -- Step 2: Deduce `V(x1) = V(z1)` from `V(x1) ≡ V(z1) (mod 350n + 1)`
  let A : ℕ := r1 - p1
  let S : ℕ := (My.filter (fun i => p1 ≤ i ∧ i < r1)).card
  have hMy_split : (My.filter (fun i => p1 ≤ i)).card = S + (My.filter (fun i => r1 ≤ i)).card := by
    have hpart : My.filter (fun i => p1 ≤ i) =
        My.filter (fun i => p1 ≤ i ∧ i < r1) ∪ My.filter (fun i => r1 ≤ i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hi, h1⟩; by_cases h2 : i < r1
        · left; exact ⟨hi, h1, h2⟩
        · right; exact ⟨hi, by omega⟩
      · rintro (⟨hi, h1, _⟩ | ⟨hi, h1⟩) <;> exact ⟨hi, by omega⟩
    have hdisj : Disjoint (My.filter (fun i => p1 ≤ i ∧ i < r1)) (My.filter (fun i => r1 ≤ i)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hV_diff : ((∑ i ∈ Mz, i : ℕ) : ℤ) - ((∑ i ∈ Mx, i : ℕ) : ℤ) =
      (A : ℤ) * Δ - (s : ℤ) * (S : ℤ) + er - ep := by
    have hA_cast : (A : ℤ) = (r1 : ℤ) - (p1 : ℤ) := Nat.cast_sub hpr
    have hMy_cast : ((My.filter (fun i => p1 ≤ i)).card : ℤ) =
        (S : ℤ) + ((My.filter (fun i => r1 ≤ i)).card : ℤ) := by exact_mod_cast hMy_split
    have hΔx : (Mx.card : ℤ) - (My.card : ℤ) = Δ := rfl
    have hΔz : (Mz.card : ℤ) - (My.card : ℤ) = Δ := hΔ_eq.symm
    rw [hΔx] at hVx_eq
    rw [hΔz] at hVz_eq
    nlinarith
  have hS_pack : S * (2 * b + 1) ≤ A + 2 * b := by
    have h := card_separated_inter_Ico (S := My) (d := 2 * b + 1) (by omega)
      (fun a ha c hc hne => marker_spacing hq hb y1 ha hc hne) p1 r1
    simpa [S, A] using h
  have hV_mod : (((∑ i ∈ Mz, i : ℕ) : ℤ) : ZMod (350 * n + 1)) =
      (((∑ i ∈ Mx, i : ℕ) : ℤ) : ZMod (350 * n + 1)) := by
    have h2 := congr_arg (fun t => t.2.1) hphi1
    simp only [phiM] at h2
    exact_mod_cast h2.symm
  have hV_abs : |((∑ i ∈ Mz, i : ℕ) : ℤ) - ((∑ i ∈ Mx, i : ℕ) : ℤ)| < (350 * n + 1 : ℤ) := by
    rw [hV_diff]
    have hA_le_n : (A : ℤ) ≤ (n : ℤ) := by omega
    have hb_le_n : (b : ℤ) ≤ (n : ℤ) := by exact_mod_cast hbn
    have hsS_le : 2 * (s : ℤ) * (S : ℤ) ≤ (A : ℤ) + 2 * (b : ℤ) := by
      have h1 : (S : ℤ) * (2 * (b : ℤ) + 1) ≤ (A : ℤ) + 2 * (b : ℤ) := by exact_mod_cast hS_pack
      have h2 : (s : ℤ) ≤ (b : ℤ) := by exact_mod_cast hsb
      have hmul : (s : ℤ) * (S : ℤ) ≤ (b : ℤ) * (S : ℤ) :=
        mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg S)
      have hS0 : (0 : ℤ) ≤ (S : ℤ) := Nat.cast_nonneg S
      linarith
    have hAΔ_abs : |(A : ℤ) * Δ| ≤ 9 * (n : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hΔ_abs : |Δ| ≤ 9 := by dsimp [Δ]; rw [abs_le]; constructor <;> linarith
      have hmul1 : (A : ℤ) * |Δ| ≤ (A : ℤ) * 9 :=
        mul_le_mul_of_nonneg_left hΔ_abs (Nat.cast_nonneg A)
      linarith
    have hsS_nonneg : (0 : ℤ) ≤ (s : ℤ) * (S : ℤ) :=
      Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_lt]
    rw [abs_le] at hAΔ_abs hep_abs her_abs
    constructor <;> linarith
  have hV_eq : ((∑ i ∈ Mz, i : ℕ) : ℤ) = ((∑ i ∈ Mx, i : ℕ) : ℤ) :=
    eq_of_zmod_eq_abs_lt (by omega) hV_mod hV_abs
  have hAD_sS : |(A : ℤ) * Δ - (s : ℤ) * (S : ℤ)| ≤ 298 * (b : ℤ) := by
    have h0 : (A : ℤ) * Δ - (s : ℤ) * (S : ℤ) = ep - er := by linarith
    rw [h0]
    rw [abs_le] at hep_abs her_abs ⊢
    constructor <;> omega
  -- Step 3: Set up `h_j = a_j(x1) - a_j(z1)` and `δ_j = g_j(x1) - g_j(z1)` (`1 ≤ j ≤ w`)
  let F := markerRecoveryPrime b hb
  have hF_spec := markerRecoveryPrime_spec hb
  let hfun : ℕ → ℤ := fun j => markAt hq hb x1 j - markAt hq hb z1 j
  let δfun : Fin w → ℤ := fun j => markGap hq hb x1 (j.val + 1) - markGap hq hb z1 (j.val + 1)
  have hδ_eq_h : ∀ j : Fin w, δfun j = hfun (j.val + 1) - hfun j.val := by
    intro j; simp [δfun, hfun, markGap]; ring
  have hmom_zero : ∀ k : Fin 309,
      ∑ j : Fin w, (((j.val + 1 : ℕ) : ZMod F) ^ k.val) * (δfun j : ZMod F) = 0 := by
    intro k
    have h3 := congr_fun (congr_arg (fun t => t.2.2) hphi1) k
    simp only [phiM] at h3
    rw [← hw_eq] at h3
    have hsub : ∑ j ∈ Finset.range w,
        (((j + 1 : ℕ) : ZMod F) ^ k.val) *
          ((markGap hq hb x1 (j + 1) : ZMod F) - (markGap hq hb z1 (j + 1) : ZMod F)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h3
    rw [Finset.sum_fin_eq_sum_range, ← hsub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjw : j < w := Finset.mem_range.mp hj
    simp [δfun, hjw]
  -- Helper: show `δfun j = 0` for all `j : Fin w` by splitting on `Δ ≠ 0` vs `Δ = 0`!
  have hδ_all_zero : ∀ j : Fin w, δfun j = 0 := by
    -- Helper: prove `(δfun j : ZMod F) = 0` via `vandermonde_zero_of_moments_zero` once we have:
    -- (1) support `T ⊆ Fin w` with `T.card ≤ 309`,
    -- (2) `∀ j ∈ T, |δfun j| < F`,
    -- (3) rank span of `T` is `< F` (so `j + 1 mod F` is injective on `T`).
    suffices hsupp_ex : ∃ T : Finset (Fin w),
        (∀ j, j ∉ T → δfun j = 0) ∧
        T.card ≤ 309 ∧
        (∀ j ∈ T, |δfun j| < (F : ℤ)) ∧
        (∀ j1 ∈ T, ∀ j2 ∈ T, Int.natAbs ((j1.val : ℤ) - j2.val) < F) by
      rcases hsupp_ex with ⟨T, hsupp, hcard, hmag, hspan⟩
      have hZMod_zero := vandermonde_zero_of_moments_zero hF_spec.1
        (fun j => (δfun j : ZMod F)) T
        (fun j hj => by rw [hsupp j hj]; simp)
        hcard
        (fun j1 hj1 j2 hj2 heq => by
          have hdist := hspan j1 hj1 j2 hj2
          have hcast : ((j1.val : ℤ) : ZMod F) = ((j2.val : ℤ) : ZMod F) := by
            push_cast at heq ⊢
            exact add_right_cancel heq
          have habs_lt : |(j1.val : ℤ) - j2.val| < (F : ℤ) := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hdist
          have hveq : (j1.val : ℤ) = (j2.val : ℤ) :=
            eq_of_zmod_eq_abs_lt hF_spec.1.pos hcast habs_lt
          exact Fin.ext (by omega))
        hmom_zero
      intro j
      by_cases hj : j ∈ T
      · exact eq_of_zmod_eq_abs_lt hF_spec.1.pos (by simpa using hZMod_zero j) (by
          simpa using hmag j hj)
      · exact hsupp j hj
    -- Helper: marks of `x1` and `z1` outside `[p1 - 8b, r1 + s + 8b)` coincide!
    have hMx_eq_Mz_left : ∀ i, i < p1 - 8 * b → (i ∈ Mx ↔ i ∈ Mz) := by
      intro i hi
      have h1 := marker_deletion_invariance_left hq hb hs1 hsb x1 p1 hp1 (i := i) (by omega)
      have h2 := marker_deletion_invariance_left hq hb hs1 hsb z1 r1 hr1 (i := i) (by omega)
      rw [← heq] at h2
      exact h1.trans h2.symm
    have hMx_eq_Mz_right : ∀ i, r1 + s + 8 * b ≤ i → (i ∈ Mx ↔ i ∈ Mz) := by
      intro i hi
      have h1 := marker_deletion_invariance_right hq hb hs1 hsb x1 p1 hp1 (i := i) (by omega)
      have h2 := marker_deletion_invariance_right hq hb hs1 hsb z1 r1 hr1 (i := i) (by omega)
      rw [← heq] at h2
      exact h1.trans h2.symm
    let Lcommon := (Mx.filter (· < p1 - 8 * b)).card
    let Rcommon := (Mx.filter (r1 + s + 8 * b ≤ ·)).card
    have hLcommon_z : (Mz.filter (· < p1 - 8 * b)).card = Lcommon := by
      congr 1; ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hMx_eq_Mz_left i h2).mpr h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(hMx_eq_Mz_left i h2).mp h1, h2⟩⟩
    have hRcommon_z : (Mz.filter (r1 + s + 8 * b ≤ ·)).card = Rcommon := by
      congr 1; ext i; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hMx_eq_Mz_right i h2).mpr h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(hMx_eq_Mz_right i h2).mp h1, h2⟩⟩
    have hlen_x : (sortedMarks hq hb x1).length = w := Finset.length_sort (· ≤ ·)
    have hlen_z : (sortedMarks hq hb z1).length = w := by
      show (Mz.sort (· ≤ ·)).length = w
      rw [Finset.length_sort, ← hw_eq]
    -- Key rank-agreement lemma: for `idx < Lcommon` or `w - Rcommon ≤ idx`,
    -- `sortedMarks x1 [idx] = sortedMarks z1 [idx]`!
    have hrank_agree_left : ∀ idx (hidx : idx < w), idx < Lcommon →
        (sortedMarks hq hb x1)[idx]'(by omega) =
        (sortedMarks hq hb z1)[idx]'(by omega) := by
      intro idx hidx hlt
      have hidx_x : idx < (Mx.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hidx
      have hidx_z : idx < (Mz.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hw_eq]; exact hidx
      set ax := (sortedMarks hq hb x1)[idx]'(by omega)
      set az := (sortedMarks hq hb z1)[idx]'(by omega)
      have hax_cnt : (Mx.filter (· < ax)).card = idx := sorted_getElem_eq_iff (S := Mx) hidx_x
      have haz_cnt : (Mz.filter (· < az)).card = idx := sorted_getElem_eq_iff (S := Mz) hidx_z
      have ha_lt : ax < p1 - 8 * b := by
        by_contra hge; push_neg at hge
        have hsub : Mx.filter (· < p1 - 8 * b) ⊆ Mx.filter (· < ax) := by
          intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
        have hc := Finset.card_le_card hsub
        rw [hax_cnt] at hc
        omega
      have hb_lt : az < p1 - 8 * b := by
        by_contra hge; push_neg at hge
        have hsub : Mz.filter (· < p1 - 8 * b) ⊆ Mz.filter (· < az) := by
          intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
        have hc := Finset.card_le_card hsub
        rw [haz_cnt, hLcommon_z] at hc
        omega
      have hax_in : ax ∈ Mz :=
        (hMx_eq_Mz_left ax ha_lt).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_x))
      have haz_in : az ∈ Mx :=
        (hMx_eq_Mz_left az hb_lt).mpr ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_z))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hss : Mx.filter (· < ax) ⊂ Mz.filter (· < az) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => ?_, fun heq' => ?_⟩
          · simp only [Finset.mem_filter] at ha ⊢
            exact ⟨(hMx_eq_Mz_left a (by omega)).mp ha.1, by omega⟩
          · have hmem : ax ∈ Mz.filter (· < az) := Finset.mem_filter.mpr ⟨hax_in, hlt'⟩
            rw [← heq', Finset.mem_filter] at hmem
            omega
        have hc := Finset.card_lt_card hss
        rw [hax_cnt, haz_cnt] at hc
        omega
      · have hss : Mz.filter (· < az) ⊂ Mx.filter (· < ax) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => ?_, fun heq' => ?_⟩
          · simp only [Finset.mem_filter] at ha ⊢
            exact ⟨(hMx_eq_Mz_left a (by omega)).mpr ha.1, by omega⟩
          · have hmem : az ∈ Mx.filter (· < ax) := Finset.mem_filter.mpr ⟨haz_in, hgt'⟩
            rw [← heq', Finset.mem_filter] at hmem
            omega
        have hc := Finset.card_lt_card hss
        rw [hax_cnt, haz_cnt] at hc
        omega
    have hrank_agree_right : ∀ idx (hidx : idx < w), w - Rcommon ≤ idx →
        (sortedMarks hq hb x1)[idx]'(by omega) =
        (sortedMarks hq hb z1)[idx]'(by omega) := by
      intro idx hidx hge
      have hidx_x : idx < (Mx.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hidx
      have hidx_z : idx < (Mz.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hw_eq]; exact hidx
      set ax := (sortedMarks hq hb x1)[idx]'(by omega)
      set az := (sortedMarks hq hb z1)[idx]'(by omega)
      have hax_cnt : (Mx.filter (· < ax)).card = idx := sorted_getElem_eq_iff (S := Mx) hidx_x
      have haz_cnt : (Mz.filter (· < az)).card = idx := sorted_getElem_eq_iff (S := Mz) hidx_z
      have hax_ge : r1 + s + 8 * b ≤ ax := by
        by_contra hlt; push_neg at hlt
        have hdisj : Disjoint (Mx.filter (· < ax)) (Mx.filter (r1 + s + 8 * b ≤ ·)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hsub : Mx.filter (· < ax) ∪ Mx.filter (r1 + s + 8 * b ≤ ·) ⊆ Mx :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hax_mem : ax ∈ Mx := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_x)
        have hax_not : ax ∉ Mx.filter (· < ax) ∪ Mx.filter (r1 + s + 8 * b ≤ ·) := by
          simp only [Finset.mem_union, Finset.mem_filter]; omega
        have hlt_c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq' => hax_not (heq'.symm ▸ hax_mem)⟩)
        rw [Finset.card_union_of_disjoint hdisj, hax_cnt] at hlt_c
        omega
      have haz_ge : r1 + s + 8 * b ≤ az := by
        by_contra hlt; push_neg at hlt
        have hdisj : Disjoint (Mz.filter (· < az)) (Mz.filter (r1 + s + 8 * b ≤ ·)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hsub : Mz.filter (· < az) ∪ Mz.filter (r1 + s + 8 * b ≤ ·) ⊆ Mz :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have haz_mem : az ∈ Mz := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_z)
        have haz_not : az ∉ Mz.filter (· < az) ∪ Mz.filter (r1 + s + 8 * b ≤ ·) := by
          simp only [Finset.mem_union, Finset.mem_filter]; omega
        have hlt_c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq' => haz_not (heq'.symm ▸ haz_mem)⟩)
        rw [Finset.card_union_of_disjoint hdisj, haz_cnt, hRcommon_z, ← hw_eq] at hlt_c
        omega
      -- Compare `(Mx.filter (ax < ·)).card = w - 1 - idx = (Mz.filter (az < ·)).card`
      have hgt_x : (Mx.filter (ax < ·)).card = w - 1 - idx := by
        have hpart : Mx = Mx.filter (· < ax) ∪ {ax} ∪ Mx.filter (ax < ·) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ha; rcases lt_trichotomy a ax with h | rfl | h
            · left; left; exact ⟨ha, h⟩
            · left; right; rfl
            · right; exact ⟨ha, h⟩
          · rintro ((⟨ha, _⟩ | rfl) | ⟨ha, _⟩)
            · exact ha
            · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_x)
            · exact ha
        have hd1 : Disjoint (Mx.filter (· < ax)) {ax} := by simp
        have hd2 : Disjoint (Mx.filter (· < ax) ∪ {ax}) (Mx.filter (ax < ·)) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega), by simp⟩
        have hc : w = (Mx.filter (· < ax)).card + 1 + (Mx.filter (ax < ·)).card := by
          dsimp [w]; conv_lhs => rw [hpart]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
        rw [hax_cnt] at hc; omega
      have hgt_z : (Mz.filter (az < ·)).card = w - 1 - idx := by
        have hpart : Mz = Mz.filter (· < az) ∪ {az} ∪ Mz.filter (az < ·) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ha; rcases lt_trichotomy a az with h | rfl | h
            · left; left; exact ⟨ha, h⟩
            · left; right; rfl
            · right; exact ⟨ha, h⟩
          · rintro ((⟨ha, _⟩ | rfl) | ⟨ha, _⟩)
            · exact ha
            · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_z)
            · exact ha
        have hd1 : Disjoint (Mz.filter (· < az)) {az} := by simp
        have hd2 : Disjoint (Mz.filter (· < az) ∪ {az}) (Mz.filter (az < ·)) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega), by simp⟩
        have hc : Mz.card = (Mz.filter (· < az)).card + 1 + (Mz.filter (az < ·)).card := by
          conv_lhs => rw [hpart]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
        rw [haz_cnt, ← hw_eq] at hc; omega
      have hax_in : ax ∈ Mz :=
        (hMx_eq_Mz_right ax hax_ge).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_x))
      have haz_in : az ∈ Mx :=
        (hMx_eq_Mz_right az haz_ge).mpr ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_z))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hss : Mz.filter (az < ·) ⊂ Mx.filter (ax < ·) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => ?_, fun heq' => ?_⟩
          · simp only [Finset.mem_filter] at ha ⊢
            exact ⟨(hMx_eq_Mz_right a (by omega)).mpr ha.1, by omega⟩
          · have hmem : az ∈ Mx.filter (ax < ·) := Finset.mem_filter.mpr ⟨haz_in, hlt'⟩
            rw [← heq', Finset.mem_filter] at hmem; omega
        have hc := Finset.card_lt_card hss; omega
      · have hss : Mx.filter (ax < ·) ⊂ Mz.filter (az < ·) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha => ?_, fun heq' => ?_⟩
          · simp only [Finset.mem_filter] at ha ⊢
            exact ⟨(hMx_eq_Mz_right a (by omega)).mp ha.1, by omega⟩
          · have hmem : ax ∈ Mz.filter (az < ·) := Finset.mem_filter.mpr ⟨hax_in, hgt'⟩
            rw [← heq', Finset.mem_filter] at hmem; omega
        have hc := Finset.card_lt_card hss; omega
    -- Now split into Case 1 (`Δ ≠ 0`) and Case 2 (`Δ = 0`)!
    by_cases hΔ0 : Δ ≠ 0
    · -- Case 1: `Δ ≠ 0`, so `|Δ| ≥ 1`, hence `A ≤ 598 * b`
      have hA_le : A ≤ 598 * b := by
        have hΔ1 : 1 ≤ |Δ| := Int.one_le_abs hΔ0
        have h1 : (A : ℤ) ≤ |(A : ℤ) * Δ| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hΔ1
        have h2 : (S : ℤ) * (2 * (b : ℤ) + 1) ≤ (A : ℤ) + 2 * (b : ℤ) := by exact_mod_cast hS_pack
        have h3 : 2 * (s : ℤ) * (S : ℤ) ≤ (A : ℤ) + 2 * (b : ℤ) := by
          have hs_le : (s : ℤ) ≤ (b : ℤ) := by exact_mod_cast hsb
          have hmul : (s : ℤ) * (S : ℤ) ≤ (b : ℤ) * (S : ℤ) :=
            mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg S)
          have hS0 : (0 : ℤ) ≤ (S : ℤ) := Nat.cast_nonneg S
          linarith
        have h4 : (A : ℤ) ≤ (s : ℤ) * (S : ℤ) + 298 * (b : ℤ) := by
          have htri : |(A : ℤ) * Δ| ≤ |(A : ℤ) * Δ - (s : ℤ) * (S : ℤ)| + |(s : ℤ) * (S : ℤ)| := by
            simpa [sub_add_cancel] using abs_add_le ((A : ℤ) * Δ - (s : ℤ) * (S : ℤ)) ((s : ℤ) * (S : ℤ))
          rw [abs_of_nonneg (Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at htri
          linarith
        have h5 : (A : ℤ) ≤ 598 * (b : ℤ) := by linarith
        exact_mod_cast h5
      let MidX := Mx.filter (fun i => p1 - 8 * b ≤ i ∧ i < r1 + s + 8 * b)
      have hMidX_card : MidX.card ≤ 308 := by
        have h := card_separated_inter_Ico (S := Mx) (d := 2 * b + 1) (by omega)
          (fun a ha c hc hne => marker_spacing hq hb x1 ha hc hne) (p1 - 8 * b) (r1 + s + 8 * b)
        have hlen : (r1 + s + 8 * b) - (p1 - 8 * b) ≤ 615 * b := by omega
        by_contra hgt
        have hmul : 309 * (2 * b + 1) ≤ MidX.card * (2 * b + 1) := Nat.mul_le_mul_right _ (by omega)
        dsimp [MidX] at hmul; omega
      have hw_split : w = Lcommon + MidX.card + Rcommon := by
        have hpart : Mx = Mx.filter (· < p1 - 8 * b) ∪ MidX ∪ Mx.filter (r1 + s + 8 * b ≤ ·) := by
          ext i; simp only [Finset.mem_union, MidX, Finset.mem_filter]
          constructor
          · intro hi; by_cases h1 : i < p1 - 8 * b
            · left; left; exact ⟨hi, h1⟩
            · by_cases h2 : i < r1 + s + 8 * b
              · left; right; exact ⟨hi, by omega, h2⟩
              · right; exact ⟨hi, by omega⟩
          · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
        have hd1 : Disjoint (Mx.filter (· < p1 - 8 * b)) MidX :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hd2 : Disjoint (Mx.filter (· < p1 - 8 * b) ∪ MidX) (Mx.filter (r1 + s + 8 * b ≤ ·)) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
                 Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
        dsimp [w, Lcommon, Rcommon]; conv_lhs => rw [hpart]
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      -- `hfun j = 0` for `j ≤ Lcommon` and for `j > Lcommon + MidX.card`
      have hh_zero : ∀ j ≤ w, (j ≤ Lcommon ∨ Lcommon + MidX.card < j) → hfun j = 0 := by
        intro j hjw hor
        rcases j with _ | j'
        · simp [hfun, markAt]
        · simp only [hfun, markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem _ _ (by omega),
              List.getD_eq_getElem _ _ (by omega)]
          rcases hor with hle | hgt
          · rw [hrank_agree_left j' (by omega) (by omega)]; ring
          · rw [hrank_agree_right j' (by omega) (by omega)]; ring
      -- For `Lcommon < j ≤ Lcommon + MidX.card`, both `markAt x1 j` and `markAt z1 j` lie in `[p1 - 8b, r1 + s + 8b)`
      have hh_bound : ∀ j ≤ w, |hfun j| < 615 * (b : ℤ) := by
        intro j hjw
        by_cases hout : j ≤ Lcommon ∨ Lcommon + MidX.card < j
        · rw [hh_zero j hjw hout, abs_zero]; omega
        · push_neg at hout
          rcases j with _ | j'
          · omega
          · simp only [hfun, markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ (by omega),
                List.getD_eq_getElem _ _ (by omega)]
            have hj_x : j' < (Mx.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
            have hj_z : j' < (Mz.sort (· ≤ ·)).length := by rw [Finset.length_sort, ← hw_eq]; omega
            set ax := (sortedMarks hq hb x1)[j']'(by omega)
            set az := (sortedMarks hq hb z1)[j']'(by omega)
            have hax_cnt : (Mx.filter (· < ax)).card = j' := sorted_getElem_eq_iff (S := Mx) hj_x
            have haz_cnt : (Mz.filter (· < az)).card = j' := sorted_getElem_eq_iff (S := Mz) hj_z
            have hax_lo : p1 - 8 * b ≤ ax := by
              by_contra hlt; push_neg at hlt
              have hsub : Mx.filter (· < ax) ⊂ Mx.filter (· < p1 - 8 * b) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                  fun heq' => ?_⟩
                have hmem : ax ∈ Mx.filter (· < p1 - 8 * b) :=
                  Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x), hlt⟩
                rw [← heq', Finset.mem_filter] at hmem; omega
              have hc := Finset.card_lt_card hsub
              rw [hax_cnt] at hc; omega
            have hax_hi : ax < r1 + s + 8 * b := by
              by_contra hge; push_neg at hge
              have hsub : Mx.filter (· < p1 - 8 * b) ∪ MidX ⊆ Mx.filter (· < ax) := by
                intro a ha; simp only [Finset.mem_union, MidX, Finset.mem_filter] at ha ⊢
                rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, _, ha3⟩
                · exact ⟨ha1, by omega⟩
                · exact ⟨ha1, by omega⟩
              have hd1 : Disjoint (Mx.filter (· < p1 - 8 * b)) MidX :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hd1, hax_cnt] at hc; omega
            have haz_lo : p1 - 8 * b ≤ az := by
              by_contra hlt; push_neg at hlt
              have hsub : Mz.filter (· < az) ⊂ Mz.filter (· < p1 - 8 * b) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                  fun heq' => ?_⟩
                have hmem : az ∈ Mz.filter (· < p1 - 8 * b) :=
                  Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_z), hlt⟩
                rw [← heq', Finset.mem_filter] at hmem; omega
              have hc := Finset.card_lt_card hsub
              rw [haz_cnt, hLcommon_z] at hc; omega
            have haz_hi : az < r1 + s + 8 * b := by
              by_contra hge; push_neg at hge
              let MidZ := Mz.filter (fun i => p1 - 8 * b ≤ i ∧ i < r1 + s + 8 * b)
              have hMidZ_c : MidZ.card = MidX.card := by
                have hpart : Mz = Mz.filter (· < p1 - 8 * b) ∪ MidZ ∪ Mz.filter (r1 + s + 8 * b ≤ ·) := by
                  ext i; simp only [Finset.mem_union, MidZ, Finset.mem_filter]
                  constructor
                  · intro hi; by_cases h1 : i < p1 - 8 * b
                    · left; left; exact ⟨hi, h1⟩
                    · by_cases h2 : i < r1 + s + 8 * b
                      · left; right; exact ⟨hi, by omega, h2⟩
                      · right; exact ⟨hi, by omega⟩
                  · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
                have hd1 : Disjoint (Mz.filter (· < p1 - 8 * b)) MidZ :=
                  Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
                have hd2 : Disjoint (Mz.filter (· < p1 - 8 * b) ∪ MidZ) (Mz.filter (r1 + s + 8 * b ≤ ·)) := by
                  rw [Finset.disjoint_union_left]
                  exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
                         Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
                have hc : Mz.card = Lcommon + MidZ.card + Rcommon := by
                  conv_lhs => rw [hpart]
                  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
                    hLcommon_z, hRcommon_z]
                omega
              have hsub : Mz.filter (· < p1 - 8 * b) ∪ MidZ ⊆ Mz.filter (· < az) := by
                intro a ha; simp only [Finset.mem_union, MidZ, Finset.mem_filter] at ha ⊢
                rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, _, ha3⟩
                · exact ⟨ha1, by omega⟩
                · exact ⟨ha1, by omega⟩
              have hd1 : Disjoint (Mz.filter (· < p1 - 8 * b)) MidZ :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hd1, haz_cnt,
                hLcommon_z, hMidZ_c] at hc; omega
            rw [abs_lt]; constructor <;> omega
      -- Choose support `T = {j : Fin w | Lcommon ≤ j.val ∧ j.val ≤ Lcommon + MidX.card}`
      let T : Finset (Fin w) := Finset.univ.filter (fun j => Lcommon ≤ j.val ∧ j.val ≤ Lcommon + MidX.card)
      refine ⟨T, ?_, ?_, ?_, ?_⟩
      · intro j hj
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hδ_eq_h j]
        have h1 : hfun (j.val + 1) = 0 := hh_zero (j.val + 1) (by omega) (by omega)
        have h2 : hfun j.val = 0 := hh_zero j.val (by omega) (by omega)
        omega
      · have hcard_T : T.card ≤ MidX.card + 1 := by
          have hinj : Set.InjOn Fin.val (T : Set (Fin w)) := fun _ _ _ _ h => Fin.ext h
          calc T.card = (T.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc Lcommon (Lcommon + MidX.card)).card := by
                refine Finset.card_le_card fun x hx => ?_
                simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_Icc] at hx ⊢
                rcases hx with ⟨j, hj, rfl⟩; exact hj
            _ = MidX.card + 1 := by rw [Nat.card_Icc]; omega
        omega
      · intro j _
        rw [hδ_eq_h j]
        have h1 := hh_bound (j.val + 1) (by omega)
        have h2 := hh_bound j.val (by omega)
        have htri : |hfun (j.val + 1) - hfun j.val| ≤ |hfun (j.val + 1)| + |hfun j.val| :=
          abs_sub _ _
        have hF_ge : 1300 * (b : ℤ) ≤ (F : ℤ) := by exact_mod_cast hF_spec.2.1
        linarith
      · intro j1 hj1 j2 hj2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hF_ge := hF_spec.2.1
        omega
    · -- Case 2: `Δ = 0`, so `My.card = w` and `S ≤ 298 * b`
      push_neg at hΔ0
      have hMy_card : My.card = w := by dsimp [Δ, w] at hΔ0 ⊢; omega
      have hS_le : S ≤ 298 * b := by
        rw [hΔ0, mul_zero, zero_sub, abs_neg,
          abs_of_nonneg (Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hAD_sS
        have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
        have : (S : ℤ) ≤ (s : ℤ) * (S : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hs1Z
        omega
      -- Compare `sortedMarks x1` and `sortedMarks z1` against `sortedMarks y1`!
      let ufun : ℕ → ℤ := fun j => markAt hq hb x1 j - markAt hq hb y1 j
      let vfun : ℕ → ℤ := fun j => markAt hq hb z1 j - markAt hq hb y1 j
      have hh_uv : ∀ j, hfun j = ufun j - vfun j := fun j => by simp [hfun, ufun, vfun]
      -- Helper for a single word `x0` with `y1 = burstDelete s x0 p0 hp0` and `|M(x0)| = |M(y1)|`:
      have hsingle : ∀ (x0 : Word q n) (p0 : ℕ) (hp0 : p0 + s ≤ n)
          (hdel : burstDelete s x0 p0 hp0 = y1) (hcard0 : (markerSet hq hb x0).card = w),
          let L0 := (My.filter (· < p0 - 8 * b)).card
          let M0 := (My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b)).card
          M0 ≤ 8 ∧
          (∀ j ≤ w, j ≤ L0 → markAt hq hb x0 j - markAt hq hb y1 j = 0) ∧
          (∀ j ≤ w, L0 + M0 < j → markAt hq hb x0 j - markAt hq hb y1 j = (s : ℤ)) ∧
          (∀ j ≤ w, |markAt hq hb x0 j - markAt hq hb y1 j| < 17 * (b : ℤ)) := by
        intro x0 p0 hp0 hdel hcard0 L0 M0
        let Mx0 := markerSet hq hb x0
        have hlen_x0 : (sortedMarks hq hb x0).length = w := by
          show (Mx0.sort (· ≤ ·)).length = w; rw [Finset.length_sort]; exact hcard0
        have hlen_y1 : (sortedMarks hq hb y1).length = w := by
          show (My.sort (· ≤ ·)).length = w; rw [Finset.length_sort]; exact hMy_card
        have hM0_le : M0 ≤ 8 := by
          have h := card_separated_inter_Ico (S := My) (d := 2 * b + 1) (by omega)
            (fun a ha c hc hne => marker_spacing hq hb y1 ha hc hne) (p0 - 8 * b) (p0 + 8 * b)
          have hlen : (p0 + 8 * b) - (p0 - 8 * b) ≤ 16 * b := by omega
          by_contra hgt
          have hmul : 9 * (2 * b + 1) ≤ M0 * (2 * b + 1) := Nat.mul_le_mul_right _ (by omega)
          dsimp [M0] at hmul; omega
        have hL_eq : Mx0.filter (· < p0 - 8 * b) = My.filter (· < p0 - 8 * b) := by
          ext i; simp only [Finset.mem_filter]
          have hiff := marker_deletion_invariance_left hq hb hs1 hsb x0 p0 hp0 (i := i)
          rw [hdel] at hiff
          exact ⟨fun ⟨h1, h2⟩ => ⟨(hiff (by omega)).mp h1, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨(hiff (by omega)).mpr h1, h2⟩⟩
        have hR_eq : Mx0.filter (p0 + s + 8 * b ≤ ·) = (My.filter (p0 + 8 * b ≤ ·)).image (· + s) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hi, hge⟩
            have hiff := marker_deletion_invariance_right hq hb hs1 hsb x0 p0 hp0 hge
            rw [hdel] at hiff
            exact ⟨i - s, ⟨hiff.mp hi, by omega⟩, by omega⟩
          · rintro ⟨j, ⟨hj, hge⟩, rfl⟩
            have hiff := marker_deletion_invariance_right hq hb hs1 hsb x0 p0 hp0 (i := j + s) (by omega)
            rw [hdel, Nat.add_sub_cancel] at hiff
            exact ⟨hiff.mpr hj, by omega⟩
        let R0 := (My.filter (p0 + 8 * b ≤ ·)).card
        have hw0_split : w = L0 + M0 + R0 := by
          have hpart : My = My.filter (· < p0 - 8 * b) ∪
              My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b) ∪ My.filter (p0 + 8 * b ≤ ·) := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hi; by_cases h1 : i < p0 - 8 * b
              · left; left; exact ⟨hi, h1⟩
              · by_cases h2 : i < p0 + 8 * b
                · left; right; exact ⟨hi, by omega, h2⟩
                · right; exact ⟨hi, by omega⟩
            · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
          have hd1 : Disjoint (My.filter (· < p0 - 8 * b))
              (My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
          have hd2 : Disjoint (My.filter (· < p0 - 8 * b) ∪
              My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b)) (My.filter (p0 + 8 * b ≤ ·)) := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
                   Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
          rw [← hMy_card]; conv_lhs => rw [hpart]
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        have hMx0_mid_c : (Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b)).card = M0 := by
          have hpart : Mx0 = Mx0.filter (· < p0 - 8 * b) ∪
              Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b) ∪ Mx0.filter (p0 + s + 8 * b ≤ ·) := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hi; by_cases h1 : i < p0 - 8 * b
              · left; left; exact ⟨hi, h1⟩
              · by_cases h2 : i < p0 + s + 8 * b
                · left; right; exact ⟨hi, by omega, h2⟩
                · right; exact ⟨hi, by omega⟩
            · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
          have hd1 : Disjoint (Mx0.filter (· < p0 - 8 * b))
              (Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
          have hd2 : Disjoint (Mx0.filter (· < p0 - 8 * b) ∪
              Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b)) (Mx0.filter (p0 + s + 8 * b ≤ ·)) := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
                   Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
          have hc : w = L0 + (Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b)).card + R0 := by
            rw [← hcard0]
            show Mx0.card = _
            conv_lhs => rw [hpart]
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hL_eq, hR_eq,
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
          omega
        -- Left agreement: for `j ≤ L0`, `markAt x0 j = markAt y1 j`
        have hleft : ∀ j ≤ w, j ≤ L0 → markAt hq hb x0 j - markAt hq hb y1 j = 0 := by
          intro j hjw hjL
          rcases j with _ | j'
          · simp [markAt]
          · simp only [markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ (by omega),
                List.getD_eq_getElem _ _ (by omega)]
            have hj_x0 : j' < (Mx0.sort (· ≤ ·)).length := by rw [Finset.length_sort, hcard0]; omega
            have hj_y1 : j' < (My.sort (· ≤ ·)).length := by rw [Finset.length_sort, hMy_card]; omega
            set a0 := (sortedMarks hq hb x0)[j']'(by omega)
            set b0 := (sortedMarks hq hb y1)[j']'(by omega)
            have ha0_cnt : (Mx0.filter (· < a0)).card = j' := sorted_getElem_eq_iff (S := Mx0) hj_x0
            have hb0_cnt : (My.filter (· < b0)).card = j' := sorted_getElem_eq_iff (S := My) hj_y1
            have ha0_lt : a0 < p0 - 8 * b := by
              by_contra hge; push_neg at hge
              have hsub : Mx0.filter (· < p0 - 8 * b) ⊆ Mx0.filter (· < a0) :=
                fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
              have hc := Finset.card_le_card hsub
              rw [hL_eq, ha0_cnt] at hc; omega
            have hb0_lt : b0 < p0 - 8 * b := by
              by_contra hge; push_neg at hge
              have hsub : My.filter (· < p0 - 8 * b) ⊆ My.filter (· < b0) :=
                fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
              have hc := Finset.card_le_card hsub
              rw [hb0_cnt] at hc; omega
            have heq_ab : a0 = b0 := by
              have ha0_in : a0 ∈ My := by
                have h : a0 ∈ Mx0.filter (· < p0 - 8 * b) :=
                  Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x0), ha0_lt⟩
                rw [hL_eq] at h; exact (Finset.mem_filter.mp h).1
              have hb0_in : b0 ∈ Mx0 := by
                have h : b0 ∈ My.filter (· < p0 - 8 * b) :=
                  Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_y1), hb0_lt⟩
                rw [← hL_eq] at h; exact (Finset.mem_filter.mp h).1
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have hss : Mx0.filter (· < a0) ⊂ My.filter (· < b0) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun a ha => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at ha ⊢
                    have h : a ∈ Mx0.filter (· < p0 - 8 * b) := Finset.mem_filter.mpr ⟨ha.1, by omega⟩
                    rw [hL_eq] at h; exact ⟨(Finset.mem_filter.mp h).1, by omega⟩
                  · have hmem : a0 ∈ My.filter (· < b0) := Finset.mem_filter.mpr ⟨ha0_in, hlt'⟩
                    rw [← heq', Finset.mem_filter] at hmem; omega
                have hc := Finset.card_lt_card hss
                rw [ha0_cnt, hb0_cnt] at hc; omega
              · have hss : My.filter (· < b0) ⊂ Mx0.filter (· < a0) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun a ha => ?_, fun heq' => ?_⟩
                  · simp only [Finset.mem_filter] at ha ⊢
                    have h : a ∈ My.filter (· < p0 - 8 * b) := Finset.mem_filter.mpr ⟨ha.1, by omega⟩
                    rw [← hL_eq] at h; exact ⟨(Finset.mem_filter.mp h).1, by omega⟩
                  · have hmem : b0 ∈ Mx0.filter (· < a0) := Finset.mem_filter.mpr ⟨hb0_in, hgt'⟩
                    rw [← heq', Finset.mem_filter] at hmem; omega
                have hc := Finset.card_lt_card hss
                rw [ha0_cnt, hb0_cnt] at hc; omega
            rw [heq_ab]; ring
        -- Right agreement: for `L0 + M0 < j ≤ w`, `markAt x0 j - markAt y1 j = s`
        have hright : ∀ j ≤ w, L0 + M0 < j → markAt hq hb x0 j - markAt hq hb y1 j = (s : ℤ) := by
          intro j hjw hjR
          rcases j with _ | j'
          · omega
          · simp only [markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ (by omega),
                List.getD_eq_getElem _ _ (by omega)]
            have hj_x0 : j' < (Mx0.sort (· ≤ ·)).length := by rw [Finset.length_sort, hcard0]; omega
            have hj_y1 : j' < (My.sort (· ≤ ·)).length := by rw [Finset.length_sort, hMy_card]; omega
            set a0 := (sortedMarks hq hb x0)[j']'(by omega)
            set b0 := (sortedMarks hq hb y1)[j']'(by omega)
            have ha0_cnt : (Mx0.filter (· < a0)).card = j' := sorted_getElem_eq_iff (S := Mx0) hj_x0
            have hb0_cnt : (My.filter (· < b0)).card = j' := sorted_getElem_eq_iff (S := My) hj_y1
            have ha0_ge : p0 + s + 8 * b ≤ a0 := by
              by_contra hlt; push_neg at hlt
              have hsub : Mx0.filter (· < a0) ∪ Mx0.filter (p0 + s + 8 * b ≤ ·) ⊂ Mx0 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _),
                  fun heq' => ?_⟩
                have ha_mem : a0 ∈ Mx0 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x0)
                rw [← heq', Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ha_mem
                omega
              have hdisj : Disjoint (Mx0.filter (· < a0)) (Mx0.filter (p0 + s + 8 * b ≤ ·)) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
              have hc := Finset.card_lt_card hsub
              rw [Finset.card_union_of_disjoint hdisj, ha0_cnt, hR_eq,
                Finset.card_image_of_injective _ (fun _ _ h => by omega), hcard0] at hc
              omega
            have hb0_ge : p0 + 8 * b ≤ b0 := by
              by_contra hlt; push_neg at hlt
              have hsub : My.filter (· < b0) ∪ My.filter (p0 + 8 * b ≤ ·) ⊂ My := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _),
                  fun heq' => ?_⟩
                have hb_mem : b0 ∈ My := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_y1)
                rw [← heq', Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hb_mem
                omega
              have hdisj : Disjoint (My.filter (· < b0)) (My.filter (p0 + 8 * b ≤ ·)) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
              have hc := Finset.card_lt_card hsub
              rw [Finset.card_union_of_disjoint hdisj, hb0_cnt, hMy_card] at hc
              omega
            -- Compare counts strictly greater than `a0` in `Mx0` vs strictly greater than `b0` in `My`
            have hgt_x : (Mx0.filter (a0 < ·)).card = w - 1 - j' := by
              have hpart : Mx0 = Mx0.filter (· < a0) ∪ {a0} ∪ Mx0.filter (a0 < ·) := by
                ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · intro ha; rcases lt_trichotomy a a0 with h | rfl | h
                  · left; left; exact ⟨ha, h⟩
                  · left; right; rfl
                  · right; exact ⟨ha, h⟩
                · rintro ((⟨ha, _⟩ | rfl) | ⟨ha, _⟩)
                  · exact ha
                  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x0)
                  · exact ha
              have hd1 : Disjoint (Mx0.filter (· < a0)) {a0} := by simp
              have hd2 : Disjoint (Mx0.filter (· < a0) ∪ {a0}) (Mx0.filter (a0 < ·)) := by
                rw [Finset.disjoint_union_left]
                exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega), by simp⟩
              have hc : Mx0.card = (Mx0.filter (· < a0)).card + 1 + (Mx0.filter (a0 < ·)).card := by
                conv_lhs => rw [hpart]
                rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
              rw [ha0_cnt, hcard0] at hc; omega
            have hgt_y : (My.filter (b0 < ·)).card = w - 1 - j' := by
              have hpart : My = My.filter (· < b0) ∪ {b0} ∪ My.filter (b0 < ·) := by
                ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · intro ha; rcases lt_trichotomy a b0 with h | rfl | h
                  · left; left; exact ⟨ha, h⟩
                  · left; right; rfl
                  · right; exact ⟨ha, h⟩
                · rintro ((⟨ha, _⟩ | rfl) | ⟨ha, _⟩)
                  · exact ha
                  · exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_y1)
                  · exact ha
              have hd1 : Disjoint (My.filter (· < b0)) {b0} := by simp
              have hd2 : Disjoint (My.filter (· < b0) ∪ {b0}) (My.filter (b0 < ·)) := by
                rw [Finset.disjoint_union_left]
                exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega), by simp⟩
              have hc : My.card = (My.filter (· < b0)).card + 1 + (My.filter (b0 < ·)).card := by
                conv_lhs => rw [hpart]
                rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
              rw [hb0_cnt, hMy_card] at hc; omega
            have hshift_eq : (Mx0.filter (a0 < ·)) = (My.filter (a0 - s < ·)).image (· + s) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨ha, hgt⟩
                have hiff := marker_deletion_invariance_right hq hb hs1 hsb x0 p0 hp0 (i := a) (by omega)
                rw [hdel] at hiff
                exact ⟨a - s, ⟨hiff.mp ha, by omega⟩, by omega⟩
              · rintro ⟨c, ⟨hc, hgt⟩, rfl⟩
                have hiff := marker_deletion_invariance_right hq hb hs1 hsb x0 p0 hp0 (i := c + s) (by omega)
                rw [hdel, Nat.add_sub_cancel] at hiff
                exact ⟨hiff.mpr hc, by omega⟩
            have hgt_eq : (My.filter (a0 - s < ·)).card = (My.filter (b0 < ·)).card := by
              rw [hgt_y, ← hgt_x, hshift_eq,
                Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            have ha0s_in : a0 - s ∈ My := by
              have hiff := marker_deletion_invariance_right hq hb hs1 hsb x0 p0 hp0 ha0_ge
              rw [hdel] at hiff
              exact hiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x0))
            have hb0_in : b0 ∈ My := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_y1)
            have heq_as : a0 - s = b0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have hss : My.filter (b0 < ·) ⊂ My.filter (a0 - s < ·) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                    fun heq' => ?_⟩
                  have hmem : b0 ∈ My.filter (a0 - s < ·) := Finset.mem_filter.mpr ⟨hb0_in, hlt'⟩
                  rw [← heq', Finset.mem_filter] at hmem; omega
                have := Finset.card_lt_card hss; omega
              · have hss : My.filter (a0 - s < ·) ⊂ My.filter (b0 < ·) := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                    fun heq' => ?_⟩
                  have hmem : a0 - s ∈ My.filter (b0 < ·) := Finset.mem_filter.mpr ⟨ha0s_in, hgt'⟩
                  rw [← heq', Finset.mem_filter] at hmem; omega
                have := Finset.card_lt_card hss; omega
            omega
        -- Magnitude bound: `|markAt x0 j - markAt y1 j| < 17 * b` for all `j ≤ w`
        have hmag : ∀ j ≤ w, |markAt hq hb x0 j - markAt hq hb y1 j| < 17 * (b : ℤ) := by
          intro j hjw
          by_cases h1 : j ≤ L0
          · rw [hleft j hjw h1, abs_zero]; omega
          · by_cases h2 : L0 + M0 < j
            · rw [hright j hjw h2, abs_of_nonneg (Nat.cast_nonneg _)]; omega
            · rcases j with _ | j'
              · omega
              · simp only [markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                rw [List.getD_eq_getElem _ _ (by omega),
                    List.getD_eq_getElem _ _ (by omega)]
                have hj_x0 : j' < (Mx0.sort (· ≤ ·)).length := by rw [Finset.length_sort, hcard0]; omega
                have hj_y1 : j' < (My.sort (· ≤ ·)).length := by rw [Finset.length_sort, hMy_card]; omega
                set a0 := (sortedMarks hq hb x0)[j']'(by omega)
                set b0 := (sortedMarks hq hb y1)[j']'(by omega)
                have ha0_cnt : (Mx0.filter (· < a0)).card = j' := sorted_getElem_eq_iff (S := Mx0) hj_x0
                have hb0_cnt : (My.filter (· < b0)).card = j' := sorted_getElem_eq_iff (S := My) hj_y1
                have ha0_lo : p0 - 8 * b ≤ a0 := by
                  by_contra hlt; push_neg at hlt
                  have hsub : Mx0.filter (· < a0) ⊂ Mx0.filter (· < p0 - 8 * b) := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                      fun heq' => ?_⟩
                    have hmem : a0 ∈ Mx0.filter (· < p0 - 8 * b) :=
                      Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_x0), hlt⟩
                    rw [← heq', Finset.mem_filter] at hmem; omega
                  have hc := Finset.card_lt_card hsub
                  rw [ha0_cnt, hL_eq] at hc; omega
                have ha0_hi : a0 < p0 + s + 8 * b := by
                  by_contra hge; push_neg at hge
                  have hsub : Mx0.filter (· < p0 - 8 * b) ∪
                      Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b) ⊆ Mx0.filter (· < a0) := by
                    intro a ha; simp only [Finset.mem_union, Finset.mem_filter] at ha ⊢
                    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, _, ha3⟩ <;> exact ⟨ha1, by omega⟩
                  have hd1 : Disjoint (Mx0.filter (· < p0 - 8 * b))
                      (Mx0.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + s + 8 * b)) :=
                    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_union_of_disjoint hd1, hL_eq, hMx0_mid_c, ha0_cnt] at hc; omega
                have hb0_lo : p0 - 8 * b ≤ b0 := by
                  by_contra hlt; push_neg at hlt
                  have hsub : My.filter (· < b0) ⊂ My.filter (· < p0 - 8 * b) := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
                      fun heq' => ?_⟩
                    have hmem : b0 ∈ My.filter (· < p0 - 8 * b) :=
                      Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj_y1), hlt⟩
                    rw [← heq', Finset.mem_filter] at hmem; omega
                  have hc := Finset.card_lt_card hsub
                  rw [hb0_cnt] at hc; omega
                have hb0_hi : b0 < p0 + 8 * b := by
                  by_contra hge; push_neg at hge
                  have hsub : My.filter (· < p0 - 8 * b) ∪
                      My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b) ⊆ My.filter (· < b0) := by
                    intro a ha; simp only [Finset.mem_union, Finset.mem_filter] at ha ⊢
                    rcases ha with ⟨ha1, ha2⟩ | ⟨ha1, _, ha3⟩ <;> exact ⟨ha1, by omega⟩
                  have hd1 : Disjoint (My.filter (· < p0 - 8 * b))
                      (My.filter (fun i => p0 - 8 * b ≤ i ∧ i < p0 + 8 * b)) :=
                    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_union_of_disjoint hd1, hb0_cnt] at hc; omega
                rw [abs_lt]; constructor <;> omega
        exact ⟨hM0_le, hleft, hright, hmag⟩
      have hx_s := hsingle x1 p1 hp1 rfl rfl
      have hz_s := hsingle z1 r1 hr1 heq.symm hw_eq.symm
      dsimp only at hx_s hz_s
      let Lp := (My.filter (· < p1 - 8 * b)).card
      let Mp := (My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1 + 8 * b)).card
      let Lr := (My.filter (· < r1 - 8 * b)).card
      let Mr := (My.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + 8 * b)).card
      -- Support `T = Tp ∪ Tr` where `Tp = [Lp, Lp + Mp]` (size `≤ 9`) and `Tr = [Lr, Lr + Mr]` (size `≤ 9`)
      let Tp : Finset (Fin w) := Finset.univ.filter (fun j => Lp ≤ j.val ∧ j.val ≤ Lp + Mp)
      let Tr : Finset (Fin w) := Finset.univ.filter (fun j => Lr ≤ j.val ∧ j.val ≤ Lr + Mr)
      let T : Finset (Fin w) := Tp ∪ Tr
      -- Bound `(Lr + Mr) - Lp`: every mark of `My` in `[p1 - 8b, r1 + 8b)` is in
      -- `[p1 - 8b, p1)` (≤ 4) ∪ `[p1, r1)` (= S ≤ 298b) ∪ `[r1, r1 + 8b)` (≤ 4)!
      have hspan_bound : Lr + Mr ≤ Lp + 298 * b + 8 := by
        have hsub : My.filter (· < r1 + 8 * b) ⊆
            My.filter (· < p1 - 8 * b) ∪
            My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1) ∪
            My.filter (fun i => p1 ≤ i ∧ i < r1) ∪
            My.filter (fun i => r1 ≤ i ∧ i < r1 + 8 * b) := by
          intro i hi; simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
          by_cases h1 : i < p1 - 8 * b
          · left; left; left; exact ⟨hi.1, h1⟩
          · by_cases h2 : i < p1
            · left; left; right; exact ⟨hi.1, by omega, h2⟩
            · by_cases h3 : i < r1
              · left; right; exact ⟨hi.1, by omega, h3⟩
              · right; exact ⟨hi.1, by omega, hi.2⟩
        have hc_left : (My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1)).card ≤ 4 := by
          have h := card_separated_inter_Ico (S := My) (d := 2 * b + 1) (by omega)
            (fun a ha c hc hne => marker_spacing hq hb y1 ha hc hne) (p1 - 8 * b) p1
          have hlen : p1 - (p1 - 8 * b) ≤ 8 * b := by omega
          by_contra hgt
          have hmul := Nat.mul_le_mul_right (2 * b + 1)
            (show 5 ≤ (My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1)).card by omega)
          omega
        have hLrMr : Lr + Mr = (My.filter (· < r1 + 8 * b)).card := by
          have hpart : My.filter (· < r1 + 8 * b) =
              My.filter (· < r1 - 8 * b) ∪ My.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + 8 * b) := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hi, hlt⟩; by_cases h1 : i < r1 - 8 * b
              · left; exact ⟨hi, h1⟩
              · right; exact ⟨hi, by omega, hlt⟩
            · rintro (⟨hi, h1⟩ | ⟨hi, _, h2⟩) <;> exact ⟨hi, by omega⟩
          have hd : Disjoint (My.filter (· < r1 - 8 * b))
              (My.filter (fun i => r1 - 8 * b ≤ i ∧ i < r1 + 8 * b)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
          rw [hpart, Finset.card_union_of_disjoint hd]
        have hc_tot := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le
          (My.filter (· < p1 - 8 * b) ∪ My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1) ∪
            My.filter (fun i => p1 ≤ i ∧ i < r1))
          (My.filter (fun i => r1 ≤ i ∧ i < r1 + 8 * b))
        have hu2 := Finset.card_union_le
          (My.filter (· < p1 - 8 * b) ∪ My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1))
          (My.filter (fun i => p1 ≤ i ∧ i < r1))
        have hu3 := Finset.card_union_le
          (My.filter (· < p1 - 8 * b))
          (My.filter (fun i => p1 - 8 * b ≤ i ∧ i < p1))
        have hIyrR_c' : (My.filter (fun i => r1 ≤ i ∧ i < r1 + 8 * b)).card ≤ 4 := hIyrR_c
        dsimp only [Lp, S] at *
        omega
      have hLp_le_Lr : Lp ≤ Lr :=
        Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩)
      refine ⟨T, ?_, ?_, ?_, ?_⟩
      · intro j hj
        simp only [T, Tp, Tr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hj
        rw [hδ_eq_h j, hh_uv, hh_uv]
        have hu_eq : ufun (j.val + 1) - ufun j.val = 0 := by
          dsimp only [ufun]
          by_cases h1 : j.val < Lp
          · rw [hx_s.2.1 (j.val + 1) (by omega) (by omega), hx_s.2.1 j.val (by omega) (by omega)]; ring
          · have h2 : Lp + Mp < j.val := by omega
            rw [hx_s.2.2.1 (j.val + 1) (by omega) (by omega), hx_s.2.2.1 j.val (by omega) h2]; ring
        have hv_eq : vfun (j.val + 1) - vfun j.val = 0 := by
          dsimp only [vfun]
          by_cases h1 : j.val < Lr
          · rw [hz_s.2.1 (j.val + 1) (by omega) (by omega), hz_s.2.1 j.val (by omega) (by omega)]; ring
          · have h2 : Lr + Mr < j.val := by omega
            rw [hz_s.2.2.1 (j.val + 1) (by omega) (by omega), hz_s.2.2.1 j.val (by omega) h2]; ring
        linarith
      · have hTp_c : Tp.card ≤ 9 := by
          have hinj : Set.InjOn Fin.val (Tp : Set (Fin w)) := fun _ _ _ _ h => Fin.ext h
          calc Tp.card = (Tp.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc Lp (Lp + Mp)).card := by
                refine Finset.card_le_card fun x hx => ?_
                simp only [Tp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_Icc] at hx ⊢
                rcases hx with ⟨j, hj, rfl⟩; exact hj
            _ = Mp + 1 := by rw [Nat.card_Icc]; omega
            _ ≤ 9 := by omega
        have hTr_c : Tr.card ≤ 9 := by
          have hinj : Set.InjOn Fin.val (Tr : Set (Fin w)) := fun _ _ _ _ h => Fin.ext h
          calc Tr.card = (Tr.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc Lr (Lr + Mr)).card := by
                refine Finset.card_le_card fun x hx => ?_
                simp only [Tr, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_Icc] at hx ⊢
                rcases hx with ⟨j, hj, rfl⟩; exact hj
            _ = Mr + 1 := by rw [Nat.card_Icc]; omega
            _ ≤ 9 := by omega
        calc T.card ≤ Tp.card + Tr.card := Finset.card_union_le _ _
          _ ≤ 309 := by omega
      · intro j _
        rw [hδ_eq_h j, hh_uv, hh_uv]
        have hu1 := hx_s.2.2.2 (j.val + 1) (by omega)
        have hu0 := hx_s.2.2.2 j.val (by omega)
        have hv1 := hz_s.2.2.2 (j.val + 1) (by omega)
        have hv0 := hz_s.2.2.2 j.val (by omega)
        have hF_ge : 1300 * (b : ℤ) ≤ (F : ℤ) := by exact_mod_cast hF_spec.2.1
        rw [abs_lt] at hu1 hu0 hv1 hv0 ⊢
        constructor <;> linarith
      · intro j1 hj1 j2 hj2
        simp only [T, Tp, Tr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hF_ge := hF_spec.2.1
        rcases hj1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hj2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega
  -- Step 4: Since `δfun j = 0` for all `j : Fin w` and `hfun 0 = 0`, by induction `hfun j = 0` for all `j ≤ w`,
  -- hence `sortedMarks x1 = sortedMarks z1`, hence `Mx = Mz`!
  have hh_all_zero : ∀ j ≤ w, hfun j = 0 := by
    intro j
    induction j with
    | zero => intro _; simp [hfun, markAt]
    | succ j ih =>
      intro hj
      have h0 := hδ_all_zero ⟨j, by omega⟩
      rw [hδ_eq_h ⟨j, by omega⟩] at h0
      dsimp only at h0
      have hprev := ih (by omega)
      omega
  have hsort_eq : sortedMarks hq hb x1 = sortedMarks hq hb z1 := by
    have hlen_x : (sortedMarks hq hb x1).length = w := Finset.length_sort (· ≤ ·)
    have hlen_z : (sortedMarks hq hb z1).length = w := by
      show (Mz.sort (· ≤ ·)).length = w; rw [Finset.length_sort, ← hw_eq]
    refine List.ext_getElem (by omega) fun idx h1 h2 => ?_
    have h0 := hh_all_zero (idx + 1) (by omega)
    simp only [hfun, markAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h0
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h0
    omega
  ext a
  rw [← Finset.mem_sort (r := (· ≤ ·)) (s := Mx), ← Finset.mem_sort (r := (· ≤ ·)) (s := Mz)]
  dsimp only [sortedMarks] at hsort_eq
  rw [hsort_eq]

end Lemma6

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
