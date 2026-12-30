import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.ProductCode
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Doubling

/-!
# Theorem 2 (sharpness of the coordinate-norm bounds) and Proposition 1(b)

* `sharp_norm`: Theorem 2(a), `N⁽ⁱ⁾ = 2R + ⌈w/2⌉ - t` is attained;
* `max_norm`: the maximum norm of a multiplicity-`t` coordinate is exactly `3R + 1 - t`;
* `sharp_norm_dist`: Theorem 2(b), attained with `d_min = 3 ≥ R - t` when `R - t ≤ 3`;
* `doubling_counterexample`: Proposition 1(b).
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

namespace PC

variable (P : PC)

theorem coveringRadius_le (ht : 0 < P.t) (V : ℕ)
    (h : ∀ X, min (dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 0) X)
      (dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 1) X) ≤ V) :
    coveringRadius P.code ≤ V := by
  rw [← covR_eq]
  obtain ⟨X, hX⟩ := exists_rho_eq_covR (P.code : Set (Fin P.len → ZMod 2))
  rw [← hX, rho_eq_min (P.nonconst ht)]
  exact h X

theorem le_coveringRadius (ht : 0 < P.t) (X : Fin P.len → ZMod 2) :
    min (dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 0) X)
      (dS (half (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) 1) X) ≤ coveringRadius P.code := by
  rw [← covR_eq, ← rho_eq_min (P.nonconst ht)]
  exact rho_le_covR _ _

theorem normAt_eq (ht : 0 < P.t) (V : ℕ)
    (h : ∀ X, nsum (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) X ≤ V)
    (u : Fin P.len → ZMod 2) (hu : nsum (P.code : Set (Fin P.len → ZMod 2)) (P.i0 ht) u = V) :
    normAt P.code (P.i0 ht) = V := by
  rw [← gNorm_eq_normAt, gNorm_eq (P.nonconst ht) (u := u) (fun X => hu ▸ h X), hu]

end PC

/-- The family `C_prod(r, t, w) ⊕ Rep_{2s}` for `w ∈ {2r, 2r + 1}`, `1 ≤ t < r`. -/
theorem product_family (t r s w : ℕ) (ht : 1 ≤ t) (htr : t < r) (hw : w = 2 * r ∨ w = 2 * r + 1) :
    ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
      FullSupport C ∧ coveringRadius C = r + s ∧ (repClass C i).card = t ∧
        localMinWeight C i = w ∧ normAt C i = ((w + r - t + 2 * s : ℕ) : ℕ∞) ∧
        (s = 0 → (∀ c ∈ C, c ≠ 0 → 3 ≤ weight c) ∧ ∃ c ∈ C, weight c = 3) := by
  let P : PC := ⟨t, w - t, r - t, s⟩
  have ht' : 0 < P.t := ht
  have hm : 0 < P.m := by show 0 < w - t; omega
  have hL : 0 < P.L := by show 0 < r - t; omega
  have hPt : P.t = t := rfl
  have hPm : P.m = w - t := rfl
  have hPL : P.L = r - t := rfl
  have hPs : P.s = s := rfl
  refine ⟨P.len, P.code, P.i0 ht', P.full_support ht' hm hL, ?_, P.card_repClass ht' hm hL, ?_,
    ?_, ?_⟩
  · apply le_antisymm
    · apply P.coveringRadius_le ht'
      intro X
      obtain ⟨A, a, b, z, hA, ha, hb, hz, h0, h1⟩ := P.profile ht' X
      rw [h0, h1]
      rw [hPt, hPm, hPL, hPs] at *
      omega
    · obtain ⟨X, h0, h1⟩ := P.witness ht' (a := r) (b := 0) (by rw [hPm]; omega) (Nat.zero_le _)
      have := P.le_coveringRadius ht' X
      rw [h0, h1] at this
      rw [hPt, hPm, hPs] at this
      omega
  · rw [P.localMinWeight_eq ht']; show t + (w - t) = w; omega
  · obtain ⟨W, w0, w1⟩ := P.witness ht' (a := 0) (b := P.L) (Nat.zero_le _) le_rfl
    refine P.normAt_eq ht' _ (fun X => ?_) W ?_
    · obtain ⟨A, a, b, z, hA, ha, hb, hz, h0, h1⟩ := P.profile ht' X
      unfold nsum
      rw [h0, h1]
      rw [hPt, hPm, hPL, hPs] at *
      omega
    · unfold nsum
      rw [w0, w1, hPt, hPm, hPL, hPs]
      omega
  · intro hs
    refine ⟨fun c hc hne => P.three_le_weight ht' hs (by show 3 ≤ t + (w - t); omega) hc hne,
      P.cPair ⟨0, hm⟩ ⟨0, hL⟩, P.cPair_mem _ _, ?_⟩
    rw [PC.weight_split]
    simp only [PC.cPair, PC.bl_word, PC.al_word, PC.be_word, PC.ga_word, PC.rp_word, ws_zero,
      ws_single]

/-- **Theorem 2(a).**  For `1 ≤ t < R` and `2t + 3 ≤ w ≤ 2R + 1` there is a full-support
binary linear code of covering radius `R` with a coordinate `i` of exact multiplicity `t`, local
minimum weight `w_i = w` and `N⁽ⁱ⁾ = 2R + ⌈w/2⌉ - t`. -/
theorem sharp_norm (R t w : ℕ) (ht : 1 ≤ t) (htR : t < R) (hw : 2 * t + 3 ≤ w)
    (hw' : w ≤ 2 * R + 1) :
    ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
      FullSupport C ∧ coveringRadius C = R ∧ (repClass C i).card = t ∧
        localMinWeight C i = w ∧ normAt C i = ((2 * R + (w + 1) / 2 - t : ℕ) : ℕ∞) := by
  obtain ⟨n, C, i, h1, h2, h3, h4, h5, -⟩ :=
    product_family t (w / 2) (R - w / 2) w ht (by omega) (by omega)
  refine ⟨n, C, i, h1, by rw [h2]; omega, h3, h4, by rw [h5]; congr 1; omega⟩

/-- **Theorem 2(a), extremal value.**  Over full-support binary linear codes of covering radius
`R`, the largest norm of a coordinate of multiplicity `t` (`1 ≤ t < R`) is exactly `3R + 1 - t`. -/
theorem max_norm (R t : ℕ) (ht : 1 ≤ t) (htR : t < R) :
    (∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n), FullSupport C →
        coveringRadius C = R → (repClass C i).card = t →
        normAt C i ≤ ((3 * R + 1 - t : ℕ) : ℕ∞)) ∧
      ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
        FullSupport C ∧ coveringRadius C = R ∧ (repClass C i).card = t ∧
          normAt C i = ((3 * R + 1 - t : ℕ) : ℕ∞) := by
  refine ⟨fun n C i hC hR hT => ?_, ?_⟩
  · have := normAt_le_three C hC i
    rw [hR, hT] at this
    exact this.trans (by rw [max_eq_right (by omega)])
  · obtain ⟨n, C, i, h1, h2, h3, -, h5⟩ := sharp_norm R t (2 * R + 1) ht htR (by omega) le_rfl
    exact ⟨n, C, i, h1, h2, h3, by rw [h5]; congr 1; omega⟩

/-- **Theorem 2(b).**  If `R - t ≤ 3`, the maximum `3R + 1 - t` is attained by a code of
minimum distance exactly `3` (so `d_min = 3 ≥ R - t`). -/
theorem sharp_norm_dist (R t : ℕ) (ht : 1 ≤ t) (htR : t < R) (hL : R - t ≤ 3) :
    ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
      FullSupport C ∧ coveringRadius C = R ∧ (repClass C i).card = t ∧
        normAt C i = ((3 * R + 1 - t : ℕ) : ℕ∞) ∧ (∀ c ∈ C, c ≠ 0 → 3 ≤ weight c) ∧
        (∃ c ∈ C, weight c = 3) ∧ R - t ≤ 3 := by
  obtain ⟨n, C, i, h1, h2, h3, -, h5, h6⟩ :=
    product_family t R 0 (2 * R + 1) ht htR (Or.inr rfl)
  obtain ⟨h7, h8⟩ := h6 rfl
  exact ⟨n, C, i, h1, by rw [h2]; rfl, h3, by rw [h5]; congr 1; omega, h7, h8, hL⟩

/-- **Proposition 1(b).**  For every `R ≥ 3` there is a full-support binary linear code `C` of
covering radius `R` with `N⁽ⁱ⁾(C) = 3R - 2` whose doubling at `i` keeps the covering radius `R`
and has both twins of norm `3R - 1 > 2R + 1` (so both are unacceptable). -/
theorem doubling_counterexample (R : ℕ) (hR : 3 ≤ R) :
    ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n),
      FullSupport C ∧ coveringRadius C = R ∧ normAt C i = ((3 * R - 2 : ℕ) : ℕ∞) ∧
        coveringRadius (doubled C i) = R ∧
        normAt (doubled C i) (Fin.castSucc i) = ((3 * R - 1 : ℕ) : ℕ∞) ∧
        normAt (doubled C i) (Fin.last n) = ((3 * R - 1 : ℕ) : ℕ∞) ∧
        ¬ Acceptable (doubled C i) (Fin.castSucc i) ∧ ¬ Acceptable (doubled C i) (Fin.last n) := by
  let P : PC := ⟨1, 2 * R - 1, R - 2, 0⟩
  have ht' : 0 < P.t := Nat.one_pos
  have hm : 0 < P.m := by show 0 < 2 * R - 1; omega
  have hL : 0 < P.L := by show 0 < R - 2; omega
  have hPt : P.t = 1 := rfl
  have hPm : P.m = 2 * R - 1 := rfl
  have hPL : P.L = R - 2 := rfl
  have hPs : P.s = 0 := rfl
  have hC := P.full_support ht' hm hL
  have hR1 : coveringRadius P.code = R := by
    apply le_antisymm
    · apply P.coveringRadius_le ht'
      intro X
      obtain ⟨A, a, b, z, hA, ha, hb, hz, h0, h1⟩ := P.profile ht' X
      rw [h0, h1]
      rw [hPt, hPm, hPL, hPs] at *
      omega
    · obtain ⟨X, h0, h1⟩ := P.witness ht' (a := R) (b := 0) (by rw [hPm]; omega) (Nat.zero_le _)
      have := P.le_coveringRadius ht' X
      rw [h0, h1, hPt, hPm, hPs] at this
      omega
  have hN : normAt P.code (P.i0 ht') = ((3 * R - 2 : ℕ) : ℕ∞) := by
    obtain ⟨W, w0, w1⟩ := P.witness ht' (a := 0) (b := P.L) (Nat.zero_le _) le_rfl
    refine P.normAt_eq ht' _ (fun X => ?_) W ?_
    · obtain ⟨A, a, b, z, hA, ha, hb, hz, h0, h1⟩ := P.profile ht' X
      unfold nsum
      rw [h0, h1]
      rw [hPt, hPm, hPL, hPs] at *
      omega
    · unfold nsum
      rw [w0, w1, hPt, hPm, hPL, hPs]
      omega
  have hND : ∀ k, (k = Fin.castSucc (P.i0 ht') ∨ k = Fin.last P.len) →
      normAt (doubled P.code (P.i0 ht')) k = ((3 * R - 1 : ℕ) : ℕ∞) := by
    intro k hk
    rw [normAt_doubled P.code (P.i0 ht') hC hk, hN]
    have : 3 * R - 1 = (3 * R - 2) + 1 := by omega
    rw [this]; push_cast; rfl
  have hRD : coveringRadius (doubled P.code (P.i0 ht')) = R := by
    apply le_antisymm
    · rw [← covR_eq]
      obtain ⟨X, hX⟩ := exists_rho_eq_covR
        (doubled P.code (P.i0 ht') : Set (Fin (P.len + 1) → ZMod 2))
      rw [← hX]
      have hD := nonconst_doubled P.code (P.i0 ht') (Or.inl rfl) (P.nonconst ht')
      have e0 := rho_le_half hD.1 X
      have e1 := rho_le_half hD.2 X
      rw [dS_half_doubled P.code (P.i0 ht') (Or.inl rfl) (P.nonconst ht').1] at e0
      rw [dS_half_doubled P.code (P.i0 ht') (Or.inl rfl) (P.nonconst ht').2] at e1
      obtain ⟨A, a, b, z, hA, ha, hb, hz, h0, h1⟩ := P.profile ht' (Fin.init X)
      rw [h0] at e0
      rw [h1] at e1
      rw [hPt, hPm, hPL, hPs] at *
      rcases zmod2_cases (X (Fin.last P.len)) with hx | hx <;>
        simp only [hx, if_true, if_false, show (0 : ZMod 2) ≠ 1 by decide,
          show (1 : ZMod 2) ≠ 0 by decide] at e0 e1 <;> omega
    · have := (coveringRadius_doubled P.code (P.i0 ht') hC (3 * R - 2) hN).1
      rw [hR1] at this; exact this
  have hbad : ∀ k, (k = Fin.castSucc (P.i0 ht') ∨ k = Fin.last P.len) →
      ¬ Acceptable (doubled P.code (P.i0 ht')) k := by
    intro k hk h
    unfold Acceptable at h
    rw [hND k hk, hRD] at h
    have : ((3 * R - 1 : ℕ) : ℕ∞) ≤ ((2 * R + 1 : ℕ) : ℕ∞) := by push_cast; exact h
    have := ENat.natCast_le_natCast.1 this
    omega
  exact ⟨P.len, P.code, P.i0 ht', hC, hR1, hN, hRD, hND _ (Or.inl rfl), hND _ (Or.inr rfl),
    hbad _ (Or.inl rfl), hbad _ (Or.inr rfl)⟩

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
