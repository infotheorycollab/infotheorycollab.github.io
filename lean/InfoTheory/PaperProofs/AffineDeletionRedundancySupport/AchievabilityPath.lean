import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.MarkerAlgebra

/-!
# Monotone Alignment Paths for Deletion-Code Achievability

Converts any common subsequence `HasCommonSubseq x y (n - t)` into a monotone lattice path
`P : Fin (n + t + 1) → ℕ × ℕ` from `(0, 0)` to `(n, n)` with `n - t` diagonal matching steps
and `2 t` non-diagonal (deletion) steps, proving:
- `exists_alignPath`: construction of `P` from `HasCommonSubseq x y (n - t)`.
- `card_disjoint_intervals_with_nondiag_le`: at most `2 t` pairwise-disjoint step intervals
  can each contain a non-diagonal step.
- `clean_span_eq_shift`: a clean span `[a, b)` matches `x` to `y` at constant shift `|c| ≤ t`.
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators

/-- A monotone alignment path of length `n + t` between two length-`n` binary words `x, y`,
taking `n - t` diagonal matching steps and `2t` horizontal/vertical deletion steps. -/
structure AlignPath {n : ℕ} (x y : Fin n → ZMod 2) (t : ℕ) where
  pos : Fin (n + t + 1) → ℕ × ℕ
  start_eq : pos 0 = (0, 0)
  end_eq : pos (Fin.last (n + t)) = (n, n)
  step : ∀ k : Fin (n + t),
    let a := (pos k.castSucc).1
    let b := (pos k.castSucc).2
    let a' := (pos k.succ).1
    let b' := (pos k.succ).2
    (a' = a + 1 ∧ b' = b + 1 ∧ ∃ (ha : a < n) (hb : b < n), x ⟨a, ha⟩ = y ⟨b, hb⟩) ∨
    (a' = a + 1 ∧ b' = b) ∨
    (a' = a ∧ b' = b + 1)

namespace AlignPath

variable {n t : ℕ} {x y : Fin n → ZMod 2}

def isDiag (P : AlignPath x y t) (k : Fin (n + t)) : Prop :=
  (P.pos k.succ).1 = (P.pos k.castSucc).1 + 1 ∧
  (P.pos k.succ).2 = (P.pos k.castSucc).2 + 1

instance (P : AlignPath x y t) (k : Fin (n + t)) : Decidable (P.isDiag k) :=
  inferInstanceAs (Decidable (_ ∧ _))

def disp (P : AlignPath x y t) (k : Fin (n + t + 1)) : ℤ :=
  ((P.pos k).1 : ℤ) - ((P.pos k).2 : ℤ)

theorem fst_mono (P : AlignPath x y t) : Monotone (fun k => (P.pos k).1) := by
  refine Fin.monotone_iff_le_succ.mpr fun k => ?_
  rcases P.step k with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem snd_mono (P : AlignPath x y t) : Monotone (fun k => (P.pos k).2) := by
  refine Fin.monotone_iff_le_succ.mpr fun k => ?_
  rcases P.step k with ⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

theorem fst_le_n (P : AlignPath x y t) (k : Fin (n + t + 1)) : (P.pos k).1 ≤ n := by
  calc (P.pos k).1 ≤ (P.pos (Fin.last (n + t))).1 := P.fst_mono (Fin.le_last k)
    _ = n := by rw [P.end_eq]

theorem snd_le_n (P : AlignPath x y t) (k : Fin (n + t + 1)) : (P.pos k).2 ≤ n := by
  calc (P.pos k).2 ≤ (P.pos (Fin.last (n + t))).2 := P.snd_mono (Fin.le_last k)
    _ = n := by rw [P.end_eq]

theorem sum_eq_diag_add (P : AlignPath x y t) (k : Fin (n + t)) :
    ((P.pos k.succ).1 + (P.pos k.succ).2) - ((P.pos k.castSucc).1 + (P.pos k.castSucc).2) =
      if P.isDiag k then 2 else 1 := by
  rcases P.step k with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : P.isDiag k := ⟨h1, h2⟩
    rw [if_pos hd]; omega
  · have hd : ¬ P.isDiag k := fun ⟨_, h⟩ => by omega
    rw [if_neg hd]; omega
  · have hd : ¬ P.isDiag k := fun ⟨h, _⟩ => by omega
    rw [if_neg hd]; omega

theorem card_nondiag_eq (P : AlignPath x y t) (ht : t ≤ n) :
    (Finset.univ.filter (fun k : Fin (n + t) => ¬ P.isDiag k)).card = 2 * t := by
  have htel : ∀ m : ℕ, (hm : m ≤ n + t) →
      (P.pos ⟨m, by omega⟩).1 + (P.pos ⟨m, by omega⟩).2 =
        ∑ k ∈ (Finset.univ : Finset (Fin (n + t))).filter (fun k => k.1 < m),
          if P.isDiag k then 2 else 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (n + t + 1)) = 0 := rfl
      rw [h0, P.start_eq]
      simp
    | succ m ih =>
      intro hm
      have hfilt : (Finset.univ : Finset (Fin (n + t))).filter (fun k => k.1 < m + 1) =
          insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin (n + t))).filter (fun k => k.1 < m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, by omega⟩ : Fin (n + t)) ∉
          (Finset.univ : Finset (Fin (n + t))).filter (fun k => k.1 < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
      have hstep := P.sum_eq_diag_add ⟨m, by omega⟩
      have h1 : (P.pos (⟨m, by omega⟩ : Fin (n + t)).castSucc).1 ≤ (P.pos (⟨m, by omega⟩ : Fin (n + t)).succ).1 :=
        P.fst_mono (Fin.castSucc_le_succ _)
      have h2 : (P.pos (⟨m, by omega⟩ : Fin (n + t)).castSucc).2 ≤ (P.pos (⟨m, by omega⟩ : Fin (n + t)).succ).2 :=
        P.snd_mono (Fin.castSucc_le_succ _)
      have hca : (⟨m, by omega⟩ : Fin (n + t)).castSucc = ⟨m, by omega⟩ := rfl
      have hsu : (⟨m, by omega⟩ : Fin (n + t)).succ = ⟨m + 1, by omega⟩ := rfl
      rw [hca, hsu] at hstep h1 h2
      omega
  have hall := htel (n + t) le_rfl
  have hlast : (⟨n + t, by omega⟩ : Fin (n + t + 1)) = Fin.last (n + t) := rfl
  rw [hlast, P.end_eq] at hall
  have hfull : (Finset.univ : Finset (Fin (n + t))).filter (fun k => k.1 < n + t) = Finset.univ := by
    ext k; simp [k.2]
  rw [hfull] at hall
  let D := Finset.univ.filter (fun k : Fin (n + t) => P.isDiag k)
  let N := Finset.univ.filter (fun k : Fin (n + t) => ¬ P.isDiag k)
  have hsum_val : (∑ k : Fin (n + t), if P.isDiag k then 2 else 1) = 2 * D.card + N.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm D.card 2]
  have htot : D.card + N.card = n + t := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : D ∪ N = Finset.univ := by ext k; simp [D, N, em]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum_eq : n + n = 2 * D.card + N.card := by
    rw [hall, hsum_val]
  change N.card = 2 * t
  omega

/-- Every vertex has `|disp k| ≤ t`. -/
theorem disp_abs_le (P : AlignPath x y t) (ht : t ≤ n) (k : Fin (n + t + 1)) :
    |P.disp k| ≤ (t : ℤ) := by
  -- Bound: #horiz ≤ t and #vert ≤ t! Even simpler: a + b ≤ 2 * k and 2n - (a + b) ≤ 2 * (n + t - k),
  -- wait: a ≤ k and b ≤ k, and n - a ≤ n + t - k and n - b ≤ n + t - k!
  have hle_k : ∀ j : Fin (n + t + 1), (P.pos j).1 ≤ j.1 ∧ (P.pos j).2 ≤ j.1 := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have h0 : (⟨0, hj⟩ : Fin (n + t + 1)) = 0 := rfl
      rw [h0, P.start_eq]; simp
    | succ j ih =>
      have hprev := ih (by omega)
      dsimp only at hprev
      have hst := P.step ⟨j, by omega⟩
      have hca : (⟨j, by omega⟩ : Fin (n + t)).castSucc = ⟨j, by omega⟩ := rfl
      have hsu : (⟨j, by omega⟩ : Fin (n + t)).succ = ⟨j + 1, hj⟩ := rfl
      rw [hca, hsu] at hst
      rcases hst with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hge_k : ∀ j : Fin (n + t + 1), n - (P.pos j).1 ≤ (n + t) - j.1 ∧ n - (P.pos j).2 ≤ (n + t) - j.1 := by
    intro ⟨j, hj⟩
    have hdiff : ∀ d : ℕ, (hd : d ≤ n + t) →
        n - (P.pos ⟨n + t - d, by omega⟩).1 ≤ d ∧ n - (P.pos ⟨n + t - d, by omega⟩).2 ≤ d := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlast : (⟨n + t - 0, by omega⟩ : Fin (n + t + 1)) = Fin.last (n + t) := by
          apply Fin.ext; simp
        rw [hlast, P.end_eq]; simp
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hidx : (⟨n + t - (d + 1), by omega⟩ : Fin (n + t)).succ = ⟨n + t - d, by omega⟩ := by
          apply Fin.ext; simp; omega
        have hca : (⟨n + t - (d + 1), by omega⟩ : Fin (n + t)).castSucc = ⟨n + t - (d + 1), by omega⟩ := rfl
        have hst := P.step ⟨n + t - (d + 1), by omega⟩
        rw [hidx, hca] at hst
        rcases hst with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by omega, by omega⟩
    have hres := hdiff (n + t - j) (by omega)
    have heq : n + t - (n + t - j) = j := by omega
    simpa [heq] using hres
  have h1 := hle_k k
  have h2 := hge_k k
  have ha := P.fst_le_n k
  have hb := P.snd_le_n k
  unfold disp
  rw [abs_le]
  omega

theorem disp_const_of_diag (P : AlignPath x y t) (k : Fin (n + t)) (hd : P.isDiag k) :
    P.disp k.succ = P.disp k.castSucc := by
  unfold disp
  rcases hd with ⟨h1, h2⟩
  omega

/-- For any `a < n`, there is a unique step `k` where the first coordinate advances from `a` to `a + 1`. -/
theorem exists_stepOfX (P : AlignPath x y t) (a : ℕ) (ha : a < n) :
    ∃ k : Fin (n + t), (P.pos k.castSucc).1 = a ∧ (P.pos k.succ).1 = a + 1 := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j < n + t + 1, a < (P.pos ⟨j, hj⟩).1 :=
    ⟨n + t, by omega, by
      have : (⟨n + t, by omega⟩ : Fin (n + t + 1)) = Fin.last (n + t) := rfl
      rw [this, P.end_eq]; exact ha⟩
  let j₀ := Nat.find hex
  obtain ⟨hj₀, hgt⟩ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have hj0 : j₀ = 0 := by omega
    have : (⟨j₀, hj₀⟩ : Fin (n + t + 1)) = 0 := Fin.ext hj0
    rw [this, P.start_eq] at hgt
    omega
  have hprev_le : (P.pos ⟨j₀ - 1, by omega⟩).1 ≤ a := by
    by_contra hlt
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) ⟨by omega, by omega⟩
  have hgt' : a < (P.pos ⟨j₀, hj₀⟩).1 := hgt
  have hsu : (⟨j₀ - 1, by omega⟩ : Fin (n + t)).succ = ⟨j₀, hj₀⟩ := by
    apply Fin.ext; simp; omega
  have hca : (⟨j₀ - 1, by omega⟩ : Fin (n + t)).castSucc = ⟨j₀ - 1, by omega⟩ := rfl
  have hst := P.step ⟨j₀ - 1, by omega⟩
  rw [hsu, hca] at hst
  refine ⟨⟨j₀ - 1, by omega⟩, ?_⟩
  rw [hsu, hca]
  rcases hst with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨by omega, by omega⟩

noncomputable def stepOfX (P : AlignPath x y t) (a : ℕ) (ha : a < n) : Fin (n + t) :=
  (P.exists_stepOfX a ha).choose

theorem stepOfX_spec (P : AlignPath x y t) (a : ℕ) (ha : a < n) :
    (P.pos (P.stepOfX a ha).castSucc).1 = a ∧ (P.pos (P.stepOfX a ha).succ).1 = a + 1 :=
  (P.exists_stepOfX a ha).choose_spec

theorem stepOfX_strictMono (P : AlignPath x y t) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a < b) :
    P.stepOfX a ha < P.stepOfX b hb := by
  by_contra hle
  push Not at hle
  have h1 := (P.stepOfX_spec a ha).1
  have h2 := (P.stepOfX_spec b hb).2
  have hmono : (P.pos (P.stepOfX b hb).succ).1 ≤ (P.pos (P.stepOfX a ha).castSucc).1 := by
    by_cases heq : P.stepOfX b hb = P.stepOfX a ha
    · rw [heq] at h2
      have h3 := (P.stepOfX_spec a ha).2
      omega
    · have hlt : (P.stepOfX b hb).1 < (P.stepOfX a ha).1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h))
      exact P.fst_mono (show (P.stepOfX b hb).succ ≤ (P.stepOfX a ha).castSucc from by
        change (P.stepOfX b hb).1 + 1 ≤ (P.stepOfX a ha).1; omega)
  omega

/-- A span `[a, b)` (`a < b ≤ n`) is clean if every step from `stepOfX a` through `stepOfX (b-1)`
is diagonal. -/
def isCleanSpan (P : AlignPath x y t) (a b : ℕ) (ha : a < b) (hb : b ≤ n) : Prop :=
  ∀ k : Fin (n + t), P.stepOfX a (by omega) ≤ k → k ≤ P.stepOfX (b - 1) (by omega) → P.isDiag k

/-- On a clean span `[a, b)`, `x` matches `y` at a constant offset `c = disp (stepOfX a)` with `|c| ≤ t`. -/
theorem cleanSpan_match (P : AlignPath x y t) {a b : ℕ} (ha : a < b) (hb : b ≤ n)
    (hclean : P.isCleanSpan a b ha hb) :
    let c : ℤ := P.disp (P.stepOfX a (by omega)).castSucc
    ∀ i : ℕ, (hi1 : a ≤ i) → (hi2 : i < b) →
      ∃ (hy : 0 ≤ (i : ℤ) - c ∧ ((i : ℤ) - c).toNat < n),
        x ⟨i, by omega⟩ = y ⟨((i : ℤ) - c).toNat, hy.2⟩ := by
  intro c i hi1 hi2
  let k := P.stepOfX i (by omega)
  have hk_ge : P.stepOfX a (by omega) ≤ k := by
    by_cases heq : a = i
    · subst heq; exact le_rfl
    · exact le_of_lt (P.stepOfX_strictMono _ _ (by omega))
  have hk_le : k ≤ P.stepOfX (b - 1) (by omega) := by
    by_cases heq : i = b - 1
    · subst heq; exact le_rfl
    · exact le_of_lt (P.stepOfX_strictMono _ _ (by omega))
  -- Prove disp k.castSucc = c by induction from stepOfX a to k
  have hdisp_eq : ∀ d : ℕ, (hd : (P.stepOfX a (by omega)).1 + d ≤ k.1) →
      P.disp ⟨(P.stepOfX a (by omega)).1 + d, by have := k.2; omega⟩ = c := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      let j : Fin (n + t) := ⟨(P.stepOfX a (by omega)).1 + d, by have := k.2; omega⟩
      have hj_ge : P.stepOfX a (by omega) ≤ j := by
        change (P.stepOfX a (by omega)).1 ≤ (P.stepOfX a (by omega)).1 + d; omega
      have hj_le : j ≤ P.stepOfX (b - 1) (by omega) := by
        have : j ≤ k := by change j.1 ≤ k.1; dsimp [j]; omega
        exact le_trans this hk_le
      have hdiag := hclean j hj_ge hj_le
      have hstep := P.disp_const_of_diag j hdiag
      have hprev := ih (by omega)
      have hca : j.castSucc = ⟨(P.stepOfX a (by omega)).1 + d, by have := k.2; omega⟩ := rfl
      have hsu : j.succ = ⟨(P.stepOfX a (by omega)).1 + (d + 1), by have := k.2; omega⟩ := by
        apply Fin.ext; dsimp [j]; omega
      rw [hca, hsu] at hstep
      exact hstep.trans hprev
  have hkc : P.disp k.castSucc = c := by
    have h := hdisp_eq (k.1 - (P.stepOfX a (by omega)).1) (by
      change _ + _ ≤ k.1; have : (P.stepOfX a (by omega)).1 ≤ k.1 := hk_ge; omega)
    have hidx : (⟨(P.stepOfX a (by omega)).1 + (k.1 - (P.stepOfX a (by omega)).1), by
        have := k.2; omega⟩ : Fin (n + t + 1)) = k.castSucc := by
      apply Fin.ext; dsimp; have : (P.stepOfX a (by omega)).1 ≤ k.1 := hk_ge; omega
    rwa [hidx] at h
  have hk_diag : P.isDiag k := hclean k hk_ge hk_le
  have hk_fst : (P.pos k.castSucc).1 = i := (P.stepOfX_spec i (by omega)).1
  rcases P.step k with ⟨_, _, hxa, hyb, hxy⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · have hpos2 : ((P.pos k.castSucc).2 : ℤ) = (i : ℤ) - c := by
      have : ((P.pos k.castSucc).1 : ℤ) - ((P.pos k.castSucc).2 : ℤ) = c := hkc
      omega
    have hnonneg : 0 ≤ (i : ℤ) - c := by omega
    have htoNat : ((i : ℤ) - c).toNat = (P.pos k.castSucc).2 := by omega
    refine ⟨⟨hnonneg, by rw [htoNat]; exact hyb⟩, ?_⟩
    convert hxy using 2
    · apply Fin.ext; exact hk_fst.symm
    · apply Fin.ext; exact htoNat
  · exfalso; exact absurd hk_diag.2 (by omega)
  · exfalso; exact absurd hk_diag.1 (by omega)

/-- At most `2 t` pairwise-disjoint step intervals can each contain a non-diagonal step. -/
theorem card_disjoint_nondiag_le (P : AlignPath x y t) (ht : t ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℕ)
    (hdisj : Pairwise (fun i j => hi i ≤ lo j ∨ hi j ≤ lo i))
    (S : Finset ι)
    (hbad : ∀ i ∈ S, ∃ k : Fin (n + t), lo i ≤ k.1 ∧ k.1 < hi i ∧ ¬ P.isDiag k) :
    S.card ≤ 2 * t := by
  classical
  let pick : S → Fin (n + t) := fun i => (hbad i.1 i.2).choose
  have hpick_mem : ∀ i : S, pick i ∈ Finset.univ.filter (fun k : Fin (n + t) => ¬ P.isDiag k) := by
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad i.1 i.2).choose_spec.2.2⟩
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have ha := (hbad a.1 a.2).choose_spec
    have hb := (hbad b.1 b.2).choose_spec
    have hval : ((hbad a.1 a.2).choose : Fin (n + t)).1 = ((hbad b.1 b.2).choose : Fin (n + t)).1 :=
      congrArg Fin.val hab
    rcases hdisj hne' with h1 | h2 <;> omega
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
    _ ≤ (Finset.univ.filter (fun k : Fin (n + t) => ¬ P.isDiag k)).card :=
        Finset.card_le_card (fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩; exact hpick_mem i)
    _ = 2 * t := P.card_nondiag_eq ht

end AlignPath

/-- Construct a monotone alignment path from any common subsequence of length `n - t`. -/
theorem exists_alignPath {n t : ℕ} (ht : t ≤ n) {x y : Fin n → ZMod 2}
    (h : HasCommonSubseq x y (n - t)) : Nonempty (AlignPath x y t) := by
  rcases h with ⟨f, g, hf, hg, hfg⟩
  -- Build the greedy step function on state (a, b, r) with a ≤ n, b ≤ n, r ≤ n - t
  -- At each step: if r < n - t and a = f r and b = g r, advance (a+1, b+1, r+1) (diagonal);
  -- else if r < n - t and a < f r, advance (a+1, b, r) (horizontal);
  -- else if r < n - t and b < g r, advance (a, b+1, r) (vertical);
  -- else if a < n, advance (a+1, b, r); else advance (a, b+1, r).
  let next : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ⟨a, b, r⟩ =>
    if hr : r < n - t then
      if a < (f ⟨r, hr⟩).1 then (a + 1, b, r)
      else if b < (g ⟨r, hr⟩).1 then (a, b + 1, r)
      else (a + 1, b + 1, r + 1)
    else if a < n then (a + 1, b, r)
    else (a, b + 1, r)
  let state : ℕ → ℕ × ℕ × ℕ := fun k => next^[k] (0, 0, 0)
  -- Invariant at step k ≤ n + t:
  -- a ≤ n, b ≤ n, r ≤ n - t, a + b - r = k, and if hr : r < n - t then a ≤ f r and b ≤ g r.
  have hinv : ∀ k ≤ n + t,
      let (a, b, r) := state k
      a ≤ n ∧ b ≤ n ∧ r ≤ n - t ∧ r ≤ a ∧ r ≤ b ∧ a + b = k + r ∧
      (∀ hr : r < n - t, a ≤ (f ⟨r, hr⟩).1 ∧ b ≤ (g ⟨r, hr⟩).1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, rfl,
        fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hst : state (k + 1) = next (state k) := Function.iterate_succ_apply' next k (0, 0, 0)
      rw [hst]
      rcases hsk : state k with ⟨a, b, r⟩
      rw [hsk] at hprev
      dsimp only at hprev ⊢
      rcases hprev with ⟨han, hbn, hrle, hra, hrb, hab, hfgle⟩
      dsimp only [next]
      split_ifs with hr haf hbg han'
      · dsimp only
        have hfn := (f ⟨r, hr⟩).2
        have ⟨_, hbgle⟩ := hfgle hr
        exact ⟨by omega, hbn, hrle, by omega, hrb, by omega, fun _ => ⟨by omega, hbgle⟩⟩
      · dsimp only
        have hgn := (g ⟨r, hr⟩).2
        have ⟨hafle, _⟩ := hfgle hr
        exact ⟨han, by omega, hrle, hra, by omega, by omega, fun _ => ⟨hafle, by omega⟩⟩
      · dsimp only
        have hfn := (f ⟨r, hr⟩).2
        have hgn := (g ⟨r, hr⟩).2
        have ⟨hafle, hbgle⟩ := hfgle hr
        have ha_eq : a = (f ⟨r, hr⟩).1 := by omega
        have hb_eq : b = (g ⟨r, hr⟩).1 := by omega
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun hr' => ?_⟩
        have hf_lt : (f ⟨r, hr⟩).1 < (f ⟨r + 1, hr'⟩).1 :=
          hf (show (⟨r, hr⟩ : Fin (n - t)) < ⟨r + 1, hr'⟩ from by change r < r + 1; omega)
        have hg_lt : (g ⟨r, hr⟩).1 < (g ⟨r + 1, hr'⟩).1 :=
          hg (show (⟨r, hr⟩ : Fin (n - t)) < ⟨r + 1, hr'⟩ from by change r < r + 1; omega)
        exact ⟨by omega, by omega⟩
      · dsimp only
        exact ⟨by omega, hbn, hrle, by omega, hrb, by omega, fun hr' => by omega⟩
      · dsimp only
        have hr_eq : r = n - t := by omega
        have hb_lt : b < n := by omega
        exact ⟨han, by omega, hrle, hra, by omega, by omega, fun hr' => by omega⟩
  have hstrict_le : ∀ (φ : Fin (n - t) → Fin n), StrictMono φ →
      ∀ (r : Fin (n - t)), (φ r).1 ≤ r.1 + t := by
    intro φ hφ r
    have hgap : ∀ d : ℕ, (hd : r.1 + d < n - t) → (φ r).1 + d ≤ (φ ⟨r.1 + d, hd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : (φ ⟨r.1 + d, by omega⟩).1 < (φ ⟨r.1 + (d + 1), hd⟩).1 :=
          hφ (show (⟨r.1 + d, by omega⟩ : Fin (n - t)) < ⟨r.1 + (d + 1), hd⟩ from by
            change r.1 + d < r.1 + (d + 1); omega)
        omega
    have hlast := hgap (n - t - 1 - r.1) (by have := r.2; omega)
    have hlt := (φ ⟨r.1 + (n - t - 1 - r.1), by have := r.2; omega⟩).2
    have := r.2
    omega
  refine ⟨{
    pos := fun k => ((state k.1).1, (state k.1).2.1)
    start_eq := rfl
    end_eq := by
      have hend := hinv (n + t) le_rfl
      rcases hsk : state (n + t) with ⟨a, b, r⟩
      rw [hsk] at hend
      rcases hend with ⟨han, hbn, hrle, _, _, hab, hfgle⟩
      change ((state (n + t)).1, (state (n + t)).2.1) = (n, n)
      rw [hsk]
      have hr_eq : r = n - t := by
        by_contra hne
        have hr_lt : r < n - t := by omega
        have ⟨haf, hbg⟩ := hfgle hr_lt
        have hf_le := hstrict_le f hf ⟨r, hr_lt⟩
        have hg_le := hstrict_le g hg ⟨r, hr_lt⟩
        dsimp at hf_le hg_le
        omega
      have ha_eq : a = n := by omega
      have hb_eq : b = n := by omega
      rw [ha_eq, hb_eq]
    step := fun k => by
      have hprev := hinv k.1 (by omega)
      have hst : state (k.1 + 1) = next (state k.1) :=
        Function.iterate_succ_apply' next k.1 (0, 0, 0)
      change _ ∨ _ ∨ _
      rcases hsk : state k.1 with ⟨a, b, r⟩
      rw [hsk] at hprev
      rcases hprev with ⟨han, hbn, hrle, _, _, hab, hfgle⟩
      have hsucc : state k.succ.1 = next (a, b, r) := by
        change state (k.1 + 1) = _; rw [hst, hsk]
      have hca : state k.castSucc.1 = (a, b, r) := hsk
      simp only [hsucc, hca, next]
      split_ifs with hr haf hbg han'
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · have ⟨hafle, hbgle⟩ := hfgle hr
        have ha_eq : a = (f ⟨r, hr⟩).1 := by omega
        have hb_eq : b = (g ⟨r, hr⟩).1 := by omega
        have hfn := (f ⟨r, hr⟩).2
        have hgn := (g ⟨r, hr⟩).2
        refine Or.inl ⟨rfl, rfl, by omega, by omega, ?_⟩
        have hfeq : (⟨a, by omega⟩ : Fin n) = f ⟨r, hr⟩ := Fin.ext ha_eq
        have hgeq : (⟨b, by omega⟩ : Fin n) = g ⟨r, hr⟩ := Fin.ext hb_eq
        rw [hfeq, hgeq]
        exact hfg ⟨r, hr⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  }⟩

end InfoTheory.PaperProofs.AffineDeletionRedundancy
