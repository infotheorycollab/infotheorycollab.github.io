import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SplitNoisePeeling

/-!
# The Bounded-Skip Profile Table

The dynamic program `profileBound D` produces a table `R` that dominates every transition of the
chasing procedure of Theorem 5(2).
-/

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Lower bound on the opening rate at depth `e` below the top: `5/6` at `e = 0`, else `1/3`. -/
def rateLB (e : ℕ) : ℚ := if e = 0 then 5 / 6 else 1 / 3

lemma rateLB_pos (e : ℕ) : 0 < rateLB e := by unfold rateLB; split_ifs <;> norm_num

/-- The table `R` with bound `best` dominates all transitions out of the pairs in `S`. -/
structure TableOk (S : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℚ) (best : ℚ) : Prop where
  one_le : ∀ d e, 1 ≤ R d e
  four_le : 4 ≤ best
  next : ∀ d e, S d e → ∀ e', e < e' → e' < d → 1 + R d e / rateLB e ≤ R d e'
  block : ∀ d e, S d e → ∀ e', e' < e → R d e ≤ R e e'
  bound : ∀ d e, S d e → 1 + R d e / rateLB e ≤ best

lemma profileBoundStep_fst (R : ℕ → ℕ → ℚ) (d k x y : ℕ) : (profileBoundStep R d k).1 x y =
    if x = d ∧ k < y ∧ y < d then max (R x y) (1 + R d k / rateLB k)
    else if x = k ∧ y < k then max (R x y) (R d k) else R x y := rfl

lemma tableOk_step {S : ℕ → ℕ → Prop} {R : ℕ → ℕ → ℚ} {best : ℚ} (h : TableOk S R best)
    {d k : ℕ} (hk : k < d) (hS : ∀ x y, S x y → d < x ∨ (x = d ∧ y < k)) :
    TableOk (fun x y => S x y ∨ (x = d ∧ y = k)) (profileBoundStep R d k).1
      (max best (profileBoundStep R d k).2) := by
  have hmono : ∀ x y, R x y ≤ (profileBoundStep R d k).1 x y := by
    intro x y
    rw [profileBoundStep_fst]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_rfl
  have hfix : ∀ x y, (S x y ∨ (x = d ∧ y = k)) → (profileBoundStep R d k).1 x y = R x y := by
    intro x y hxy
    rw [profileBoundStep_fst]
    rw [if_neg, if_neg]
    · rcases hxy with h1 | ⟨rfl, rfl⟩
      · rcases hS x y h1 with h2 | ⟨h2, h3⟩ <;> omega
      · omega
    · rcases hxy with h1 | ⟨rfl, rfl⟩
      · rcases hS x y h1 with h2 | ⟨h2, h3⟩ <;> omega
      · omega
  have hr : (profileBoundStep R d k).2 = 1 + R d k / rateLB k := rfl
  refine ⟨fun x y => (h.one_le x y).trans (hmono x y), h.four_le.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · rintro x y hxy e' h1 h2
    rw [hfix x y hxy]
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact (h.next x y hxy e' h1 h2).trans (hmono _ _)
    · rw [← hr]
      rw [profileBoundStep_fst]
      rw [if_pos ⟨rfl, h1, h2⟩]; exact le_max_right _ _
  · rintro x y hxy e' h1
    rw [hfix x y hxy]
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact (h.block x y hxy e' h1).trans (hmono _ _)
    · rw [profileBoundStep_fst]
      rw [if_neg (by omega), if_pos ⟨rfl, h1⟩]; exact le_max_right _ _
  · rintro x y hxy
    rw [hfix x y hxy]
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact (h.bound x y hxy).trans (le_max_left _ _)
    · rw [← hr]; exact le_max_right _ _

lemma TableOk.congr {S S' : ℕ → ℕ → Prop} {R : ℕ → ℕ → ℚ} {best : ℚ} (h : TableOk S R best)
    (hS : ∀ x y, S' x y → S x y) : TableOk S' R best :=
  ⟨h.one_le, h.four_le, fun d e hd => h.next d e (hS _ _ hd), fun d e hd => h.block d e (hS _ _ hd),
    fun d e hd => h.bound d e (hS _ _ hd)⟩

lemma tableOk_inner {D d : ℕ} {R : ℕ → ℕ → ℚ} {best : ℚ}
    (h : TableOk (fun x y => d < x ∧ x ≤ D ∧ y < x) R best) :
    ∀ k, k ≤ d → TableOk (fun x y => (d < x ∧ x ≤ D ∧ y < x) ∨ (x = d ∧ y < k))
      (profileBoundInner R best d k).1 (profileBoundInner R best d k).2 := by
  intro k
  induction k with
  | zero => intro _; exact h.congr (fun x y hxy => by rcases hxy with h | h; exact h; omega)
  | succ k ih =>
    intro hk
    have h1 := tableOk_step (ih (by omega)) (k := k) (d := d) (by omega)
      (fun x y hxy => by rcases hxy with h | h; exact Or.inl h.1; exact Or.inr h)
    exact h1.congr (fun x y hxy => by rcases hxy with h | h; exact Or.inl (Or.inl h); omega)

lemma tableOk_outer {D : ℕ} : ∀ (d : ℕ) (R : ℕ → ℕ → ℚ) (best : ℚ), d ≤ D →
    TableOk (fun x y => d < x ∧ x ≤ D ∧ y < x) R best →
    TableOk (fun x y => 0 < x ∧ x ≤ D ∧ y < x) (profileBoundOuter R best d).1
      (profileBoundOuter R best d).2 := by
  intro d
  induction d with
  | zero => intro R best _ h; exact h
  | succ d ih =>
    intro R best hd h
    refine ih _ _ (by omega) ((tableOk_inner h (d + 1) le_rfl).congr (fun x y hxy => ?_))
    by_cases hx : x = d + 1
    · right; exact ⟨hx, by omega⟩
    · left; omega

/-- **The profile table.** There is a table `R ≥ 1` dominating all chasing transitions at depths
`0 ≤ e < d ≤ D`, with `1 + R(d,e)/s_e ≤ L_D` throughout, and `L_D ≥ 4`. -/
theorem exists_profileTable (D : ℕ) : ∃ R : ℕ → ℕ → ℚ,
    TableOk (fun d e => 0 < d ∧ d ≤ D ∧ e < d) R (profileBound D) := by
  refine ⟨(profileBoundOuter (fun _ _ => 1) 4 D).1, ?_⟩
  exact tableOk_outer (D := D) D (fun _ _ => 1) 4 le_rfl
    ⟨fun _ _ => le_rfl, le_rfl, fun d e h => absurd h (by omega), fun d e h => absurd h (by omega),
      fun d e h => absurd h (by omega)⟩

lemma four_le_profileBound (D : ℕ) : 4 ≤ profileBound D := (exists_profileTable D).choose_spec.four_le

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
