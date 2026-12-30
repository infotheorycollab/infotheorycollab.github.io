import InfoTheory.Bridge.ContinuityAndShearer

/-! Conditional random-subset Shearer for finite observations of a common law. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

def H (P : ProbDist Ω) (x : Ω → A) := shannonEntropy (P.map x)

def pair (x : Ω → A) (y : Ω → B) (w : Ω) := (x w, y w)

def given (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) :=
  H P (pair x y) - H P y

theorem H_le (P : ProbDist Ω) {x : Ω → A} {y : Ω → B}
    (h : ∀ i j, y i = y j → x i = x j) : H P x ≤ H P y := by
  classical
  haveI : Nonempty Ω := by
    by_contra! ha
    simpa using P.sum_one
  let d (b : B) := if hb : ∃ w, y w = b then x hb.choose else x (Classical.arbitrary Ω)
  have hd : d ∘ y = x := by
    funext w
    simp only [Function.comp_apply, d, dif_pos (show ∃ i, y i = y w from ⟨w, rfl⟩)]
    exact h _ _ (Exists.choose_spec (show ∃ i, y i = y w from ⟨w, rfl⟩))
  have u := shannonEntropy_map_le d (P.map y)
  rw [map_comp_eq, hd] at u
  exact u

theorem H_eq (P : ProbDist Ω) {x : Ω → A} {y : Ω → B}
    (h : ∀ i j, x i = x j ↔ y i = y j) : H P x = H P y :=
  le_antisymm (H_le P fun i j => (h i j).mpr) (H_le P fun i j => (h i j).mp)

theorem H_sub (P : ProbDist Ω) {x : Ω → A} {y : Ω → B} {z : Ω → C} {u : Ω → D}
    (hx : ∀ i j, x i = x j → z i = z j)
    (hy : ∀ i j, y i = y j → z i = z j)
    (hu : ∀ i j, x i = x j → y i = y j → u i = u j) :
    H P u + H P z ≤ H P x + H P y := by
  have t := condMutualInfo_nonneg (P.map (pair x (pair y z)))
  unfold condMutualInfo at t
  simp only [map_comp_eq, Function.comp_def, pair] at t
  change 0 ≤ H P (pair x z) + H P (pair y z) - H P (pair x (pair y z)) - H P z at t
  have a : H P (pair x z) ≤ H P x := H_le P fun i j h => Prod.ext h (hx i j h)
  have b : H P (pair y z) ≤ H P y := H_le P fun i j h => Prod.ext h (hy i j h)
  have c : H P u ≤ H P (pair x (pair y z)) :=
    H_le P fun i j h => hu i j (congrArg Prod.fst h) (congrArg (fun v => v.2.1) h)
  linarith

theorem given_nonneg (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) : 0 ≤ given P x y :=
  sub_nonneg.mpr (H_le P fun _ _ h => congrArg Prod.snd h)

theorem given_le (P : ProbDist Ω) (x : Ω → A) {y : Ω → B} {z : Ω → C}
    (h : ∀ i j, y i = y j → z i = z j) : given P x y ≤ given P x z := by
  unfold given
  have t : H P (pair x y) + H P z ≤ H P (pair x z) + H P y :=
    H_sub P (fun _ _ e => congrArg Prod.snd e) h
      (fun _ _ e f => Prod.ext (congrArg (@Prod.fst A C) e) f)
  linarith

theorem H_word [Nonempty G] (P : ProbDist Ω) (x : Ω → Fin n → G) :
    H P x ≤ n * log2 (Fintype.card G) := by
  have t := shannonEntropy_le_log2_card (P.map x)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc] at t
  exact t

def pick (x : Ω → Fin n → G) (s : Finset (Fin n)) (w : Ω) (i : s) := x w i

omit [Fintype Ω] [Fintype G] in
theorem pick_eq (x : Ω → Fin n → G) (s : Finset (Fin n)) (i j : Ω) :
    pick x s i = pick x s j ↔ ∀ k ∈ s, x i k = x j k :=
  ⟨fun h k hk => congrFun h ⟨k,hk⟩, fun h => funext fun k => h _ k.2⟩

theorem conditional_polymatroid (P : ProbDist Ω) (x : Ω → Fin n → G) (y : Ω → A) :
    IsPolymatroid n (fun s => given P (pick x s) y) := by
  simp only [IsPolymatroid, given]
  constructor
  · apply sub_eq_zero.mpr
    apply H_eq
    simp [pair, pick_eq]
  constructor
  · intro s t h
    gcongr
    apply H_le
    simp only [pair, Prod.mk.injEq, pick_eq]
    exact fun _ _ e => ⟨fun k hk => e.1 k (h hk), e.2⟩
  · intro s t
    let f := fun a => pair (pick x a) y
    have b : H P (f (s ∪ t)) + H P (f (s ∩ t)) ≤ H P (f s) + H P (f t) := by
      apply H_sub <;> simp only [f, pair, Prod.mk.injEq, pick_eq,
        Finset.mem_union, Finset.mem_inter]
      · exact fun _ _ e => ⟨fun k hk => e.1 k hk.1, e.2⟩
      · exact fun _ _ e => ⟨fun k hk => e.1 k hk.2, e.2⟩
      · exact fun _ _ a b => ⟨fun k hk => hk.elim (a.1 k) (b.1 k), a.2⟩
    unfold f at b
    linarith

/-- The sampler may be arbitrarily correlated across coordinates. -/
theorem random_subset (P : ProbDist Ω) (x : Ω → Fin n → G) (y : Ω → A)
    (R : ProbDist B) (s : B → Finset (Fin n)) (a : ℝ)
    (h : ∀ i, a ≤ ∑ b, if i ∈ s b then R.pmf b else 0) :
    a * given P x y ≤ ∑ b, R.pmf b * given P (pick x (s b)) y := by
  have t := polymatroid_shearer_weighted (conditional_polymatroid P x y) s R.pmf R.nonneg a h
  have e : H P (pair (pick x Finset.univ) y) = H P (pair x y) := by
    apply H_eq
    simp only [pair, Prod.mk.injEq, pick_eq, Finset.mem_univ, forall_true_left]
    exact fun _ _ => and_congr funext_iff.symm Iff.rfl
  simp only [given, e] at t
  exact t

run_cmd do
  for result in #[``H_le, ``H_eq, ``H_sub, ``given_nonneg, ``given_le, ``H_word, ``pick_eq, ``conditional_polymatroid, ``random_subset] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
