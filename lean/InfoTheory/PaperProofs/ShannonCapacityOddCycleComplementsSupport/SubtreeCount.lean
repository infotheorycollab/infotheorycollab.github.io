import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeBridge

/-!
# Counting recursion for the coefficients of `P_k` (Theorem 2(c))

`lcF`, `nhF`, `qcF` count, without enumerating, the ordinary words, the ordinary words without a hit,
and the patterns of `Q(m, x, i, cov)` with exactly `j` stars.  `coeff_eq_count` proves that the
coefficients `[X^j] P_k` equal `famCount k R j`, which the kernel evaluates by `decide`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

variable {k : ℕ} {R : ℕ → Bool}

/-- Number of ordinary words. -/
def lcF (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, m => if k ≤ m then 1 else 2 * (lcF k f (m + 1) * lcF k f (2 * m))

/-- Number of ordinary words with no hit. -/
def nhF (k : ℕ) (R : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, x, i => if hit k [some (leafVal k R m x i)] then 0 else 1
  | f + 1, m, x, i =>
    if k ≤ m then (if hit k [some (leafVal k R m x i)] then 0 else 1) else
      nhF k R f (m + 1) x i * nhF k R f (2 * m) (2 * x) (i + dF k f (m + 1)) +
      nhF k R f (m + 1) (x + 2) i * nhF k R f (2 * m) (2 * x - 1) (i + dF k f (m + 1))

/-- Count of one branch. -/
def brC (k : ℕ) (R : ℕ → Bool) (f m a b i j : ℕ) (qr : ℕ → ℕ → ℕ → Bool → ℕ → ℕ) : ℕ :=
  if ext (m + 1) a then
    (lcF k f (2 * m) - nhF k R f (2 * m) b (i + dF k f (m + 1))) * qr (m + 1) a i true j +
      nhF k R f (2 * m) b (i + dF k f (m + 1)) * qr (m + 1) a i false j
  else
    (lcF k f (m + 1) - nhF k R f (m + 1) a i) * qr (2 * m) b (i + dF k f (m + 1)) true j +
      nhF k R f (m + 1) a i * qr (2 * m) b (i + dF k f (m + 1)) false j

/-- Number of patterns of `Q(m, x, i, cov)` with exactly `j` stars. -/
def qcF (k : ℕ) (R : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → ℕ
  | 0, _, _, _, _, j => if j = 0 then 1 else 0
  | f + 1, m, x, i, cov, j =>
    if k ≤ m then (if j = 0 then 1 else 0) else
    if cov then (if j = dF k f (2 * m) then lcF k f (m + 1) else 0)
    else brC k R f m x (2 * x) i j (qcF k R f) + brC k R f m (x + 2) (2 * x - 1) i j (qcF k R f)

/-- The coefficient count of the whole family. -/
def famCount (k : ℕ) (R : ℕ → Bool) (j : ℕ) : ℕ :=
  (if j = 0 then 1 else 0) + qcF k R k 1 1 0 false j + qcF k R k 1 2 0 false j

/-! ## Correctness -/

theorem LF_length (f : ℕ) : ∀ m x i, (LF k R f m x i).length = lcF k f m := by
  induction f with
  | zero => intro m x i; simp [LF, lcF]
  | succ f ih =>
    intro m x i
    by_cases h : k ≤ m
    · rw [LF_of_le h]; simp [lcF, h]
    · rw [LF_succ_of_lt h]
      simp only [lcF, h, if_false, List.length_append, length_prod, ih]
      ring

theorem LF_stars (f : ℕ) : ∀ m x i, ∀ w ∈ LF k R f m x i, stars w = 0 := by
  induction f with
  | zero => intro m x i w hw; simp [LF] at hw; subst hw; simp [stars]
  | succ f ih =>
    intro m x i w hw
    by_cases h : k ≤ m
    · rw [LF_of_le h] at hw; simp at hw; subst hw; simp [stars]
    · rw [LF_succ_of_lt h] at hw
      rcases List.mem_append.mp hw with hw | hw <;>
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod.mp hw
        rw [stars_append, ih _ _ _ u hu, ih _ _ _ v hv]

theorem countP_prod_nohit (A B : List (List (Option ℕ))) :
    (prod A B).countP (fun w => !hit k w) =
      A.countP (fun w => !hit k w) * B.countP (fun w => !hit k w) := by
  induction A with
  | nil => simp [prod]
  | cons u A ih =>
    have e : prod (u :: A) B = B.map (fun v => u ++ v) ++ prod A B := by simp [prod]
    rw [e, List.countP_append, ih, List.countP_map, List.countP_cons]
    cases hu : hit k u
    · simp only [Function.comp_def, hit_append, hu, Bool.false_or, Bool.not_false, if_true]
      ring
    · simp [Function.comp_def, hit_append, hu]

theorem LF_nohit (f : ℕ) : ∀ m x i,
    (LF k R f m x i).countP (fun w => !hit k w) = nhF k R f m x i := by
  induction f with
  | zero =>
    intro m x i
    simp only [LF, nhF, List.countP_singleton]
    cases hit k [some (leafVal k R m x i)] <;> rfl
  | succ f ih =>
    intro m x i
    by_cases h : k ≤ m
    · rw [LF_of_le h]
      simp only [nhF, h, if_true, List.countP_singleton]
      cases hit k [some (leafVal k R m x i)] <;> rfl
    · rw [LF_succ_of_lt h, List.countP_append, countP_prod_nohit, countP_prod_nohit]
      simp only [nhF, h, if_false, ih]

theorem countP_hit_eq (l : List (List (Option ℕ))) :
    l.countP (fun w => hit k w) = l.length - l.countP (fun w => !hit k w) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have h1 := List.countP_le_length (p := fun w => !hit k w) (l := l)
    have h2 := List.countP_le_length (p := fun w => hit k w) (l := l)
    have h3 : l.countP (fun w => hit k w) + l.countP (fun w => !hit k w) = l.length := by omega
    simp only [List.countP_cons, List.length_cons]
    cases hit k u <;> simp <;> omega

theorem sum_map_hit (l : List (List (Option ℕ))) (g : Bool → ℕ) :
    (l.map fun w => g (hit k w)).sum =
      l.countP (fun w => hit k w) * g true + l.countP (fun w => !hit k w) * g false := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases hit k u <;> simp <;> ring

theorem countP_map_app_r {l : List (List (Option ℕ))} {w : List (Option ℕ)}
    (hw : stars w = 0) (j : ℕ) :
    (l.map fun v => v ++ w).countP (fun p => stars p == j) = l.countP (fun p => stars p == j) := by
  rw [List.countP_map]
  congr 1
  funext v
  simp [stars_append, hw]

theorem countP_map_app_l {l : List (List (Option ℕ))} {w : List (Option ℕ)}
    (hw : stars w = 0) (j : ℕ) :
    (l.map fun v => w ++ v).countP (fun p => stars p == j) = l.countP (fun p => stars p == j) := by
  rw [List.countP_map]
  congr 1
  funext v
  simp [stars_append, hw]

theorem countP_single_stars (a j : ℕ) :
    [[some a]].countP (fun p => stars p == j) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj; simp [stars]
  · simp [stars, hj, Ne.symm hj]

theorem QF_count (f : ℕ) : ∀ m x i (cov : Bool) j,
    (QF k R f m x i cov).countP (fun p => stars p == j) = qcF k R f m x i cov j := by
  induction f with
  | zero =>
    intro m x i cov j
    simp only [QF, qcF]
    exact countP_single_stars _ _
  | succ f ih =>
    intro m x i cov j
    by_cases h : k ≤ m
    · rw [QF_of_le h, countP_single_stars]; simp [qcF, h]
    · cases cov with
      | true =>
        rw [QF_succ_true h, List.countP_map]
        simp only [qcF, h, if_false, if_true]
        by_cases hj : j = dF k f (2 * m)
        · rw [if_pos hj, ← LF_length (R := R) f (m + 1) (if x = 1 then 3 else 2 * m) i]
          refine List.countP_eq_length.mpr fun w hw => ?_
          simp [stars_append, LF_stars f _ _ _ w hw, stars_replicate_none, hj]
        · rw [if_neg hj]
          refine List.countP_eq_zero.mpr fun w hw => ?_
          simp [stars_append, LF_stars f _ _ _ w hw, stars_replicate_none] <;> omega
      | false =>
        rw [QF_succ_false h, List.countP_append]
        simp only [qcF, h, if_false, Bool.false_eq_true]
        congr 1 <;>
        · unfold branch brC
          split_ifs
          · rw [List.countP_flatMap, List.map_congr_left (fun w hw => by
              simp only [Function.comp_apply]
              rw [countP_map_app_r (LF_stars f _ _ _ w hw), ih])]
            rw [sum_map_hit (LF k R f _ _ _) (fun c => qcF k R f _ _ _ c j),
              countP_hit_eq, LF_length, LF_nohit]
          · rw [List.countP_flatMap, List.map_congr_left (fun w hw => by
              simp only [Function.comp_apply]
              rw [countP_map_app_l (LF_stars f _ _ _ w hw), ih])]
            rw [sum_map_hit (LF k R f _ _ _) (fun c => qcF k R f _ _ _ c j),
              countP_hit_eq, LF_length, LF_nohit]

/-- The coefficients of `P_k` are computed by `famCount`. -/
theorem coeff_eq_count (k : ℕ) (R : ℕ → Bool) (j : ℕ) : coeff k R j = famCount k R j := by
  unfold coeff famCount family
  rw [List.countP_append, List.countP_append, QF_count, QF_count]
  congr 2
  have hz : stars (List.replicate (r k) (some 0)) = 0 := stars_replicate_some _ _
  rw [List.countP_singleton, hz]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, Ne.symm hj]

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
