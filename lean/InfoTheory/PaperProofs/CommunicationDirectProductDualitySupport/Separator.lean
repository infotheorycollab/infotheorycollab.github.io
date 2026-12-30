import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.RV

/-! Lemma 1 (separator entropy identity and conditional submodularity).

The pairs `Z i = (X_i, Y_i)`, `i : Fin k`, take values in `𝒳 × 𝒴`. A *mask* `s` selects which
`X_i` and which `Y_i` are revealed; `mtup Z s` is the revealed sub-tuple (unrevealed entries are
`none`). With 0-based indices, the paper's separator `D_i = (X_{≤i}, Y_{>i})` is `D i` (first `i`
coordinates of `X`, coordinates `≥ i` of `Y`) and its block `B_i = (X_{≤i}, Y_{≥i})` is `B (i-1)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type*} [Fintype Ω] {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] {k : ℕ}

/-- Which `X_i` (first component) and which `Y_i` (second component) are revealed. -/
abbrev Mask (k : ℕ) := (Fin k → Bool) × (Fin k → Bool)

/-- Coordinate encoder of a mask. -/
def maskCoord (s : Mask k) (i : Fin k) (z : 𝒳 × 𝒴) : Option 𝒳 × Option 𝒴 :=
  (if s.1 i then some z.1 else none, if s.2 i then some z.2 else none)

/-- The revealed sub-tuple of `(X^k, Y^k)` selected by the mask `s`. -/
def mtup (Z : Fin k → Ω → 𝒳 × 𝒴) (s : Mask k) (ω : Ω) : Fin k → Option 𝒳 × Option 𝒴 :=
  fun i => maskCoord s i (Z i ω)

def Mask.sup (s s' : Mask k) : Mask k := (fun i => s.1 i || s'.1 i, fun i => s.2 i || s'.2 i)
def Mask.inf (s s' : Mask k) : Mask k := (fun i => s.1 i && s'.1 i, fun i => s.2 i && s'.2 i)
def Mask.diff (s s' : Mask k) : Mask k := (fun i => s.1 i && !s'.1 i, fun i => s.2 i && !s'.2 i)

/-- Separator `D_j`: `X_i` for `i < j`, `Y_i` for `i ≥ j`. -/
def maskD (k j : ℕ) : Mask k := (fun i => decide (i.val < j), fun i => decide (j ≤ i.val))
/-- Block `B_j`: `X_i` for `i ≤ j`, `Y_i` for `i ≥ j`. -/
def maskB (k j : ℕ) : Mask k := (fun i => decide (i.val ≤ j), fun i => decide (j ≤ i.val))
/-- Everything revealed. -/
def maskAll (k : ℕ) : Mask k := (fun _ => true, fun _ => true)
/-- Union of the first `r+1` blocks: `X_i` for `i ≤ r`, all `Y`. -/
def maskU (k r : ℕ) : Mask k := (fun i => decide (i.val ≤ r), fun _ => true)

def restrictT (r : Mask k) (p : Fin k → Option 𝒳 × Option 𝒴) : Fin k → Option 𝒳 × Option 𝒴 :=
  fun i => (if r.1 i then (p i).1 else none, if r.2 i then (p i).2 else none)

def mergeT (p q : Fin k → Option 𝒳 × Option 𝒴) : Fin k → Option 𝒳 × Option 𝒴 :=
  fun i => ((p i).1.or (q i).1, (p i).2.or (q i).2)

lemma restrict_mtup (Z : Fin k → Ω → 𝒳 × 𝒴) (s r : Mask k) (ω : Ω) :
    restrictT r (mtup Z s ω) = mtup Z (s.inf r) ω := by
  funext i
  simp only [restrictT, mtup, maskCoord, Mask.inf]
  rcases Bool.eq_false_or_eq_true (s.1 i) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (r.1 i) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (s.2 i) with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (r.2 i) with h4 | h4 <;> simp [h1, h2, h3, h4]

lemma merge_mtup (Z : Fin k → Ω → 𝒳 × 𝒴) (s s' : Mask k) (ω : Ω) :
    mergeT (mtup Z s ω) (mtup Z s' ω) = mtup Z (s.sup s') ω := by
  funext i
  simp only [mergeT, mtup, maskCoord, Mask.sup]
  rcases Bool.eq_false_or_eq_true (s.1 i) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (s'.1 i) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (s.2 i) with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (s'.2 i) with h4 | h4 <;> simp [h1, h2, h3, h4]

lemma mtup_congr (Z : Fin k → Ω → 𝒳 × 𝒴) {s s' : Mask k} (h : s = s') :
    mtup Z s = mtup Z s' := by rw [h]

/-- Submodularity over masks, with an arbitrary extra variable `W`. -/
lemma ent_mask_submod (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {ω' : Type*} [Fintype ω']
    (W : Ω → ω') (s s' : Mask k) :
    ent P (fun ω => (W ω, mtup Z (s.sup s') ω)) + ent P (fun ω => (W ω, mtup Z (s.inf s') ω)) ≤
      ent P (fun ω => (W ω, mtup Z s ω)) + ent P (fun ω => (W ω, mtup Z s' ω)) := by
  have hsub := ent_submod P (mtup Z (s.diff s')) (mtup Z (s'.diff s))
    (fun ω => (W ω, mtup Z (s.inf s') ω))
  have hdiff1 : (s.diff s').sup (s.inf s') = s := by
    ext i <;> simp only [Mask.diff, Mask.sup, Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
      cases s.2 i <;> cases s'.2 i <;> rfl
  have hdiff2 : (s'.diff s).sup (s.inf s') = s' := by
    ext i <;> simp only [Mask.diff, Mask.sup, Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
      cases s.2 i <;> cases s'.2 i <;> rfl
  have hall : ((s.diff s').sup (s'.diff s)).sup (s.inf s') = s.sup s' := by
    ext i <;> simp only [Mask.diff, Mask.sup, Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
      cases s.2 i <;> cases s'.2 i <;> rfl
  have hd1 : (s.inf s').inf (s.diff s') = (s.diff s').inf (s.diff s') ∨ True := Or.inr trivial
  clear hd1
  have e1 : ent P (fun ω => (mtup Z (s.diff s') ω, W ω, mtup Z (s.inf s') ω)) =
      ent P (fun ω => (W ω, mtup Z s ω)) := by
    refine ent_congr P _ _ (fun q => (restrictT (s.diff s') q.2, q.1, restrictT (s.inf s') q.2))
      (fun q => (q.2.1, mergeT q.1 q.2.2)) (fun ω => ?_) (fun ω => ?_)
    · simp only [restrict_mtup]
      have h1 : s.inf (s.diff s') = s.diff s' := by
        ext i <;> simp only [Mask.diff, Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      have h2 : s.inf (s.inf s') = s.inf s' := by
        ext i <;> simp only [Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      rw [h1, h2]
    · simp only [merge_mtup, hdiff1]
  have e2 : ent P (fun ω => (mtup Z (s'.diff s) ω, W ω, mtup Z (s.inf s') ω)) =
      ent P (fun ω => (W ω, mtup Z s' ω)) := by
    refine ent_congr P _ _ (fun q => (restrictT (s'.diff s) q.2, q.1, restrictT (s.inf s') q.2))
      (fun q => (q.2.1, mergeT q.1 q.2.2)) (fun ω => ?_) (fun ω => ?_)
    · simp only [restrict_mtup]
      have h1 : s'.inf (s'.diff s) = s'.diff s := by
        ext i <;> simp only [Mask.diff, Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      have h2 : s'.inf (s.inf s') = s.inf s' := by
        ext i <;> simp only [Mask.inf] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      rw [h1, h2]
    · simp only [merge_mtup, hdiff2]
  have e3 : ent P (fun ω => (mtup Z (s.diff s') ω, mtup Z (s'.diff s) ω, W ω,
      mtup Z (s.inf s') ω)) = ent P (fun ω => (W ω, mtup Z (s.sup s') ω)) := by
    refine ent_congr P _ _
      (fun q => (restrictT (s.diff s') q.2, restrictT (s'.diff s) q.2, q.1,
        restrictT (s.inf s') q.2))
      (fun q => (q.2.2.1, mergeT (mergeT q.1 q.2.1) q.2.2.2)) (fun ω => ?_) (fun ω => ?_)
    · simp only [restrict_mtup]
      have h1 : (s.sup s').inf (s.diff s') = s.diff s' := by
        ext i <;> simp only [Mask.diff, Mask.inf, Mask.sup] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      have h2 : (s.sup s').inf (s'.diff s) = s'.diff s := by
        ext i <;> simp only [Mask.diff, Mask.inf, Mask.sup] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      have h3 : (s.sup s').inf (s.inf s') = s.inf s' := by
        ext i <;> simp only [Mask.inf, Mask.sup] <;> cases s.1 i <;> cases s'.1 i <;>
          cases s.2 i <;> cases s'.2 i <;> rfl
      rw [h1, h2, h3]
    · simp only [merge_mtup, hall]
  linarith

/-- Coordinatewise additivity of masked entropies under independence of the pairs. -/
lemma ent_mtup_sum (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z) (s : Mask k) :
    ent P (mtup Z s) = ∑ i, ent P (fun ω => maskCoord s i (Z i ω)) :=
  ent_indep_sum P Z hZ (fun i => maskCoord s i)

/-- `H(B_j) - H(D_j) = H(X_j, Y_j) - H(Y_j)`. -/
lemma ent_B_sub_D (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z) (j : Fin k) :
    ent P (mtup Z (maskB k j)) - ent P (mtup Z (maskD k j)) =
      ent P (Z j) - ent P (fun ω => (Z j ω).2) := by
  have e1 : ent P (fun ω => maskCoord (maskB k j) j (Z j ω)) = ent P (Z j) := by
    have hinj : Function.Injective
        (fun z : 𝒳 × 𝒴 => ((some z.1 : Option 𝒳), (some z.2 : Option 𝒴))) := by
      intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
    have key := ent_comp_injective P (Z j) _ hinj
    have hf : (fun ω => maskCoord (maskB k j) j (Z j ω)) =
        (fun ω => (fun z : 𝒳 × 𝒴 => ((some z.1 : Option 𝒳), (some z.2 : Option 𝒴))) (Z j ω)) := by
      funext ω; simp [maskCoord, maskB]
    rw [hf]; exact key
  have e2 : ent P (fun ω => maskCoord (maskD k j) j (Z j ω)) = ent P (fun ω => (Z j ω).2) := by
    have hinj : Function.Injective (fun y : 𝒴 => ((none : Option 𝒳), (some y : Option 𝒴))) := by
      intro a b h; simpa using h
    have key := ent_comp_injective P (fun ω => (Z j ω).2) _ hinj
    have hf : (fun ω => maskCoord (maskD k j) j (Z j ω)) =
        (fun ω => (fun y : 𝒴 => ((none : Option 𝒳), (some y : Option 𝒴))) (Z j ω).2) := by
      funext ω; simp [maskCoord, maskD]
    rw [hf]; exact key
  rw [ent_mtup_sum P Z hZ, ent_mtup_sum P Z hZ, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j, e1, e2]
  · intro i _ hij
    have h1 : (maskB k j).1 i = (maskD k j).1 i := by
      simp only [maskB, maskD]
      have : (i.val ≤ j.val) ↔ (i.val < j.val) :=
        ⟨fun h => lt_of_le_of_ne h (fun h' => hij (Fin.ext h')), le_of_lt⟩
      simp [this]
    have h2 : (maskB k j).2 i = (maskD k j).2 i := rfl
    have : (fun ω => maskCoord (maskB k ↑j) i (Z i ω)) = (fun ω => maskCoord (maskD k ↑j) i (Z i ω)) := by
      funext ω; simp only [maskCoord, h1, h2]
    rw [this, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `H(B_j) - H(D_{j+1}) = H(X_j, Y_j) - H(X_j)`. -/
lemma ent_B_sub_D_succ (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z)
    (j : Fin k) :
    ent P (mtup Z (maskB k j)) - ent P (mtup Z (maskD k (j + 1))) =
      ent P (Z j) - ent P (fun ω => (Z j ω).1) := by
  have e1 : ent P (fun ω => maskCoord (maskB k j) j (Z j ω)) = ent P (Z j) := by
    have hinj : Function.Injective
        (fun z : 𝒳 × 𝒴 => ((some z.1 : Option 𝒳), (some z.2 : Option 𝒴))) := by
      intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
    have key := ent_comp_injective P (Z j) _ hinj
    have hf : (fun ω => maskCoord (maskB k j) j (Z j ω)) =
        (fun ω => (fun z : 𝒳 × 𝒴 => ((some z.1 : Option 𝒳), (some z.2 : Option 𝒴))) (Z j ω)) := by
      funext ω; simp [maskCoord, maskB]
    rw [hf]; exact key
  have e2 : ent P (fun ω => maskCoord (maskD k (j + 1)) j (Z j ω)) =
      ent P (fun ω => (Z j ω).1) := by
    have hinj : Function.Injective (fun x : 𝒳 => ((some x : Option 𝒳), (none : Option 𝒴))) := by
      intro a b h; simpa using h
    have key := ent_comp_injective P (fun ω => (Z j ω).1) _ hinj
    have hf : (fun ω => maskCoord (maskD k (j + 1)) j (Z j ω)) =
        (fun ω => (fun x : 𝒳 => ((some x : Option 𝒳), (none : Option 𝒴))) (Z j ω).1) := by
      funext ω; simp [maskCoord, maskD]
    rw [hf]; exact key
  rw [ent_mtup_sum P Z hZ, ent_mtup_sum P Z hZ, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j, e1, e2]
  · intro i _ hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h1 : (maskB k j).1 i = (maskD k (j + 1)).1 i := by
      simp only [maskB, maskD]
      exact decide_eq_decide.mpr (by omega)
    have h2 : (maskB k j).2 i = (maskD k (j + 1)).2 i := by
      simp only [maskB, maskD]
      exact decide_eq_decide.mpr (by omega)
    have : (fun ω => maskCoord (maskB k ↑j) i (Z i ω)) =
        (fun ω => maskCoord (maskD k (↑j + 1)) i (Z i ω)) := by
      funext ω; simp only [maskCoord, h1, h2]
    rw [this, sub_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The fully revealed tuple carries the same information as `(X^k, Y^k)`. -/
lemma ent_mtup_all (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {ω' : Type*} [Fintype ω']
    (W : Ω → ω') :
    ent P (fun ω => (W ω, mtup Z (maskAll k) ω)) = ent P (fun ω => (W ω, fun i => Z i ω)) := by
  have hinj : Function.Injective (fun q : ω' × (Fin k → 𝒳 × 𝒴) =>
      (q.1, fun i => ((some (q.2 i).1 : Option 𝒳), (some (q.2 i).2 : Option 𝒴)))) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext h.1 (funext fun i => ?_)
    have := congrFun h.2 i
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact Prod.ext this.1 this.2
  have key := ent_comp_injective P (fun ω => (W ω, fun i => Z i ω)) _ hinj
  have hf : (fun ω => (W ω, mtup Z (maskAll k) ω)) = (fun ω => (fun q : ω' × (Fin k → 𝒳 × 𝒴) =>
      (q.1, fun i => ((some (q.2 i).1 : Option 𝒳), (some (q.2 i).2 : Option 𝒴))))
        (W ω, fun i => Z i ω)) := by
    funext ω; refine Prod.ext rfl ?_; funext i; simp [mtup, maskCoord, maskAll]
  rw [hf]; exact key

lemma ent_mtup_all' (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) :
    ent P (mtup Z (maskAll k)) = ent P (fun ω i => Z i ω) := by
  have h1 := ent_mtup_all P Z (fun _ => ())
  have e1 : ent P (fun ω => ((), mtup Z (maskAll k) ω)) = ent P (mtup Z (maskAll k)) :=
    ent_congr P _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  have e2 : ent P (fun ω => ((), fun i => Z i ω)) = ent P (fun ω i => Z i ω) :=
    ent_congr P _ _ (fun q => ((), q)) (fun q => q.2) (fun _ => rfl) (fun _ => rfl)
  linarith

/-- **Lemma 1, identity (`eq:sep-id`)**: for independent pairs and `k ≥ 1`,
`∑_{i=1}^k H(B_i) - ∑_{i=1}^{k-1} H(D_i) = H(X^k, Y^k)` (0-based: `B_i ↦ maskB k (i-1)`). -/
theorem sep_id (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, ent P (mtup Z (maskB k j)) -
      ∑ j ∈ Finset.Ico 1 k, ent P (mtup Z (maskD k j)) = ent P (fun ω i => Z i ω) := by
  have hsplit : ∑ j ∈ Finset.range k, ent P (mtup Z (maskD k j)) =
      ent P (mtup Z (maskD k 0)) + ∑ j ∈ Finset.Ico 1 k, ent P (mtup Z (maskD k j)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hBD : ∑ j ∈ Finset.range k, (ent P (mtup Z (maskB k j)) - ent P (mtup Z (maskD k j))) =
      ∑ j : Fin k, (ent P (Z j) - ent P (fun ω => (Z j ω).2)) := by
    rw [Finset.sum_range (fun j => ent P (mtup Z (maskB k j)) - ent P (mtup Z (maskD k j)))]
    exact Finset.sum_congr rfl fun j _ => ent_B_sub_D P Z hZ j
  have hD0 : ent P (mtup Z (maskD k 0)) = ∑ j : Fin k, ent P (fun ω => (Z j ω).2) := by
    rw [ent_mtup_sum P Z hZ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinj : Function.Injective (fun y : 𝒴 => ((none : Option 𝒳), (some y : Option 𝒴))) := by
      intro a b h; simpa using h
    have key := ent_comp_injective P (fun ω => (Z j ω).2) _ hinj
    have hf : (fun ω => maskCoord (maskD k 0) j (Z j ω)) =
        (fun ω => (fun y : 𝒴 => ((none : Option 𝒳), (some y : Option 𝒴))) (Z j ω).2) := by
      funext ω; simp [maskCoord, maskD]
    rw [hf]; exact key
  have hall : ent P (fun ω i => Z i ω) = ∑ j : Fin k, ent P (Z j) :=
    ent_indep_sum P Z hZ (fun _ z => z)
  rw [Finset.sum_sub_distrib] at hBD
  rw [hall]
  rw [Finset.sum_sub_distrib] at hBD
  linarith

lemma maskB_zero : maskB k 0 = maskU k 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [maskB, maskU]

lemma maskU_sup (r : ℕ) : (maskU k r).sup (maskB k (r + 1)) = maskU k (r + 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [maskU, maskB, Mask.sup]
    rcases Nat.lt_or_ge r i.val with h | h
    · rcases Nat.lt_or_ge (r + 1) i.val with h' | h'
      · simp [show ¬ i.val ≤ r by omega, show ¬ i.val ≤ r + 1 by omega]
      · simp [show ¬ i.val ≤ r by omega, show i.val ≤ r + 1 by omega]
    · simp [h, show i.val ≤ r + 1 by omega]
  · simp [maskU, maskB, Mask.sup]

lemma maskU_inf (r : ℕ) : (maskU k r).inf (maskB k (r + 1)) = maskD k (r + 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [maskU, maskB, maskD, Mask.inf]
    rcases Nat.lt_or_ge r i.val with h | h
    · simp [show ¬ i.val ≤ r by omega, show ¬ i.val < r + 1 by omega]
    · simp [h, show i.val ≤ r + 1 by omega, show i.val < r + 1 by omega]
  · simp [maskU, maskB, maskD, Mask.inf]

lemma maskU_last (hk : 1 ≤ k) : maskU k (k - 1) = maskAll k := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [maskU, maskAll]; simp; omega
  · rfl

/-- **Lemma 1, conditional submodularity (`eq:sep-submod`)**: for independent pairs, `k ≥ 1` and
any finite-alphabet `W`, `∑_{i=1}^{k-1} H(W | D_i) - ∑_{i=1}^k H(W | B_i) ≤ -H(W | X^k, Y^k)`. -/
theorem sep_submod (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) (hZ : IndepFamily P Z) (hk : 1 ≤ k)
    {ω' : Type*} [Fintype ω'] (W : Ω → ω') :
    ∑ j ∈ Finset.Ico 1 k, (ent P (fun ω => (W ω, mtup Z (maskD k j) ω)) - ent P (mtup Z (maskD k j)))
      - ∑ j ∈ Finset.range k, (ent P (fun ω => (W ω, mtup Z (maskB k j) ω)) - ent P (mtup Z (maskB k j)))
      ≤ -(ent P (fun ω => (W ω, fun i => Z i ω)) - ent P (fun ω i => Z i ω)) := by
  set HW : Mask k → ℝ := fun s => ent P (fun ω => (W ω, mtup Z s ω)) with hHW
  have claim : ∀ r, r < k → HW (maskU k r) ≤
      ∑ j ∈ Finset.range (r + 1), HW (maskB k j) - ∑ j ∈ Finset.Ico 1 (r + 1), HW (maskD k j) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [maskB_zero]
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hsub := ent_mask_submod P Z W (maskU k r) (maskB k (r + 1))
      rw [maskU_sup, maskU_inf] at hsub
      rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      simp only [hHW] at ih' ⊢
      linarith
  have hfin := claim (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, maskU_last hk] at hfin
  have hall : HW (maskAll k) = ent P (fun ω => (W ω, fun i => Z i ω)) := ent_mtup_all P Z W
  have hid := sep_id P Z hZ hk
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [hHW] at hfin hall
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
