import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Lemma 3: Exact Decidable Cover Test for Rational Open `ℓ_∞`-Balls

Formalizes Lemma 3 (`lem:grid-cover`, Appendix B) of
*Secure Network Coding for General Wiretap Collections*:
Given `N ≥ 1`, rational `b > 0`, and a finite list of open rational `ℓ_∞`-balls
`B_∞(c^(ℓ), r_ℓ)` in `ℝ^N`, defines an explicit finite rational coordinate-grid
boolean test `gridCoverTest` and proves:
`gridCoverTest N b boxes = true ↔ ∀ x : Fin N → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ b) → ∃ box ∈ boxes, ∀ j, |x j - box.center j| < box.radius`.
-/

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

/-- An open rational `ℓ_∞`-ball `B_∞(center, radius)` in `ℝ^N`. -/
structure RatBox (N : ℕ) where
  center : Fin N → ℚ
  radius : ℚ

/-- A real point `x : Fin N → ℝ` lies in the open `ℓ_∞`-ball `box`. -/
def memRatBoxReal {N : ℕ} (x : Fin N → ℝ) (box : RatBox N) : Prop :=
  ∀ j : Fin N, |x j - (box.center j : ℝ)| < (box.radius : ℝ)

/-- Computable boolean test for a rational point `x : Fin N → ℚ` belonging to `box`. -/
def memRatBoxBool {N : ℕ} (x : Fin N → ℚ) (box : RatBox N) : Bool :=
  (List.finRange N).all (fun j => decide (|x j - box.center j| < box.radius))

lemma memRatBoxBool_eq_true {N : ℕ} (x : Fin N → ℚ) (box : RatBox N) :
    memRatBoxBool x box = true ↔ memRatBoxReal (fun j => (x j : ℝ)) box := by
  unfold memRatBoxBool memRatBoxReal
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor <;> intro h j <;> have hj := h j <;> exact_mod_cast hj

/-- Endpoints in `[0, b]` for coordinate `j` induced by `boxes`, deduplicated and sorted. -/
def coordEndpoints {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N) : List ℚ :=
  let raw : List ℚ :=
    0 :: b :: (boxes.flatMap (fun box => [box.center j - box.radius, box.center j + box.radius])).filter
      (fun q => decide (0 ≤ q ∧ q ≤ b))
  (raw.mergeSort (· ≤ ·)).dedup

/-- Representative rational values in `[0, b]` for coordinate `j`: all endpoints and all midpoints
of consecutive endpoints. -/
def coordReps {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N) : List ℚ :=
  let eps := coordEndpoints b boxes j
  eps ++ (eps.zip eps.tail).map (fun p => (p.1 + p.2) / 2)

/-- Finite list of all grid test points in `∏_{j=0}^{N-1} coordReps b boxes j`. -/
def gridPoints : ∀ {N : ℕ}, (Fin N → List ℚ) → List (Fin N → ℚ)
  | 0, _ => [Fin.elim0]
  | _ + 1, reps =>
    (reps 0).flatMap fun q =>
      (gridPoints (fun j => reps j.succ)).map fun rest => Fin.cons q rest

lemma mem_gridPoints {N : ℕ} (reps : Fin N → List ℚ) (x : Fin N → ℚ) :
    x ∈ gridPoints reps ↔ ∀ j : Fin N, x j ∈ reps j := by
  induction N with
  | zero =>
    simp only [gridPoints, List.mem_singleton]
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; funext j; exact Fin.elim0 j
  | succ n ih =>
    simp only [gridPoints, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, rest, hrest, rfl⟩ j
      refine Fin.cases ?_ ?_ j
      · simpa using hq
      · intro j'; simpa using (ih (fun i => reps i.succ) rest).mp hrest j'
    · intro hx
      refine ⟨x 0, hx 0, fun j => x j.succ, (ih (fun i => reps i.succ) (fun j => x j.succ)).mpr
        (fun j => hx j.succ), ?_⟩
      funext j
      refine Fin.cases rfl (fun _ => rfl) j

/-- Exact computable boolean test deciding whether `[0, b]^N ⊆ ⋃_{box ∈ boxes} B_∞(box)`. -/
def gridCoverTest (N : ℕ) (b : ℚ) (boxes : List (RatBox N)) : Bool :=
  (gridPoints (coordReps b boxes)).all fun x => boxes.any (memRatBoxBool x)

/-! ### Helper lemmas for 1D interval-endpoint partitioning -/

lemma mem_coordEndpoints_zero {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N) :
    (0 : ℚ) ∈ coordEndpoints b boxes j := by
  unfold coordEndpoints
  rw [List.mem_dedup, List.mem_mergeSort]
  simp

lemma mem_coordEndpoints_b {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N) :
    b ∈ coordEndpoints b boxes j := by
  unfold coordEndpoints
  rw [List.mem_dedup, List.mem_mergeSort]
  simp

lemma mem_coordEndpoints_bounds {N : ℕ} {b : ℚ} (hb : 0 ≤ b) (boxes : List (RatBox N))
    (j : Fin N) {q : ℚ} (hq : q ∈ coordEndpoints b boxes j) : 0 ≤ q ∧ q ≤ b := by
  unfold coordEndpoints at hq
  rw [List.mem_dedup, List.mem_mergeSort] at hq
  simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hq
  rcases hq with rfl | rfl | ⟨_, h⟩
  · exact ⟨le_rfl, hb⟩
  · exact ⟨hb, le_rfl⟩
  · exact h

lemma mem_coordEndpoints_of_box {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N)
    {box : RatBox N} (hbox : box ∈ boxes) {q : ℚ}
    (hq : q = box.center j - box.radius ∨ q = box.center j + box.radius)
    (h0 : 0 ≤ q) (hb : q ≤ b) : q ∈ coordEndpoints b boxes j := by
  unfold coordEndpoints
  rw [List.mem_dedup, List.mem_mergeSort]
  simp only [List.mem_cons, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
  right; right
  refine ⟨⟨box, hbox, ?_⟩, h0, hb⟩
  rcases hq with rfl | rfl <;> simp

lemma coordEndpoints_pairwise_lt {N : ℕ} (b : ℚ) (boxes : List (RatBox N)) (j : Fin N) :
    (coordEndpoints b boxes j).Pairwise (· < ·) := by
  unfold coordEndpoints
  have hsorted : ((0 :: b :: (boxes.flatMap (fun box =>
      [box.center j - box.radius, box.center j + box.radius])).filter
      (fun q => decide (0 ≤ q ∧ q ≤ b))).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a b) _
    |> List.Pairwise.imp (fun h => of_decide_eq_true h)
  have hnd := List.nodup_dedup ((0 :: b :: (boxes.flatMap (fun box =>
      [box.center j - box.radius, box.center j + box.radius])).filter
      (fun q => decide (0 ≤ q ∧ q ≤ b))).mergeSort (· ≤ ·))
  have hsub := hsorted.sublist (List.dedup_sublist _)
  exact (hsub.and hnd).imp (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)

/-- Given a strictly increasing list `L` of rationals with `0 ∈ L` and `b ∈ L` and any real
`t ∈ [0, b]`, either `t = a` for some `a ∈ L`, or there are consecutive elements `a < a'`
in `L` with `a < t < a'`. -/
lemma exists_cell_of_sorted : ∀ (L : List ℚ) (_hL : L.Pairwise (· < ·)) (t : ℝ),
    (∃ a ∈ L, (a : ℝ) ≤ t) → (∃ c ∈ L, t ≤ (c : ℝ)) →
    (∃ a ∈ L, t = (a : ℝ)) ∨
    (∃ p ∈ L.zip L.tail, (p.1 : ℝ) < t ∧ t < (p.2 : ℝ))
  | [], _, _, ⟨_, h, _⟩, _ => absurd h (List.not_mem_nil)
  | [a], _, t, ⟨a₁, ha₁, hle⟩, ⟨c₁, hc₁, hge⟩ => by
    simp only [List.mem_singleton] at ha₁ hc₁
    rw [ha₁] at hle; rw [hc₁] at hge
    exact Or.inl ⟨a, List.mem_singleton_self a, le_antisymm hge hle⟩
  | a :: b :: rest, hL, t, hlo, hhi => by
    have hab : a < b := (List.pairwise_cons.mp hL).1 b List.mem_cons_self
    have htail : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    by_cases hta : t = (a : ℝ)
    · exact Or.inl ⟨a, List.mem_cons_self, hta⟩
    · by_cases htb : t < (b : ℝ)
      · have hgt : (a : ℝ) < t := by
          obtain ⟨a₁, ha₁, hle⟩ := hlo
          rcases List.mem_cons.mp ha₁ with rfl | ha₁'
          · exact lt_of_le_of_ne hle (Ne.symm hta)
          · have ha_lt : a < a₁ := (List.pairwise_cons.mp hL).1 a₁ ha₁'
            exact lt_of_lt_of_le (by exact_mod_cast ha_lt) hle
        exact Or.inr ⟨(a, b), by simp, hgt, htb⟩
      · have hge_b : (b : ℝ) ≤ t := not_lt.mp htb
        have hhi' : ∃ c ∈ b :: rest, t ≤ (c : ℝ) := by
          obtain ⟨c, hc, htc⟩ := hhi
          rcases List.mem_cons.mp hc with hca | hc'
          · exfalso
            rw [hca] at htc
            have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
            linarith
          · exact ⟨c, hc', htc⟩
        rcases exists_cell_of_sorted (b :: rest) htail t ⟨b, List.mem_cons_self, hge_b⟩ hhi' with
          ⟨a', ha', ht⟩ | ⟨p, hp, h1, h2⟩
        · exact Or.inl ⟨a', List.mem_cons_of_mem a ha', ht⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem (a, b) hp, h1, h2⟩

/-- In a strictly increasing list `L`, no element of `L` lies strictly between consecutive entries. -/
lemma not_mem_between_consecutive : ∀ (L : List ℚ) (_hL : L.Pairwise (· < ·))
    {p : ℚ × ℚ} (_hp : p ∈ L.zip L.tail) {q : ℚ} (_hq : q ∈ L),
    ¬ (p.1 < q ∧ q < p.2)
  | [], _, _, hp, _, _ => absurd hp (by simp)
  | [_], _, _, hp, _, _ => absurd hp (by simp)
  | a :: b :: rest, hL, p, hp, q, hq => by
    have hhead := (List.pairwise_cons.mp hL).1
    have htail := (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp hp with rfl | hp'
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact lt_irrefl _ h1
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact lt_irrefl _ h2
        · have hbq : b < q := (List.pairwise_cons.mp htail).1 q hq''
          exact lt_asymm h2 hbq
    · rintro ⟨h1, h2⟩
      rcases List.mem_cons.mp hq with hqa | hq'
      · -- q = a, while p ∈ (b :: rest).zip rest so p.1 ∈ b :: rest, hence a < p.1, contradiction
        rw [hqa] at h1
        have hp1_mem : p.1 ∈ b :: rest := (List.of_mem_zip hp').1
        have ha_lt : a < p.1 := hhead p.1 hp1_mem
        exact lt_asymm h1 ha_lt
      · exact not_mem_between_consecutive (b :: rest) htail hp' hq' ⟨h1, h2⟩

lemma mem_zip_tail_lt : ∀ (L : List ℚ) (_hL : L.Pairwise (· < ·))
    {p : ℚ × ℚ} (_hp : p ∈ L.zip L.tail), p.1 < p.2
  | [], _, _, hp => absurd hp (by simp)
  | [_], _, _, hp => absurd hp (by simp)
  | a :: b :: rest, hL, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (List.pairwise_cons.mp hL).1 b List.mem_cons_self
    · exact mem_zip_tail_lt (b :: rest) (List.pairwise_cons.mp hL).2 hp'

/-- **Lemma 3 (`lem:grid-cover`):**
The computable boolean test `gridCoverTest N b boxes` returns `true` if and only if
the compact hypercube `Q_b = [0, b]^N` is covered by the open rational `ℓ_∞`-balls `boxes`. -/
theorem lemma3_grid_cover (N : ℕ) (b : ℚ) (hb : 0 < b) (boxes : List (RatBox N)) :
    gridCoverTest N b boxes = true ↔
      ∀ x : Fin N → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ (b : ℝ)) → ∃ box ∈ boxes, memRatBoxReal x box := by
  unfold gridCoverTest
  simp only [List.all_eq_true, List.any_eq_true, memRatBoxBool_eq_true]
  constructor
  · intro hgrid x hx
    -- For each coordinate j, pick a representative r j ∈ coordReps b boxes j in the same cell as x j
    have hcoord : ∀ j : Fin N, ∃ r ∈ coordReps b boxes j,
        ∀ box ∈ boxes, |((r : ℝ) - (box.center j : ℝ))| < (box.radius : ℝ) →
          |x j - (box.center j : ℝ)| < (box.radius : ℝ) := by
      intro j
      let L := coordEndpoints b boxes j
      have hL : L.Pairwise (· < ·) := coordEndpoints_pairwise_lt b boxes j
      have h0L : (0 : ℚ) ∈ L := mem_coordEndpoints_zero b boxes j
      have hbL : b ∈ L := mem_coordEndpoints_b b boxes j
      rcases exists_cell_of_sorted L hL (x j) ⟨0, h0L, by simpa using (hx j).1⟩
          ⟨b, hbL, (hx j).2⟩ with ⟨a, haL, hxa⟩ | ⟨p, hp, hp1, hp2⟩
      · refine ⟨a, List.mem_append_left _ haL, fun box _ h => ?_⟩
        simpa [hxa] using h
      · let mid : ℚ := (p.1 + p.2) / 2
        have hmid_mem : mid ∈ coordReps b boxes j :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hp_lt : p.1 < p.2 := mem_zip_tail_lt L hL hp
        have hp1_mem : p.1 ∈ L := (List.of_mem_zip hp).1
        have hp2_mem : p.2 ∈ L := List.mem_of_mem_tail (List.of_mem_zip hp).2
        have hp1_b := mem_coordEndpoints_bounds hb.le boxes j hp1_mem
        have hp2_b := mem_coordEndpoints_bounds hb.le boxes j hp2_mem
        refine ⟨mid, hmid_mem, fun box hbox hmid => ?_⟩
        rw [abs_lt] at hmid ⊢
        -- Check lower endpoint c - r and upper endpoint c + r cannot lie in (p.1, p.2)
        have hlo : (box.center j - box.radius : ℚ) ≤ p.1 := by
          by_contra hnot
          have hgt : p.1 < box.center j - box.radius := not_le.mp hnot
          have hlt : box.center j - box.radius < p.2 := by
            have hmid_lt : (box.center j : ℝ) - (box.radius : ℝ) < (mid : ℝ) := by linarith
            have hmid_lt_p2 : (mid : ℝ) < (p.2 : ℝ) := by
              have : mid < p.2 := by unfold mid; linarith
              exact_mod_cast this
            have : ((box.center j - box.radius : ℚ) : ℝ) < (p.2 : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          have hmem : box.center j - box.radius ∈ L :=
            mem_coordEndpoints_of_box b boxes j hbox (Or.inl rfl)
              (le_trans hp1_b.1 hgt.le) (le_trans hlt.le hp2_b.2)
          exact not_mem_between_consecutive L hL hp hmem ⟨hgt, hlt⟩
        have hhi : p.2 ≤ box.center j + box.radius := by
          by_contra hnot
          have hlt : box.center j + box.radius < p.2 := not_le.mp hnot
          have hgt : p.1 < box.center j + box.radius := by
            have hmid_gt : (mid : ℝ) < (box.center j : ℝ) + (box.radius : ℝ) := by linarith
            have hp1_lt_mid : (p.1 : ℝ) < (mid : ℝ) := by
              have : p.1 < mid := by unfold mid; linarith
              exact_mod_cast this
            have : (p.1 : ℝ) < ((box.center j + box.radius : ℚ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          have hmem : box.center j + box.radius ∈ L :=
            mem_coordEndpoints_of_box b boxes j hbox (Or.inr rfl)
              (le_trans hp1_b.1 hgt.le) (le_trans hlt.le hp2_b.2)
          exact not_mem_between_consecutive L hL hp hmem ⟨hgt, hlt⟩
        have hloR : (box.center j : ℝ) - (box.radius : ℝ) ≤ (p.1 : ℝ) := by
          have : ((box.center j - box.radius : ℚ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hlo
          simpa using this
        have hhiR : (p.2 : ℝ) ≤ (box.center j : ℝ) + (box.radius : ℝ) := by
          have : (p.2 : ℝ) ≤ ((box.center j + box.radius : ℚ) : ℝ) := by exact_mod_cast hhi
          simpa using this
        constructor <;> linarith
    choose r hr_mem hr_imp using hcoord
    have hr_grid : r ∈ gridPoints (coordReps b boxes) :=
      (mem_gridPoints (coordReps b boxes) r).mpr hr_mem
    obtain ⟨box, hbox, hmem⟩ := hgrid r hr_grid
    exact ⟨box, hbox, fun j => hr_imp j box hbox (hmem j)⟩
  · intro hcov x hx
    have hx_reps := (mem_gridPoints (coordReps b boxes) x).mp hx
    have hx_bounds : ∀ j : Fin N, 0 ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ (b : ℝ) := by
      intro j
      have hj := hx_reps j
      unfold coordReps at hj
      rcases List.mem_append.mp hj with h1 | h2
      · have hbnd := mem_coordEndpoints_bounds hb.le boxes j h1
        exact ⟨by exact_mod_cast hbnd.1, by exact_mod_cast hbnd.2⟩
      · rcases List.mem_map.mp h2 with ⟨p, hp, hmid⟩
        have hp1 := mem_coordEndpoints_bounds hb.le boxes j (List.of_mem_zip hp).1
        have hp2 := mem_coordEndpoints_bounds hb.le boxes j (List.mem_of_mem_tail (List.of_mem_zip hp).2)
        have h1 : (0 : ℚ) ≤ (p.1 + p.2) / 2 := by linarith [hp1.1, hp2.1]
        have h2' : (p.1 + p.2) / 2 ≤ b := by linarith [hp1.2, hp2.2]
        rw [← hmid]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
    exact hcov (fun j => (x j : ℝ)) hx_bounds

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
