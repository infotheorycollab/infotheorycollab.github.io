import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Coupling

/-!
# Arbitrary Transformation Plus Simple Idempotents (Theorem 3)

Formalizes Theorem 3 (`thm:general-map`) of the paper:
1. Exact minimum rank `r` equals the number of sink SCCs of `H_K`.
2. A subset `S ⊆ C` is an image `imgSet f w` iff `S` intersects every sink SCC of `H_K`,
   and every such `S` is attained by a word of length at most `ℓ + (m - |S|) * (K + b)`.
3. Minimum-rank word of length at most `ℓ + (m - r) * K + (m - r - 1) * b` (when `r < m`),
   and for synchronizing automata (`r = 1`), the Černý bound
   `rt ≤ (m - 1)(n - 1) + m ℓ - 1_mc (m - 2) ≤ (n - 1)^2 - h(h - 1) ≤ (n - 1)^2`.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.GeneralMap

open scoped BigOperators
open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Coupling

section GeneralMapTheory

variable {n k : ℕ} {f : Fin n → Fin k → Fin n} (h : GenMapSimpleIdemp f)

/-- All sink SCCs of `H_K` on `C`. -/
noncomputable def sinksHK : Finset (Finset (Fin n)) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun S => IsSinkSCC h (hasArcHK h) S

/-- Whether `p = a|_C` has at least two distinct cycles. -/
def IsMultiCycle : Prop :=
  ∃ x ∈ cyclicSet h.a, ∃ y ∈ cyclicSet h.a, ¬ SameCycle h.a x y

/-- Rotation budget `b := m - 2` if `p` has multiple cycles, else `m - 1`. -/
noncomputable def rotBudget : ℕ :=
  letI := Classical.propDecidable
  if IsMultiCycle h then (cyclicSet h.a).card - 2 else (cyclicSet h.a).card - 1

/-- Cycle of `x ∈ C` as a `Finset (Fin n)`. -/
noncomputable def cycleOf (x : Fin n) : Finset (Fin n) :=
  letI := Classical.propDecidable
  (cyclicSet h.a).filter fun y => SameCycle h.a x y

/-- Exact period (cycle length) of `x ∈ C`. -/
noncomputable def cycleLen (x : Fin n) : ℕ :=
  (cycleOf h x).card

lemma cycleOf_nonempty {x : Fin n} (hx : x ∈ cyclicSet h.a) : (cycleOf h x).Nonempty := by
  classical
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, sameCycle_refl h.a hx⟩⟩

lemma cycleLen_pos {x : Fin n} (hx : x ∈ cyclicSet h.a) : 1 ≤ cycleLen h x :=
  Finset.card_pos.mpr (cycleOf_nonempty h hx)

lemma cycleOf_eq_image {x : Fin n} (hx : x ∈ cyclicSet h.a) :
    cycleOf h x = (Finset.range (cycleLen h x)).image (fun t => (h.a^[t]) x) ∧
    (h.a^[cycleLen h x]) x = x ∧
    Set.InjOn (fun t => (h.a^[t]) x) (Finset.range (cycleLen h x)) := by
  classical
  -- Let `d` be the least positive integer with `a^[d] x = x`
  have hex : ∃ d, 1 ≤ d ∧ (h.a^[d]) x = x := by
    obtain ⟨d, hd1, _, hd⟩ := exists_cycle_period h.a hx; exact ⟨d, hd1, hd⟩
  let d := Nat.find hex
  obtain ⟨hd1, hdx⟩ := Nat.find_spec hex
  have hinj : Set.InjOn (fun t => (h.a^[t]) x) (Finset.range d) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm hj hi (fun h => hne h.symm) (by omega)
    dsimp only at hij
    have h1 : (h.a^[i]) ((h.a^[j - i]) x) = (h.a^[i]) x := by
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, hij]
    have h2 := congrArg ((pInv h.a)^[i]) h1
    rw [pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hx _) i, pInv_iter_a_iter h.a hx i] at h2
    exact Nat.find_min hex (show j - i < d by omega) ⟨by omega, h2⟩
  have hEq : cycleOf h x = (Finset.range d).image (fun t => (h.a^[t]) x) := by
    ext y
    simp only [cycleOf, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hyC, _, _, t, rfl⟩
      refine ⟨t % d, Nat.mod_lt t (by omega), ?_⟩
      conv_rhs => rw [← Nat.div_add_mod t d]
      rw [add_comm, Function.iterate_add_apply]
      have hmul : ∀ q, (h.a^[d * q]) x = x := by
        intro q; induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hdx, ih]
      rw [hmul]
    · rintro ⟨t, _, rfl⟩
      exact ⟨a_iter_mem_cyclicSet h.a hx t, hx, a_iter_mem_cyclicSet h.a hx t, t, rfl⟩
  have hd_eq : cycleLen h x = d := by
    unfold cycleLen
    rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hd_eq]
  exact ⟨hEq, hdx, hinj⟩

lemma cycleOf_eq_of_sameCycle {x y : Fin n} (hxy : SameCycle h.a x y) :
    cycleOf h x = cycleOf h y := by
  ext z
  simp only [cycleOf, Finset.mem_filter]
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, sameCycle_trans h.a (sameCycle_symm h.a hxy) hxz⟩,
    fun ⟨hz, hyz⟩ => ⟨hz, sameCycle_trans h.a hxy hyz⟩⟩

lemma cycleOf_disjoint_of_not_sameCycle {x y : Fin n} (hnot : ¬ SameCycle h.a x y) :
    Disjoint (cycleOf h x) (cycleOf h y) := by
  classical
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [cycleOf, Finset.mem_filter] at hzx hzy
  exact hnot (sameCycle_trans h.a hzx.2 (sameCycle_symm h.a hzy.2))

lemma sinkSCC_disjoint {S1 S2 : Finset (Fin n)} (h1 : IsSinkSCC h (hasArcHK h) S1)
    (h2 : IsSinkSCC h (hasArcHK h) S2) (hne : S1 ≠ S2) : Disjoint S1 S2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  apply hne
  apply Finset.Subset.antisymm
  · intro y hy1
    have hxy := h1.2.2.1 x hx1 y hy1
    clear hy1
    induction hxy with
    | refl => exact hx2
    | tail _ hstep ih => exact h2.2.2.2 _ ih _ hstep
  · intro y hy2
    have hxy := h2.2.2.1 x hx2 y hy2
    clear hy2
    induction hxy with
    | refl => exact hx1
    | tail _ hstep ih => exact h1.2.2.2 _ ih _ hstep

lemma sinkSCC_image_a {S : Finset (Fin n)} (hS : IsSinkSCC h (hasArcHK h) S) :
    IsSinkSCC h (hasArcHK h) (S.image h.a) := by
  obtain ⟨hSne, hSC, hconn, hclosed⟩ := hS
  refine ⟨hSne.image h.a, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact a_mem_cyclicSet h.a (hSC hx)
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    exact reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) (hconn u0 hu0 v0 hv0)
  · intro u hu v huv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    have h1 := hasArcHK_pInv h huv
    rw [pInv_a h.a (hSC hu0)] at h1
    have hv0 : pInv h.a v ∈ S := hclosed u0 hu0 _ h1
    exact Finset.mem_image.mpr ⟨pInv h.a v, hv0, a_pInv h.a huv.2.1⟩

lemma sinkSCC_image_pInv {S : Finset (Fin n)} (hS : IsSinkSCC h (hasArcHK h) S) :
    IsSinkSCC h (hasArcHK h) (S.image (pInv h.a)) := by
  obtain ⟨hSne, hSC, hconn, hclosed⟩ := hS
  refine ⟨hSne.image (pInv h.a), ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact pInv_mem_cyclicSet h.a (hSC hx)
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (hconn u0 hu0 v0 hv0)
  · intro u hu v huv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    have h1 := hasArcHK_a h huv
    rw [a_pInv h.a (hSC hu0)] at h1
    have hv0 : h.a v ∈ S := hclosed u0 hu0 _ h1
    exact Finset.mem_image.mpr ⟨h.a v, hv0, pInv_a h.a huv.2.1⟩

/-- Helper: count `a`-letters in a word `w : List (Fin k)` (counting any letter equal to `h.a` as an `a`-step). -/
noncomputable def wordACount (w : List (Fin k)) : ℕ :=
  letI := Classical.propDecidable
  w.countP fun x => decide (∀ s, f s x = h.a s)

/-- Trajectory lemma: for any `z0 ∈ C` and word `w` with `w.foldl f z0 ∈ C`,
    `DigraphReach (hasArcH h) (a^[wordACount h w] z0) (w.foldl f z0)`. -/
lemma word_reach_in_H (w : List (Fin k)) :
    ∀ z0 ∈ cyclicSet h.a, w.foldl f z0 ∈ cyclicSet h.a →
      DigraphReach (hasArcH h) ((h.a^[wordACount h w]) z0) (w.foldl f z0) := by
  classical
  -- Strong induction on `w.length`
  suffices ∀ L, ∀ w : List (Fin k), w.length = L →
      ∀ z0 ∈ cyclicSet h.a, w.foldl f z0 ∈ cyclicSet h.a →
        DigraphReach (hasArcH h) ((h.a^[wordACount h w]) z0) (w.foldl f z0) from
    this w.length w rfl
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro w hlen z0 hz0C hwend
    by_cases hL0 : L = 0
    · have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp [wordACount]; exact Relation.ReflTransGen.refl
    · -- Find the FIRST `i ≥ 1` (`i ≤ L`) where `(w.take i).foldl f z0 ∈ C`
      have hex : ∃ i, 1 ≤ i ∧ i ≤ L ∧ (w.take i).foldl f z0 ∈ cyclicSet h.a :=
        ⟨L, by omega, le_rfl, by rw [List.take_of_length_le (by omega)]; exact hwend⟩
      let i0 := Nat.find hex
      obtain ⟨hi0_1, hi0_le, hi0_C⟩ := Nat.find_spec hex
      let w1 := w.take i0
      let w2 := w.drop i0
      let z1 := w1.foldl f z0
      -- Convert `w1` into a list of effective excursion steps `steps1` by filtering out ineffective merge letters!
      have hfilter : ∀ (u : List (Fin k)) (q : Fin n),
          ∃ steps : List (Option (Fin k)),
            steps.length ≤ u.length ∧
            stepsACount steps = wordACount h u ∧
            (stepsWord h steps).foldl f q = u.foldl f q ∧
            (∀ j, 1 ≤ j → j < steps.length →
              ∃ t, 1 ≤ t ∧ t < u.length ∧ ((stepsWord h steps).take j).foldl f q = (u.take t).foldl f q) ∧
            (∀ j (hj : j < steps.length),
              match steps[j] with
              | none => True
              | some idx => IsSimpleIdempotent (fun s => f s idx) ∧
                  f (((stepsWord h steps).take j).foldl f q) idx ≠ ((stepsWord h steps).take j).foldl f q) := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          intro q
          exact ⟨[], le_rfl, by simp [stepsACount, wordACount], rfl, fun _ h1 h2 => by simp at h2, fun _ hj => by simp at hj⟩
        | append_singleton u x ihu =>
          intro q
          obtain ⟨steps, hslen, hac, hfold, hinter, heff⟩ := ihu q
          by_cases hxa : ∀ s, f s x = h.a s
          · refine ⟨steps ++ [none], by simp; omega, ?_, ?_, ?_, ?_⟩
            · unfold stepsACount wordACount at hac ⊢
              rw [List.countP_append, List.countP_append]; simp [hxa, hac]
            · simp [List.foldl_append, hfold, stepToLetter, h.ha, hxa]
            · intro j hj1 hjlt
              by_cases hlt : j < steps.length
              · have htake : (stepsWord h (steps ++ [none])).take j = (stepsWord h steps).take j := by
                  rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                rw [htake]
                obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hlt
                exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
              · have hjEq : j = steps.length := by simp at hjlt; omega
                subst hjEq
                have htake : (stepsWord h (steps ++ [none])).take steps.length = stepsWord h steps := by
                  simp
                rw [htake, hfold]
                exact ⟨u.length, by omega, by simp, by simp⟩
            · intro j hj
              by_cases hlt : j < steps.length
              · rw [List.getElem_append_left hlt]
                have htake : (stepsWord h (steps ++ [none])).take j = (stepsWord h steps).take j := by
                  rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                rw [htake]; exact heff j hlt
              · have hjEq : j = steps.length := by simp at hj; omega
                subst hjEq; simp
          · -- `x` is a simple idempotent
            have hsimp : IsSimpleIdempotent (fun s => f s x) := (h.hletters x).resolve_left hxa
            by_cases heffx : f (u.foldl f q) x = u.foldl f q
            · -- Ineffective merge letter: drop it!
              refine ⟨steps, by simp; omega, ?_, ?_, ?_, heff⟩
              · unfold wordACount at hac ⊢; rw [List.countP_append]; simp [hxa, hac]
              · simp [List.foldl_append, heffx, hfold]
              · intro j hj1 hjlt
                obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hjlt
                exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
            · -- Effective merge letter: keep `some x`!
              refine ⟨steps ++ [some x], by simp; omega, ?_, ?_, ?_, ?_⟩
              · unfold stepsACount wordACount at hac ⊢
                rw [List.countP_append, List.countP_append]; simp [hxa, hac]
              · simp [List.foldl_append, hfold, stepToLetter]
              · intro j hj1 hjlt
                by_cases hlt : j < steps.length
                · have htake : (stepsWord h (steps ++ [some x])).take j = (stepsWord h steps).take j := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]
                  obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hlt
                  exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
                · have hjEq : j = steps.length := by simp at hjlt; omega
                  subst hjEq
                  have htake : (stepsWord h (steps ++ [some x])).take steps.length = stepsWord h steps := by
                    simp
                  rw [htake, hfold]
                  exact ⟨u.length, by omega, by simp, by simp⟩
              · intro j hj
                by_cases hlt : j < steps.length
                · rw [List.getElem_append_left hlt]
                  have htake : (stepsWord h (steps ++ [some x])).take j = (stepsWord h steps).take j := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]; exact heff j hlt
                · have hjEq : j = steps.length := by simp at hj; omega
                  subst hjEq
                  have hget : (steps ++ [some x])[steps.length]'(by simp) = some x := by simp
                  have htake : (stepsWord h (steps ++ [some x])).take steps.length = stepsWord h steps := by
                    simp
                  rw [hget, htake, hfold]
                  exact ⟨hsimp, heffx⟩
      obtain ⟨steps1, _, hac1, hfold1, hinter1, heff1⟩ := hfilter w1 z0
      -- Step 1: `DigraphReach (hasArcH h) (a^[wordACount h w1] z0) z1`
      have hstep1 : DigraphReach (hasArcH h) ((h.a^[wordACount h w1]) z0) z1 := by
        by_cases hnil : steps1 = []
        · subst hnil
          simp only [stepsACount, List.countP_nil] at hac1
          rw [← hac1, Function.iterate_zero, id_eq]
          simp only [stepsWord, List.map_nil, List.foldl_nil] at hfold1
          rw [show z1 = z0 from hfold1.symm]
          exact Relation.ReflTransGen.refl
        · have hex1 : IsExcursion h steps1 z0 z1 := by
            refine ⟨hnil, hz0C, hi0_C, hfold1, ?_, heff1⟩
            intro j hj1 hjlt
            obtain ⟨t, ht1, htlt, htEq⟩ := hinter1 j hj1 hjlt
            rw [htEq]
            have htlt' : t < i0 := by simp [w1] at htlt; omega
            have htake : w1.take t = w.take t := by
              simp [w1, List.take_take, Nat.min_eq_left (by omega : t ≤ i0)]
            rw [htake]
            have hnot := Nat.find_min hex htlt'
            push_neg at hnot
            exact hnot ht1 (by omega)
          rw [← hac1]
          exact Relation.ReflTransGen.single
            ⟨a_iter_mem_cyclicSet h.a hz0C _, hi0_C, steps1, z0, z1, 0, hex1, rfl, rfl⟩
      -- Step 2: apply `a^[wordACount h w2]` to `hstep1` and compose with IH on `w2`!
      have hiter_a : ∀ r {p q : Fin n}, DigraphReach (hasArcH h) p q →
          DigraphReach (hasArcH h) ((h.a^[r]) p) ((h.a^[r]) q) := by
        intro r; induction r with
        | zero => intro p q hpq; exact hpq
        | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_a_of_inv h (fun _ _ harc => hasArcH_a h harc) (ihr hpq)
      have h1 := hiter_a (wordACount h w2) hstep1
      have hw_split : w = w1 ++ w2 := (List.take_append_drop i0 w).symm
      have hac_split : wordACount h w = wordACount h w1 + wordACount h w2 := by
        conv_lhs => rw [hw_split]
        unfold wordACount; rw [List.countP_append]
      have hfold_split : w.foldl f z0 = w2.foldl f z1 := by
        conv_lhs => rw [hw_split]; rw [List.foldl_append]
      rw [hac_split, Nat.add_comm, Function.iterate_add_apply, hfold_split]
      have h2 := ih w2.length (by simp [w2]; omega) w2 rfl z1 hi0_C (hfold_split ▸ hwend)
      exact Relation.ReflTransGen.trans h1 h2

/-- **Theorem 3(1) & (2), necessity:** Every word `w` with `C · w ⊆ C` maps `C` to a set
    intersecting every sink SCC of `H_K`; consequently every word `w` satisfies `r ≤ |imgSet f w|`. -/
theorem general_map_necessity (w : List (Fin k))
    (hC : ∀ z ∈ cyclicSet h.a, w.foldl f z ∈ cyclicSet h.a) :
    ∀ K0 ∈ sinksHK h, ((cyclicSet h.a).image (fun z => w.foldl f z) ∩ K0).Nonempty := by
  intro K0 hK0
  simp only [sinksHK, Finset.mem_filter, Finset.mem_univ, true_and] at hK0
  -- `K0' := K0.image (pInv^[wordACount h w])` is also a sink SCC of `H_K`!
  have hiter_pInv_sink : ∀ r {S : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) S →
      IsSinkSCC h (hasArcHK h) (S.image ((pInv h.a)^[r])) := by
    intro r; induction r with
    | zero => intro S hS; simpa using hS
    | succ r ihr =>
      intro S hS
      have h1 : S.image ((pInv h.a)^[r + 1]) = (S.image ((pInv h.a)^[r])).image (pInv h.a) := by
        rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' (pInv h.a) r x
      rw [h1]; exact sinkSCC_image_pInv h (ihr hS)
  have hK0' := hiter_pInv_sink (wordACount h w) hK0
  obtain ⟨z0, hz0⟩ := hK0'.1
  have hz0C : z0 ∈ cyclicSet h.a := hK0'.2.1 hz0
  rcases Finset.mem_image.mp hz0 with ⟨y0, hy0K0, rfl⟩
  have hy0C : y0 ∈ cyclicSet h.a := hK0.2.1 hy0K0
  have hreach := word_reach_in_H h w _ hz0C (hC _ hz0C)
  rw [a_iter_pInv_iter h.a hy0C] at hreach
  -- Since `K0` is a sink SCC of `H` (by Lemma 2), `y0 ∈ K0` and `DigraphReach (hasArcH h) y0 (w.foldl f z0)`
  -- imply `w.foldl f z0 ∈ K0`!
  have hK0H : IsSinkSCC h (hasArcH h) K0 := (short_excursion_sinks_eq h K0).mp hK0
  have hwin : w.foldl f (((pInv h.a)^[wordACount h w]) y0) ∈ K0 := by
    generalize hq : w.foldl f (((pInv h.a)^[wordACount h w]) y0) = q at hreach ⊢
    clear hq
    induction hreach with
    | refl => exact hy0K0
    | tail _ hstep ih => exact hK0H.2.2.2 _ ih _ hstep
  exact ⟨w.foldl f (((pInv h.a)^[wordACount h w]) y0),
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, hz0C, rfl⟩, hwin⟩⟩

theorem general_map_rank_ge_sinks (w : List (Fin k)) :
    (sinksHK h).card ≤ (imgSet f w).card := by
  classical
  by_cases hne : (sinksHK h).Nonempty
  · obtain ⟨K_def, hK_def⟩ := hne
    -- Append `a^ℓ` so `Q · (w ++ a^ℓ) ⊆ C`
    let w' := w ++ List.replicate (transHeight h.a) h.aIdx
    have hrep : ∀ r q, (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
      intro r; induction r with
      | zero => intro q; rfl
      | succ r ih => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ih, Function.iterate_succ_apply]
    have hC : ∀ z ∈ cyclicSet h.a, w'.foldl f z ∈ cyclicSet h.a := fun z _ => by
      simp [w', List.foldl_append, hrep, a_iter_transHeight_mem]
    have hhit := general_map_necessity h w' hC
    -- Pick one element in `(C.image (w'.foldl f)) ∩ K0` for each `K0 ∈ sinksHK h`; they are pairwise distinct!
    let pick : Finset (Fin n) → Fin n := fun K0 =>
      if hK : K0 ∈ sinksHK h then Classical.choose (hhit K0 hK) else Classical.choose (hhit K_def hK_def)
    have hmaps : ∀ K0 ∈ sinksHK h, pick K0 ∈ imgSet f w' := by
      intro K0 hK0
      simp only [pick, dif_pos hK0]
      have hmem := Classical.choose_spec (hhit K0 hK0)
      rw [Finset.mem_inter] at hmem
      rcases Finset.mem_image.mp hmem.1 with ⟨z, _, hzEq⟩
      rw [← hzEq]; exact (mem_imgSet f).mpr ⟨z, rfl⟩
    have hinj : Set.InjOn pick (sinksHK h) := by
      intro K1 hK1 K2 hK2 hEq
      by_contra hne
      simp only [Finset.mem_coe] at hK1 hK2
      simp only [pick, dif_pos hK1, dif_pos hK2] at hEq
      have h1 := (Finset.mem_inter.mp (Classical.choose_spec (hhit K1 hK1))).2
      have h2 := (Finset.mem_inter.mp (Classical.choose_spec (hhit K2 hK2))).2
      rw [hEq] at h1
      have hdisj := sinkSCC_disjoint h (Finset.mem_filter.mp hK1).2 (Finset.mem_filter.mp hK2).2 hne
      exact Finset.disjoint_left.mp hdisj h1 h2
    calc (sinksHK h).card ≤ (imgSet f w').card :=
          Finset.card_le_card_of_injOn pick hmaps hinj
      _ ≤ (imgSet f w).card := card_imgSet_append_le f w _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Key coupling step inside a terminal cycle block:**
    If `R ⊆ C` meets every sink SCC of `H_K` and `R ≠ C`, then there exists an excursion
    `steps` of length `≤ K` from `x ∈ C` to `y ∈ C` and `0 ≤ t ≤ rotBudget h` such that
    `a^[t] (a^[k_a] x) ∉ R` and `a^[t] y ∈ R`. -/
lemma exists_expanding_short_excursion {R : Finset (Fin n)} (hRC : R ⊆ cyclicSet h.a)
    (hRhit : ∀ K0 ∈ sinksHK h, (R ∩ K0).Nonempty) (hRne : R ≠ cyclicSet h.a) :
    ∃ (steps : List (Option (Fin k))) (x y : Fin n) (t : ℕ),
      IsExcursion h steps x y ∧
      steps.length ≤ horizon h ∧
      t ≤ rotBudget h ∧
      (h.a^[t]) ((h.a^[stepsACount steps]) x) ∉ R ∧
      (h.a^[t]) y ∈ R := by
  classical
  -- A vertex `c ∈ C` is in a coarse sink SCC iff `∀ y, CoarseReach h (hasArcHK h) c y → CoarseReach h (hasArcHK h) y c`.
  let isCoarseSink : Fin n → Prop := fun c =>
    c ∈ cyclicSet h.a ∧ ∀ y, CoarseReach h (hasArcHK h) c y → CoarseReach h (hasArcHK h) y c
  by_cases hTerm : ∃ c, isCoarseSink c ∧ c ∉ R
  · -- Case A: some coarse sink block `C_T` is not contained in `R`!
    obtain ⟨c0, ⟨hc0C, hc0_sink⟩, hc0_notR⟩ := hTerm
    -- Suppose for contradiction that NO generating excursion inside `C_T` has a short translate `t ≤ b` entering `R`!
    by_contra hno
    push_neg at hno
    -- Define `CT := {z ∈ C | CoarseReach h (hasArcHK h) c0 z}`
    let CT : Fin n → Prop := fun z => CoarseReach h (hasArcHK h) c0 z
    -- For every generating excursion `steps` (`|steps| ≤ K`) with `CT (a^[k_a] x)` and `CT y`:
    -- `∀ t ≤ b, a^[t] y ∈ R → a^[t] (a^[k_a] x) ∈ R`!
    -- Therefore, density `dens(z) := |R ∩ cycleOf z| / |cycleOf z| : ℚ` satisfies `dens(a^[k_a] x) ≥ dens(y)`!
    let dens : Fin n → ℚ := fun z => ((R ∩ cycleOf h z).card : ℚ) / (cycleLen h z : ℚ)
    have hdens_sameCycle : ∀ p q, SameCycle h.a p q → dens p = dens q := by
      intro p q hpq; simp only [dens, cycleLen, cycleOf_eq_of_sameCycle h hpq]
    -- Helper: averaging a cycle indicator with uniform weights
    have hsum_cycle : ∀ z ∈ cyclicSet h.a,
        ∑ i ∈ Finset.range (cycleLen h z), (if (h.a^[i]) z ∈ R then (1 : ℚ) else 0) =
          ((R ∩ cycleOf h z).card : ℚ) := by
      intro z hz
      obtain ⟨hcycEq, _, hinj⟩ := cycleOf_eq_image h hz
      rw [Finset.sum_boole, Nat.cast_inj]
      have himg : ((Finset.range (cycleLen h z)).filter fun i => (h.a^[i]) z ∈ R).image (fun i => (h.a^[i]) z) =
          R ∩ cycleOf h z := by
        ext q
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter, hcycEq]
        constructor
        · rintro ⟨i, ⟨hi, hmem⟩, rfl⟩; exact ⟨hmem, ⟨i, hi, rfl⟩⟩
        · rintro ⟨hmem, ⟨i, hi, rfl⟩⟩; exact ⟨i, ⟨hi, hmem⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    -- Helper: for any generating excursion `steps` (`|steps| ≤ K`) from `x` to `y`, with `u = a^[k_a] x`,
    -- `dens u ≥ dens y`, AND if `dens u = dens y`, then `∀ t, a^[t] u ∈ R ↔ a^[t] y ∈ R`!
    have harc_dens : ∀ (steps : List (Option (Fin k))) (x y : Fin n),
        IsExcursion h steps x y → steps.length ≤ horizon h →
        let u := (h.a^[stepsACount steps]) x
        dens y ≤ dens u ∧ (dens y = dens u → ∀ t : ℕ, (h.a^[t]) u ∈ R ↔ (h.a^[t]) y ∈ R) := by
      intro steps x y hex hlen
      set u := (h.a^[stepsACount steps]) x
      have hxC : x ∈ cyclicSet h.a := hex.2.1
      have huC : u ∈ cyclicSet h.a := a_iter_mem_cyclicSet h.a hxC _
      have hyC : y ∈ cyclicSet h.a := hex.2.2.1
      set d := cycleLen h u
      set e := cycleLen h y
      have hd1 : 1 ≤ d := cycleLen_pos h huC
      have he1 : 1 ≤ e := cycleLen_pos h hyC
      obtain ⟨hcycU, hperU, _⟩ := cycleOf_eq_image h huC
      obtain ⟨hcycY, hperY, _⟩ := cycleOf_eq_image h hyC
      have himp_short : ∀ t ≤ rotBudget h, (h.a^[t]) y ∈ R → (h.a^[t]) u ∈ R := by
        intro t ht hyR
        by_contra huR
        exact hno steps x y t hex hlen ht huR hyR
      by_cases hsame : SameCycle h.a u y
      · -- Same cycle: `d = e`, `d - 1 ≤ rotBudget h`!
        have hde : d = e := by simp only [d, e, cycleLen, cycleOf_eq_of_sameCycle h hsame]
        have hd_le_b : d - 1 ≤ rotBudget h := by
          unfold rotBudget
          split_ifs with hmc
          · -- Multi-cycle: `d < |C|`, so `d - 1 ≤ |C| - 2`!
            obtain ⟨p1, hp1C, p2, hp2C, hnot⟩ := hmc
            have hnot_all : ∃ z ∈ cyclicSet h.a, ¬ SameCycle h.a u z := by
              by_cases h1 : SameCycle h.a u p1
              · exact ⟨p2, hp2C, fun h2 => hnot (sameCycle_trans h.a (sameCycle_symm h.a h1) h2)⟩
              · exact ⟨p1, hp1C, h1⟩
            obtain ⟨z, hzC, hnotz⟩ := hnot_all
            have hsub : cycleOf h u ⊂ cyclicSet h.a := by
              rw [ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun hEq => hnotz ?_⟩
              have : z ∈ cycleOf h u := hEq ▸ hzC
              exact (Finset.mem_filter.mp this).2
            have hlt : d < (cyclicSet h.a).card := Finset.card_lt_card hsub
            omega
          · have hle : d ≤ (cyclicSet h.a).card := Finset.card_le_card (Finset.filter_subset _ _)
            omega
        have hdens_eq : dens y = dens u := hdens_sameCycle y u (sameCycle_symm h.a hsame)
        refine ⟨le_of_eq hdens_eq, fun _ t => ?_⟩
        -- On `0 ≤ s < d`, `a^[s] y ∈ R → a^[s] u ∈ R`, and both sums over `range d` equal `|R ∩ cycleOf u|`,
        -- so `a^[s] u ∈ R ↔ a^[s] y ∈ R` for all `s < d`, hence for all `t : ℕ`!
        have hsum_eq :
            ∑ s ∈ Finset.range d, (if (h.a^[s]) u ∈ R then (1 : ℚ) else 0) =
            ∑ s ∈ Finset.range d, (if (h.a^[s]) y ∈ R then (1 : ℚ) else 0) := by
          rw [hsum_cycle u huC, hde, hsum_cycle y hyC, cycleOf_eq_of_sameCycle h hsame]
        have hle_pt : ∀ s ∈ Finset.range d,
            (if (h.a^[s]) y ∈ R then (1 : ℚ) else 0) ≤ (if (h.a^[s]) u ∈ R then (1 : ℚ) else 0) := by
          intro s hs
          rw [Finset.mem_range] at hs
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (himp_short s (by omega) h1) h2
          · norm_num
          · exact le_rfl
        have heq_pt : ∀ s ∈ Finset.range d,
            (if (h.a^[s]) y ∈ R then (1 : ℚ) else 0) = (if (h.a^[s]) u ∈ R then (1 : ℚ) else 0) :=
          (Finset.sum_eq_sum_iff_of_le hle_pt).mp hsum_eq.symm
        -- Reduce `t` mod `d`
        have hper_mod : ∀ {q : Fin n}, (h.a^[d]) q = q → (h.a^[t]) q = (h.a^[t % d]) q := by
          intro q hq
          conv_lhs => rw [← Nat.div_add_mod t d]
          rw [add_comm, Function.iterate_add_apply]
          have hmul : ∀ m, (h.a^[d * m]) q = q := by
            intro m; induction m with
            | zero => rfl
            | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hq, ih]
          rw [hmul]
        rw [hper_mod hperU, hper_mod (hde ▸ hperY)]
        have hpt := heq_pt (t % d) (Finset.mem_range.mpr (Nat.mod_lt t (by omega)))
        by_cases h1 : (h.a^[t % d]) u ∈ R <;> by_cases h2 : (h.a^[t % d]) y ∈ R <;> simp_all
      · -- Distinct cycles: `IsMultiCycle h` holds, `d + e ≤ |C|`, so `d + e - gcd(d, e) - 1 ≤ rotBudget h`!
        have hmc : IsMultiCycle h := ⟨u, huC, y, hyC, hsame⟩
        have hde_le : d + e ≤ (cyclicSet h.a).card := by
          have hdisj := cycleOf_disjoint_of_not_sameCycle h hsame
          have hsub : cycleOf h u ∪ cycleOf h y ⊆ cyclicSet h.a :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at this
          exact this
        set g := Nat.gcd d e
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
        have hbound_b : d + e - g - 1 ≤ rotBudget h := by
          unfold rotBudget; rw [if_pos hmc]; omega
        -- Weighted sum of `1_R(a^[t] u)` equals `dens u` (by Lemma 3(1) left marginal!)
        have hper_u : ∀ t, (h.a^[t]) u = (h.a^[t % d]) u := by
          intro t; conv_lhs => rw [← Nat.div_add_mod t d]
          rw [add_comm, Function.iterate_add_apply]
          have hmul : ∀ m, (h.a^[d * m]) u = u := by
            intro m; induction m with
            | zero => rfl
            | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hperU, ih]
          rw [hmul]
        have hper_y : ∀ t, (h.a^[t]) y = (h.a^[t % e]) y := by
          intro t; conv_lhs => rw [← Nat.div_add_mod t e]
          rw [add_comm, Function.iterate_add_apply]
          have hmul : ∀ m, (h.a^[e * m]) y = y := by
            intro m; induction m with
            | zero => rfl
            | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hperY, ih]
          rw [hmul]
        have havg_u : ∑ t ∈ Finset.range (d + e - g),
            couplingWeight d e t * (if (h.a^[t]) u ∈ R then (1 : ℚ) else 0) = dens u := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ => t % d) (t := Finset.range d)
            (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega)))]
          have hinner : ∀ i ∈ Finset.range d,
              ∑ t ∈ (Finset.range (d + e - g)).filter (· % d = i),
                couplingWeight d e t * (if (h.a^[t]) u ∈ R then (1 : ℚ) else 0) =
              (1 / (d : ℚ)) * (if (h.a^[i]) u ∈ R then (1 : ℚ) else 0) := by
            intro i hi
            have hcong : ∑ t ∈ (Finset.range (d + e - g)).filter (· % d = i),
                couplingWeight d e t * (if (h.a^[t]) u ∈ R then (1 : ℚ) else 0) =
                ∑ t ∈ (Finset.range (d + e - g)).filter (· % d = i),
                couplingWeight d e t * (if (h.a^[i]) u ∈ R then (1 : ℚ) else 0) := by
              apply Finset.sum_congr rfl
              intro t ht; rw [Finset.mem_filter] at ht; rw [hper_u t, ht.2]
            rw [hcong, ← Finset.sum_mul, couplingWeight_marginal_left hd1 he1 (Finset.mem_range.mp hi)]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_cycle u huC]
          simp only [dens, d]; ring
        have havg_y : ∑ t ∈ Finset.range (d + e - g),
            couplingWeight d e t * (if (h.a^[t]) y ∈ R then (1 : ℚ) else 0) = dens y := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ => t % e) (t := Finset.range e)
            (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t (by omega)))]
          have hinner : ∀ j ∈ Finset.range e,
              ∑ t ∈ (Finset.range (d + e - g)).filter (· % e = j),
                couplingWeight d e t * (if (h.a^[t]) y ∈ R then (1 : ℚ) else 0) =
              (1 / (e : ℚ)) * (if (h.a^[j]) y ∈ R then (1 : ℚ) else 0) := by
            intro j hj
            have hcong : ∑ t ∈ (Finset.range (d + e - g)).filter (· % e = j),
                couplingWeight d e t * (if (h.a^[t]) y ∈ R then (1 : ℚ) else 0) =
                ∑ t ∈ (Finset.range (d + e - g)).filter (· % e = j),
                couplingWeight d e t * (if (h.a^[j]) y ∈ R then (1 : ℚ) else 0) := by
              apply Finset.sum_congr rfl
              intro t ht; rw [Finset.mem_filter] at ht; rw [hper_y t, ht.2]
            rw [hcong, ← Finset.sum_mul, couplingWeight_marginal_right hd1 he1 (Finset.mem_range.mp hj)]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_cycle y hyC]
          simp only [dens, e]; ring
        have hle_pt : ∀ t ∈ Finset.range (d + e - g),
            couplingWeight d e t * (if (h.a^[t]) y ∈ R then (1 : ℚ) else 0) ≤
            couplingWeight d e t * (if (h.a^[t]) u ∈ R then (1 : ℚ) else 0) := by
          intro t ht
          rw [Finset.mem_range] at ht
          have hwpos : 0 < couplingWeight d e t := couplingWeight_pos hd1 he1 ht
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hwpos)
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (himp_short t (by omega) h1) h2
          · norm_num
          · exact le_rfl
        refine ⟨by rw [← havg_y, ← havg_u]; exact Finset.sum_le_sum hle_pt, fun hEq => ?_⟩
        rw [← havg_y, ← havg_u] at hEq
        have heq_pt := (Finset.sum_eq_sum_iff_of_le hle_pt).mp hEq
        apply coupling_agree_all hd1 he1 hperU hperY (fun z => z ∈ R)
        intro t ht
        have hpt := heq_pt t (Finset.mem_range.mpr ht)
        have hwne : couplingWeight d e t ≠ 0 := ne_of_gt (couplingWeight_pos hd1 he1 ht)
        have hval := mul_left_cancel₀ hwne hpt
        by_cases h1 : (h.a^[t]) u ∈ R <;> by_cases h2 : (h.a^[t]) y ∈ R <;> simp_all
    -- Deduce `dens` is non-increasing along EVERY `CoarseReach` path in `H_K`!
    have hdens_mono : ∀ p q, CoarseReach h (hasArcHK h) p q → dens q ≤ dens p := by
      intro p q hpq
      induction hpq with
      | refl => exact le_rfl
      | tail _ hstep ih =>
        rcases hstep with hsc | harc
        · rw [← hdens_sameCycle _ _ hsc]; exact ih
        · obtain ⟨_, _, steps, x, y, t, hex, hlen, rfl, rfl⟩ := harc
          have h1 := (harc_dens steps x y hex hlen).1
          have hsc1 : SameCycle h.a ((h.a^[stepsACount steps]) x) ((h.a^[t]) ((h.a^[stepsACount steps]) x)) :=
            ⟨a_iter_mem_cyclicSet h.a hex.2.1 _, a_iter_mem_cyclicSet h.a (a_iter_mem_cyclicSet h.a hex.2.1 _) _, t, rfl⟩
          have hsc2 : SameCycle h.a y ((h.a^[t]) y) := ⟨hex.2.2.1, a_iter_mem_cyclicSet h.a hex.2.2.1 _, t, rfl⟩
          rw [← hdens_sameCycle _ _ hsc2]
          rw [← hdens_sameCycle _ _ hsc1] at ih
          exact h1.trans ih
    -- Therefore `dens` is constant on `CT`, so `1_R` is constant along EVERY `H_K`-arc inside `CT`!
    have hR_const_arc : ∀ u v, CT u → hasArcHK h u v → (u ∈ R ↔ v ∈ R) := by
      intro u v huCT harc
      have hvCT : CT v := Relation.ReflTransGen.tail huCT (Or.inr harc)
      have hvu : CoarseReach h (hasArcHK h) v u := Relation.ReflTransGen.trans (hc0_sink v hvCT) huCT
      have hdeq : dens v = dens u :=
        le_antisymm (hdens_mono u v (Relation.ReflTransGen.single (Or.inr harc))) (hdens_mono v u hvu)
      obtain ⟨_, _, steps, x, y, t, hex, hlen, rfl, rfl⟩ := harc
      have hsc1 : SameCycle h.a ((h.a^[stepsACount steps]) x) ((h.a^[t]) ((h.a^[stepsACount steps]) x)) :=
        ⟨a_iter_mem_cyclicSet h.a hex.2.1 _, a_iter_mem_cyclicSet h.a (a_iter_mem_cyclicSet h.a hex.2.1 _) _, t, rfl⟩
      have hsc2 : SameCycle h.a y ((h.a^[t]) y) := ⟨hex.2.2.1, a_iter_mem_cyclicSet h.a hex.2.2.1 _, t, rfl⟩
      rw [← hdens_sameCycle _ _ hsc2, ← hdens_sameCycle _ _ hsc1] at hdeq
      exact (harc_dens steps x y hex hlen).2 hdeq t
    -- Finally, `K0 := {w ∈ C | DigraphReach (hasArcHK h) c0 w}` is a sink SCC of `H_K` containing `c0`,
    -- so `K0` meets `R`, hence `c0 ∈ R`, contradicting `hc0_notR`!
    let K0 : Finset (Fin n) := (cyclicSet h.a).filter fun w => DigraphReach (hasArcHK h) c0 w
    have hK0_sink : IsSinkSCC h (hasArcHK h) K0 := by
      refine ⟨⟨c0, Finset.mem_filter.mpr ⟨hc0C, Relation.ReflTransGen.refl⟩⟩, Finset.filter_subset _ _, ?_, ?_⟩
      · intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        -- Every `H_K`-arc inside `CT` is reversible, so `c0 → u` reverses to `u → c0`!
        have huc0 : DigraphReach (hasArcHK h) u c0 := by
          have hr := hu.2
          clear hu
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b c hrb hbc ih =>
            have hbCT : CT b := Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hrb
            exact Relation.ReflTransGen.trans (hk_arc_reversible_in_coarse_sink h hc0C hc0_sink hbCT hbc) ih
        exact Relation.ReflTransGen.trans huc0 hv.2
      · intro u hu v huv
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨huv.2.1, Relation.ReflTransGen.tail hu.2 huv⟩
    have hK0_mem : K0 ∈ sinksHK h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK0_sink⟩
    obtain ⟨w, hw⟩ := hRhit K0 hK0_mem
    rw [Finset.mem_inter, Finset.mem_filter] at hw
    -- Transfer `w ∈ R` back to `c0 ∈ R` along `DigraphReach (hasArcHK h) c0 w`!
    have htrans : ∀ z, DigraphReach (hasArcHK h) c0 z → (c0 ∈ R ↔ z ∈ R) := by
      intro z hrz
      induction hrz with
      | refl => exact Iff.rfl
      | @tail b c hrb hbc ih =>
        have hbCT : CT b := Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hrb
        exact ih.trans (hR_const_arc b c hbCT hbc)
    exact hc0_notR ((htrans w hw.2.2).mpr hw.1)
  · -- Case B: every coarse sink SCC is already contained in `R`, and `R ≠ C`!
    push_neg at hTerm
    obtain ⟨z0, hz0C, hz0_notR⟩ : ∃ z0 ∈ cyclicSet h.a, z0 ∉ R := by
      by_contra hall; push_neg at hall
      exact hRne (Finset.Subset.antisymm hRC hall)
    -- `z0` reaches some coarse sink SCC (in `CoarseReach h (hasArcHK h)`)!
    have hreach_csink : ∃ c, isCoarseSink c ∧ CoarseReach h (hasArcHK h) z0 c := by
      -- Apply `exists_reach_sink_of_finite` to the relation `R_coarse a b := SameCycle a b ∨ hasArcHK a b`!
      have hRC_rel : ∀ a b, (SameCycle h.a a b ∨ hasArcHK h a b) → a ∈ cyclicSet h.a ∧ b ∈ cyclicSet h.a := by
        intro a b hab
        rcases hab with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
      obtain ⟨c, hcC, hzc, hcsink⟩ := exists_reach_sink_of_finite h hRC_rel hz0C
      exact ⟨c, ⟨hcC, hcsink⟩, hzc⟩
    obtain ⟨c, hc_sink, hzc⟩ := hreach_csink
    -- Along `hzc`, `cycleOf z0 ⊄ R` while `cycleOf c ⊆ R` (since every element of `cycleOf c` is a coarse sink!)
    have hc_full : cycleOf h c ⊆ R := by
      intro w hw
      rw [cycleOf, Finset.mem_filter] at hw
      apply hTerm w ⟨hw.1, fun y hwy => ?_⟩
      have hcy : CoarseReach h (hasArcHK h) c y :=
        Relation.ReflTransGen.head (Or.inl hw.2) hwy
      exact Relation.ReflTransGen.tail (hc_sink.2 y hcy) (Or.inl hw.2)
    -- Find an `H_K`-arc `u → v` with `¬ cycleOf u ⊆ R` and `cycleOf v ⊆ R`!
    have hex_arc : ∃ u v, hasArcHK h u v ∧ ¬ (cycleOf h u ⊆ R) ∧ cycleOf h v ⊆ R := by
      have hz0_notfull : ¬ (cycleOf h z0 ⊆ R) := fun hsub =>
        hz0_notR (hsub (Finset.mem_filter.mpr ⟨hz0C, sameCycle_refl h.a hz0C⟩))
      clear hTerm hc_sink
      induction hzc with
      | refl => exact absurd hc_full hz0_notfull
      | @tail b d hzb hbd ih =>
        by_cases hb_full : cycleOf h b ⊆ R
        · exact ih hb_full
        · rcases hbd with hsc | harc
          · rw [← cycleOf_eq_of_sameCycle h hsc] at hc_full
            exact absurd hc_full hb_full
          · exact ⟨b, d, harc, hb_full, hc_full⟩
    obtain ⟨u, v, ⟨huC, hvC, steps, x, y, t0, hex, hlen, rfl, rfl⟩, hu_notfull, hv_full⟩ := hex_arc
    set u0 := (h.a^[stepsACount steps]) x
    have hu0C : u0 ∈ cyclicSet h.a := a_iter_mem_cyclicSet h.a hex.2.1 _
    have hyC : y ∈ cyclicSet h.a := hex.2.2.1
    -- `cycleOf u0 = cycleOf (a^[t0] u0)` is not contained in `R`, while `cycleOf y = cycleOf (a^[t0] y) ⊆ R`!
    have hsc_u : SameCycle h.a u0 ((h.a^[t0]) u0) := ⟨hu0C, huC, t0, rfl⟩
    have hsc_y : SameCycle h.a y ((h.a^[t0]) y) := ⟨hyC, hvC, t0, rfl⟩
    have hu0_notfull : ¬ (cycleOf h u0 ⊆ R) := by rwa [cycleOf_eq_of_sameCycle h hsc_u]
    have hy_full : cycleOf h y ⊆ R := by rwa [cycleOf_eq_of_sameCycle h hsc_y]
    -- Hence `u0` and `y` lie in DISTINCT cycles, so `IsMultiCycle h` holds and `cycleLen u0 ≤ m - 1`!
    have hnot_same : ¬ SameCycle h.a u0 y := fun hs =>
      hu0_notfull (by rw [cycleOf_eq_of_sameCycle h hs]; exact hy_full)
    have hmc : IsMultiCycle h := ⟨u0, hu0C, y, hyC, hnot_same⟩
    obtain ⟨hcycU0, _, _⟩ := cycleOf_eq_image h hu0C
    have hex_t : ∃ t < cycleLen h u0, (h.a^[t]) u0 ∉ R := by
      by_contra hall; push_neg at hall
      apply hu0_notfull
      rw [hcycU0]
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      exact hall t (Finset.mem_range.mp ht)
    obtain ⟨t, ht_lt, ht_notR⟩ := hex_t
    have hlen_lt : cycleLen h u0 < (cyclicSet h.a).card := by
      have hss : cycleOf h u0 ⊂ cyclicSet h.a := ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun hEq => hnot_same (by
          have : y ∈ cycleOf h u0 := hEq ▸ hyC; exact (Finset.mem_filter.mp this).2)⟩
      exact Finset.card_lt_card hss
    have ht_le_b : t ≤ rotBudget h := by unfold rotBudget; rw [if_pos hmc]; omega
    have hty_inR : (h.a^[t]) y ∈ R :=
      hy_full (Finset.mem_filter.mpr ⟨a_iter_mem_cyclicSet h.a hyC t, hyC, a_iter_mem_cyclicSet h.a hyC t, t, rfl⟩)
    exact ⟨steps, x, y, t, hex, hlen, ht_le_b, ht_notR, hty_inR⟩

/-- **Theorem 3(2), sufficiency:** Every subset `S ⊆ C` intersecting every sink SCC of `H_K`
    is attained as `imgSet f u = S` by a word `u` of length at most `ℓ + (m - |S|) * (K + b)`. -/
theorem general_map_cyclic_image_achievable {S : Finset (Fin n)} (hSC : S ⊆ cyclicSet h.a)
    (hShit : ∀ K0 ∈ sinksHK h, (S ∩ K0).Nonempty) :
    ∃ u : List (Fin k), imgSet f u = S ∧
      u.length ≤ transHeight h.a + ((cyclicSet h.a).card - S.card) * (horizon h + rotBudget h) := by
  classical
  -- First prove backward extension on `C`: by induction on `d = |C| - |R|`, produce `v` of length
  -- `≤ d * (K + b)` with `C.image (v.foldl f) = R`!
  have hback : ∀ d : ℕ, ∀ R : Finset (Fin n), R ⊆ cyclicSet h.a →
      (∀ K0 ∈ sinksHK h, (R ∩ K0).Nonempty) → (cyclicSet h.a).card - R.card = d →
      ∃ v : List (Fin k),
        (cyclicSet h.a).image (fun z => v.foldl f z) = R ∧
        v.length ≤ d * (horizon h + rotBudget h) := by
    intro d
    induction d with
    | zero =>
      intro R hRC _ hd
      have hEq : R = cyclicSet h.a := Finset.eq_of_subset_of_card_le hRC (by omega)
      refine ⟨[], by simp [hEq], Nat.zero_le _⟩
    | succ d ih =>
      intro R hRC hRhit hd
      have hRne : R ≠ cyclicSet h.a := fun hEq => by rw [hEq] at hd; omega
      obtain ⟨steps, x, y, t, hex, hlen, ht, hnotR, hmemR⟩ :=
        exists_expanding_short_excursion h hRC hRhit hRne
      let w0 := stepsWord h steps ++ List.replicate t h.aIdx
      let R' := (cyclicSet h.a).filter fun z => w0.foldl f z ∈ R
      obtain ⟨hR'eq, hx_not⟩ := excursion_preimage h hex hRC hnotR hmemR
      have hR'C : R' ⊆ cyclicSet h.a := Finset.filter_subset _ _
      have hR'card : R'.card = R.card + 1 := by
        dsimp only [R', w0]
        rw [hR'eq, Finset.card_insert_of_notMem hx_not]
        -- `pInv^[k_a + t]` is injective on `C` (hence on `R ⊆ C`)!
        have hinj : Set.InjOn ((pInv h.a)^[stepsACount steps + t]) R := by
          intro a ha b hb hab
          have := congrArg (h.a^[stepsACount steps + t]) hab
          rw [a_iter_pInv_iter h.a (hRC ha), a_iter_pInv_iter h.a (hRC hb)] at this
          exact this
        rw [Finset.card_image_of_injOn hinj]
      -- `R'` still meets every sink SCC of `H_K` (since `R.image (pInv^[k_a + t]) ⊆ R'`)!
      have hR'hit : ∀ K0 ∈ sinksHK h, (R' ∩ K0).Nonempty := by
        intro K0 hK0
        have hiter_a_sink : ∀ r {T : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) T →
            IsSinkSCC h (hasArcHK h) (T.image (h.a^[r])) := by
          intro r; induction r with
          | zero => intro T hT; simpa using hT
          | succ r ihr =>
            intro T hT
            have h1 : T.image (h.a^[r + 1]) = (T.image (h.a^[r])).image h.a := by
              rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' h.a r x
            rw [h1]; exact sinkSCC_image_a h (ihr hT)
        have hK0_mem : K0.image (h.a^[stepsACount steps + t]) ∈ sinksHK h :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiter_a_sink _ (Finset.mem_filter.mp hK0).2⟩
        obtain ⟨q, hq⟩ := hRhit _ hK0_mem
        rw [Finset.mem_inter] at hq
        rcases Finset.mem_image.mp hq.2 with ⟨z, hzK0, rfl⟩
        have hzC : z ∈ cyclicSet h.a := (Finset.mem_filter.mp hK0).2.2.1 hzK0
        have hzR' : z ∈ R' := by
          dsimp only [R', w0]; rw [hR'eq]
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨_, hq.1, pInv_iter_a_iter h.a hzC _⟩
        exact ⟨z, Finset.mem_inter.mpr ⟨hzR', hzK0⟩⟩
      have hR_lt : R.card < (cyclicSet h.a).card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hRC, hRne⟩)
      obtain ⟨v1, hv1_img, hv1_len⟩ := ih R' hR'C hR'hit (by omega)
      -- Now `v := v1 ++ w0` maps `C` onto `R`!
      have himg : (cyclicSet h.a).image (fun z => (v1 ++ w0).foldl f z) = R := by
        have h1 : (cyclicSet h.a).image (fun z => (v1 ++ w0).foldl f z) = R'.image (fun z => w0.foldl f z) := by
          rw [← hv1_img]; ext q; simp [List.foldl_append]
        rw [h1]
        apply Finset.Subset.antisymm
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          exact (Finset.mem_filter.mp hz).2
        · -- Surjectivity onto `R`: every `s ∈ R` is hit by `pInv^[k_a + t] s ∈ R'`!
          intro s hsR
          have hz_in : ((pInv h.a)^[stepsACount steps + t]) s ∈ R' := by
            dsimp only [R', w0]; rw [hR'eq]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hsR, rfl⟩)
          have hrep : ∀ r q, (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
            intro r; induction r with
            | zero => intro q; rfl
            | succ r ihr => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ihr, Function.iterate_succ_apply]
          have hne_x : ((pInv h.a)^[stepsACount steps + t]) s ≠ x := fun hEq =>
            hx_not (Finset.mem_image.mpr ⟨s, hsR, hEq⟩)
          have hval : w0.foldl f (((pInv h.a)^[stepsACount steps + t]) s) = s := by
            simp only [w0, List.foldl_append, hrep]
            rw [(excursion_action h hex).2 _ (pInv_iter_mem_cyclicSet h.a (hRC hsR) _) hne_x,
              ← Function.iterate_add_apply, Nat.add_comm t (stepsACount steps),
              a_iter_pInv_iter h.a (hRC hsR)]
          exact Finset.mem_image.mpr ⟨_, hz_in, hval⟩
      refine ⟨v1 ++ w0, himg, ?_⟩
      simp only [w0, stepsWord, List.length_append, List.length_map, List.length_replicate]
      rw [Nat.succ_mul]
      omega
  obtain ⟨v, hv_img, hv_len⟩ := hback _ S hSC hShit rfl
  -- Prepend `a^ℓ` so `imgSet f (a^ℓ ++ v) = C.image (v.foldl f) = S`!
  let u := List.replicate (transHeight h.a) h.aIdx ++ v
  have hrep : ∀ r q, (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
    intro r; induction r with
    | zero => intro q; rfl
    | succ r ihr => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ihr, Function.iterate_succ_apply]
  refine ⟨u, ?_, ?_⟩
  · have h1 : imgSet f u = (imgSet f (List.replicate (transHeight h.a) h.aIdx)).image (fun z => v.foldl f z) :=
      imgSet_append f _ v
    have h2 : imgSet f (List.replicate (transHeight h.a) h.aIdx) = cyclicSet h.a := by
      rw [← image_a_transHeight h.a]
      ext q; simp [imgSet, hrep]
    rw [h1, h2, hv_img]
  · simp only [u, List.length_append, List.length_replicate]
    omega

/-- **Theorem 3(3), minimum-rank word with first-step rotation saving:**
    If `r = (sinksHK h).card < m = |C|`, there exists a word `u` of rank `r` and length
    at most `ℓ + (m - r) * K + (m - r - 1) * b`. -/
theorem general_map_min_rank_word (hlt : (sinksHK h).card < (cyclicSet h.a).card) :
    ∃ u : List (Fin k),
      (imgSet f u).card = (sinksHK h).card ∧
      u.length ≤ transHeight h.a +
        ((cyclicSet h.a).card - (sinksHK h).card) * horizon h +
        ((cyclicSet h.a).card - (sinksHK h).card - 1) * rotBudget h := by
  classical
  -- First find a generating excursion `steps` (`|steps| ≤ K`) with `u0 = a^[k_a] x ≠ y` where
  -- `y ∈ K0` (for some `K0 ∈ sinksHK h`) and either `u0 ∈ K0` or `u0 ∉ ⋃ sinksHK h`!
  have hex_first : ∃ (steps : List (Option (Fin k))) (x y : Fin n) (K0 : Finset (Fin n)),
      K0 ∈ sinksHK h ∧ IsExcursion h steps x y ∧ steps.length ≤ horizon h ∧
      y ∈ K0 ∧ (h.a^[stepsACount steps]) x ≠ y ∧
      ((h.a^[stepsACount steps]) x ∈ K0 ∨ ∀ K1 ∈ sinksHK h, (h.a^[stepsACount steps]) x ∉ K1) := by
    -- Case 1: some `K0 ∈ sinksHK h` has `|K0| ≥ 2` (so it has an internal `H_K`-arc `u1 → y1` with `u1 ≠ y1`)
    by_cases hbig : ∃ K0 ∈ sinksHK h, 2 ≤ K0.card
    · obtain ⟨K0, hK0, hK0_card⟩ := hbig
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K0.card)
      have hreach := (Finset.mem_filter.mp hK0).2.2.2.1 a ha b hb
      -- Extract a non-trivial step `u1 → y1` with `u1 ≠ y1` inside `K0`!
      have hstep : ∃ u1 y1, u1 ∈ K0 ∧ y1 ∈ K0 ∧ u1 ≠ y1 ∧ hasArcHK h u1 y1 := by
        induction hreach with
        | refl => exact absurd rfl hab
        | @tail p q hap hpq ih =>
          by_cases hp : a = p
          · subst hp; exact ⟨a, q, ha, hb, hab, hpq⟩
          · exact ih (by
              -- `p ∈ K0` since `K0` is closed under `hasArcHK h`
              clear hpq ih hab hb hp
              induction hap with
              | refl => exact ha
              | tail _ hs ihs => exact (Finset.mem_filter.mp hK0).2.2.2.2 _ ihs _ hs) hp
      obtain ⟨u1, y1, hu1K0, hy1K0, hne1, _, _, steps, x, y, t, hex, hlen, hu1_eq, hy1_eq⟩ := hstep
      -- Shift `K0` back by `pInv^[t]` so `t = 0`!
      have hiter_pInv_sink : ∀ r {T : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) T →
          IsSinkSCC h (hasArcHK h) (T.image ((pInv h.a)^[r])) := by
        intro r; induction r with
        | zero => intro T hT; simpa using hT
        | succ r ihr =>
          intro T hT
          have h1 : T.image ((pInv h.a)^[r + 1]) = (T.image ((pInv h.a)^[r])).image (pInv h.a) := by
            rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' (pInv h.a) r x
          rw [h1]; exact sinkSCC_image_pInv h (ihr hT)
      let K0' := K0.image ((pInv h.a)^[t])
      have hK0'_mem : K0' ∈ sinksHK h :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiter_pInv_sink t (Finset.mem_filter.mp hK0).2⟩
      have hy_in : y ∈ K0' := Finset.mem_image.mpr ⟨y1, hy1K0, by rw [hy1_eq, pInv_iter_a_iter h.a hex.2.2.1 t]⟩
      have hu_in : (h.a^[stepsACount steps]) x ∈ K0' :=
        Finset.mem_image.mpr ⟨u1, hu1K0, by rw [hu1_eq, pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hex.2.1 _) t]⟩
      have hne0 : (h.a^[stepsACount steps]) x ≠ y := fun hEq => hne1 (by rw [hu1_eq, hy1_eq, hEq])
      exact ⟨steps, x, y, K0', hK0'_mem, hex, hlen, hy_in, hne0, Or.inl hu_in⟩
    · -- Case 2: every sink SCC is a singleton, so `|⋃ sinksHK h| = r < m = |C|`!
      push_neg at hbig
      let U_sinks : Finset (Fin n) := (sinksHK h).biUnion id
      have hU_card : U_sinks.card ≤ (sinksHK h).card := by
        calc U_sinks.card ≤ ∑ K0 ∈ sinksHK h, K0.card := Finset.card_biUnion_le
          _ ≤ ∑ _K0 ∈ sinksHK h, 1 := Finset.sum_le_sum fun K0 hK0 => by have := hbig K0 hK0; omega
          _ = (sinksHK h).card := by simp
      have hU_sub : U_sinks ⊆ cyclicSet h.a := by
        intro q hq; rcases Finset.mem_biUnion.mp hq with ⟨K0, hK0, hqK0⟩
        exact (Finset.mem_filter.mp hK0).2.2.1 hqK0
      obtain ⟨z0, hz0C, hz0_not⟩ : ∃ z0 ∈ cyclicSet h.a, z0 ∉ U_sinks := by
        by_contra hall; push_neg at hall
        have := Finset.card_le_card hall
        omega
      -- `z0` reaches some sink SCC of `H_K`!
      obtain ⟨v, hvC, hzv, hvsink⟩ :=
        exists_reach_sink_of_finite h (fun _ _ (ha : hasArcHK h _ _) => ⟨ha.1, ha.2.1⟩) hz0C
      -- `v ∈ U_sinks` (the SCC of `v` is a sink SCC of `H_K`)
      have hv_in : v ∈ U_sinks := by
        let Kv := (cyclicSet h.a).filter fun w => DigraphReach (hasArcHK h) v w
        have hKv : Kv ∈ sinksHK h := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_filter.mpr ⟨hvC, Relation.ReflTransGen.refl⟩⟩,
            Finset.filter_subset _ _, ?_, ?_⟩
          · intro a ha b hb; rw [Finset.mem_filter] at ha hb
            exact Relation.ReflTransGen.trans (hvsink a ha.2) hb.2
          · intro a ha b hab; rw [Finset.mem_filter] at ha ⊢
            exact ⟨hab.2.1, Relation.ReflTransGen.tail ha.2 hab⟩
        exact Finset.mem_biUnion.mpr ⟨Kv, hKv, Finset.mem_filter.mpr ⟨hvC, Relation.ReflTransGen.refl⟩⟩
      -- Extract an `H_K`-arc `u1 → y1` with `u1 ∉ U_sinks` and `y1 ∈ U_sinks`!
      have hstep : ∃ u1 y1, u1 ∉ U_sinks ∧ y1 ∈ U_sinks ∧ hasArcHK h u1 y1 := by
        clear hvC hvsink
        induction hzv with
        | refl => exact absurd hv_in hz0_not
        | @tail p q hzp hpq ih =>
          by_cases hp : p ∈ U_sinks
          · exact ih hp
          · exact ⟨p, q, hp, hv_in, hpq⟩
      obtain ⟨u1, y1, hu1_not, hy1_in, _, _, steps, x, y, t, hex, hlen, hu1_eq, hy1_eq⟩ := hstep
      rcases Finset.mem_biUnion.mp hy1_in with ⟨K0, hK0, hy1K0⟩
      -- Shift back by `pInv^[t]`!
      have hiter_pInv_sink : ∀ r {T : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) T →
          IsSinkSCC h (hasArcHK h) (T.image ((pInv h.a)^[r])) := by
        intro r; induction r with
        | zero => intro T hT; simpa using hT
        | succ r ihr =>
          intro T hT
          have h1 : T.image ((pInv h.a)^[r + 1]) = (T.image ((pInv h.a)^[r])).image (pInv h.a) := by
            rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' (pInv h.a) r x
          rw [h1]; exact sinkSCC_image_pInv h (ihr hT)
      have hiter_a_sink : ∀ r {T : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) T →
          IsSinkSCC h (hasArcHK h) (T.image (h.a^[r])) := by
        intro r; induction r with
        | zero => intro T hT; simpa using hT
        | succ r ihr =>
          intro T hT
          have h1 : T.image (h.a^[r + 1]) = (T.image (h.a^[r])).image h.a := by
            rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' h.a r x
          rw [h1]; exact sinkSCC_image_a h (ihr hT)
      let K0' := K0.image ((pInv h.a)^[t])
      have hK0'_mem : K0' ∈ sinksHK h :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiter_pInv_sink t (Finset.mem_filter.mp hK0).2⟩
      have hy_in : y ∈ K0' := Finset.mem_image.mpr ⟨y1, hy1K0, by rw [hy1_eq, pInv_iter_a_iter h.a hex.2.2.1 t]⟩
      have hu_not : ∀ K1 ∈ sinksHK h, (h.a^[stepsACount steps]) x ∉ K1 := by
        intro K1 hK1 hmem
        apply hu1_not
        refine Finset.mem_biUnion.mpr ⟨K1.image (h.a^[t]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiter_a_sink t (Finset.mem_filter.mp hK1).2⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨_, hmem, hu1_eq.symm⟩
      have hne0 : (h.a^[stepsACount steps]) x ≠ y := fun hEq => hu_not K0' hK0'_mem (hEq ▸ hy_in)
      exact ⟨steps, x, y, K0', hK0'_mem, hex, hlen, hy_in, hne0, Or.inr hu_not⟩
  obtain ⟨steps, x, y, K0, hK0, hex, hlen, hyK0, hne, hu_loc⟩ := hex_first
  -- Build `S` with one element per sink SCC, choosing `y` for `K0`!
  let pickS : Finset (Fin n) → Fin n := fun K1 =>
    if K1 = K0 then y
    else if hK1 : K1 ∈ sinksHK h then Classical.choose (Finset.mem_filter.mp hK1).2.1
    else y
  let S : Finset (Fin n) := (sinksHK h).image pickS
  have hpick_in : ∀ K1 ∈ sinksHK h, pickS K1 ∈ K1 := by
    intro K1 hK1
    simp only [pickS]
    split_ifs with hEq
    · exact hEq ▸ hyK0
    · exact Classical.choose_spec (Finset.mem_filter.mp hK1).2.1
  have hSC : S ⊆ cyclicSet h.a := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨K1, hK1, rfl⟩
    exact (Finset.mem_filter.mp hK1).2.2.1 (hpick_in K1 hK1)
  have hScard : S.card = (sinksHK h).card := by
    apply Finset.card_image_of_injOn
    intro K1 hK1 K2 hK2 hEq
    by_contra hne'
    simp only [Finset.mem_coe] at hK1 hK2
    have h1 := hpick_in K1 hK1
    have h2 := hpick_in K2 hK2
    rw [hEq] at h1
    exact Finset.disjoint_left.mp
      (sinkSCC_disjoint h (Finset.mem_filter.mp hK1).2 (Finset.mem_filter.mp hK2).2 hne') h1 h2
  have hyS : y ∈ S := Finset.mem_image.mpr ⟨K0, hK0, by simp [pickS]⟩
  have hu_notS : (h.a^[stepsACount steps]) x ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨K1, hK1, hEq⟩
    rcases hu_loc with huK0 | hu_none
    · by_cases h1 : K1 = K0
      · subst h1; simp only [pickS, ↓reduceIte] at hEq; exact hne hEq.symm
      · have hp := hpick_in K1 hK1
        rw [hEq] at hp
        exact Finset.disjoint_left.mp
          (sinkSCC_disjoint h (Finset.mem_filter.mp hK1).2 (Finset.mem_filter.mp hK0).2 h1) hp huK0
    · exact hu_none K1 hK1 (hEq ▸ hpick_in K1 hK1)
  -- First backward extension uses `t = 0` (`w0 = stepsWord h steps`, length `≤ K`)!
  let w0 := stepsWord h steps
  let R' := (cyclicSet h.a).filter fun z => w0.foldl f z ∈ S
  obtain ⟨hR'eq, hx_not⟩ := excursion_preimage h hex hSC (t := 0) hu_notS hyS
  have hR'C : R' ⊆ cyclicSet h.a := Finset.filter_subset _ _
  have hR'card : R'.card = S.card + 1 := by
    rw [show R' = (cyclicSet h.a).filter fun z => (w0 ++ List.replicate 0 h.aIdx).foldl f z ∈ S by simp [R'],
      hR'eq, Finset.card_insert_of_notMem hx_not]
    have hinj : Set.InjOn ((pInv h.a)^[stepsACount steps + 0]) S := by
      intro a ha b hb hab
      have := congrArg (h.a^[stepsACount steps + 0]) hab
      rw [a_iter_pInv_iter h.a (hSC ha), a_iter_pInv_iter h.a (hSC hb)] at this; exact this
    rw [Finset.card_image_of_injOn hinj]
  have hR'hit : ∀ K1 ∈ sinksHK h, (R' ∩ K1).Nonempty := by
    intro K1 hK1
    have hiter_a_sink : ∀ r {T : Finset (Fin n)}, IsSinkSCC h (hasArcHK h) T →
        IsSinkSCC h (hasArcHK h) (T.image (h.a^[r])) := by
      intro r; induction r with
      | zero => intro T hT; simpa using hT
      | succ r ihr =>
        intro T hT
        have h1 : T.image (h.a^[r + 1]) = (T.image (h.a^[r])).image h.a := by
          rw [Finset.image_image]; congr 1; funext x; exact Function.iterate_succ_apply' h.a r x
        rw [h1]; exact sinkSCC_image_a h (ihr hT)
    let K1' := K1.image (h.a^[stepsACount steps])
    have hK1'_mem : K1' ∈ sinksHK h :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiter_a_sink _ (Finset.mem_filter.mp hK1).2⟩
    have hp_in : pickS K1' ∈ K1' := hpick_in K1' hK1'_mem
    rcases Finset.mem_image.mp hp_in with ⟨z, hzK1, hzEq⟩
    have hzC : z ∈ cyclicSet h.a := (Finset.mem_filter.mp hK1).2.2.1 hzK1
    have hzR' : z ∈ R' := by
      rw [show R' = (cyclicSet h.a).filter fun q => (w0 ++ List.replicate 0 h.aIdx).foldl f q ∈ S by simp [R'],
        hR'eq]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨pickS K1', Finset.mem_image.mpr ⟨K1', hK1'_mem, rfl⟩, by
        rw [add_zero, ← hzEq, pInv_iter_a_iter h.a hzC]⟩
    exact ⟨z, Finset.mem_inter.mpr ⟨hzR', hzK1⟩⟩
  -- Extend from `R'` to `C` via `general_map_cyclic_image_achievable`!
  obtain ⟨u1, hu1_img, hu1_len⟩ := general_map_cyclic_image_achievable h hR'C hR'hit
  refine ⟨u1 ++ w0, ?_, ?_⟩
  · -- `imgSet f (u1 ++ w0) = R'.image (w0.foldl f) = S`
    have himg : imgSet f (u1 ++ w0) = S := by
      rw [imgSet_append, hu1_img]
      apply Finset.Subset.antisymm
      · intro q hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
        exact (Finset.mem_filter.mp hz).2
      · intro s hsS
        have hz_in : ((pInv h.a)^[stepsACount steps]) s ∈ R' := by
          rw [show R' = (cyclicSet h.a).filter fun q => (w0 ++ List.replicate 0 h.aIdx).foldl f q ∈ S by simp [R'],
            hR'eq]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hsS, by simp⟩)
        have hne_x : ((pInv h.a)^[stepsACount steps]) s ≠ x := fun hEq =>
          hx_not (Finset.mem_image.mpr ⟨s, hsS, by simpa using hEq⟩)
        have hval : w0.foldl f (((pInv h.a)^[stepsACount steps]) s) = s := by
          rw [(excursion_action h hex).2 _ (pInv_iter_mem_cyclicSet h.a (hSC hsS) _) hne_x,
            a_iter_pInv_iter h.a (hSC hsS)]
        exact Finset.mem_image.mpr ⟨_, hz_in, hval⟩
    rw [himg, hScard]
  · simp only [w0, stepsWord, List.length_append, List.length_map]
    rw [hR'card, hScard] at hu1_len
    have hsub : (cyclicSet h.a).card - (sinksHK h).card =
        ((cyclicSet h.a).card - ((sinksHK h).card + 1)) + 1 := by omega
    rw [hsub, Nat.add_sub_cancel, add_mul, one_mul]
    rw [mul_add] at hu1_len
    omega

/-- **Theorem 3(3), Černý bound for one arbitrary transformation + arbitrary simple idempotents:**
    Every synchronizing channel in this class satisfies
    `rt ≤ (m - 1)(n - 1) + m ℓ - 1_mc (m - 2) ≤ (n - 1)^2 - h(h - 1) ≤ (n - 1)^2`. -/
theorem general_map_cerny_bound (hn : 1 ≤ n)
    (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧
      let m := (cyclicSet h.a).card
      let ht := n - m
      let ell := transHeight h.a
      let mc := @ite ℕ (IsMultiCycle h) (Classical.propDecidable _) (m - 2) 0
      w.length ≤ (m - 1) * (n - 1) + m * ell - mc ∧
      (m - 1) * (n - 1) + m * ell - mc ≤ (n - 1) ^ 2 - ht * (ht - 1) ∧
      (n - 1) ^ 2 - ht * (ht - 1) ≤ (n - 1) ^ 2 := by
  classical
  -- First, `sinksHK h` has cardinality `1` (since `f` is synchronizing and `n ≥ 1`)
  obtain ⟨w0, hw0⟩ := hsync
  have hr_le1 : (sinksHK h).card ≤ 1 :=
    (general_map_rank_ge_sinks h w0).trans ((isReset_iff_card_le_one f).mp hw0)
  have hm_pos : 1 ≤ (cyclicSet h.a).card := by
    have : (h.a^[n]) ⟨0, by omega⟩ ∈ cyclicSet h.a := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    exact Finset.card_pos.mpr ⟨_, this⟩
  have hr_pos : 1 ≤ (sinksHK h).card := by
    obtain ⟨c, hcC⟩ := Finset.card_pos.mp (by omega : 0 < (cyclicSet h.a).card)
    obtain ⟨v, hvC, _, hvsink⟩ := exists_reach_sink_of_finite h (fun _ _ (ha : hasArcHK h _ _) => ⟨ha.1, ha.2.1⟩) hcC
    let Kv := (cyclicSet h.a).filter fun z => DigraphReach (hasArcHK h) v z
    have hKv : Kv ∈ sinksHK h := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_filter.mpr ⟨hvC, Relation.ReflTransGen.refl⟩⟩,
        Finset.filter_subset _ _, ?_, ?_⟩
      · intro a ha b hb; rw [Finset.mem_filter] at ha hb
        exact Relation.ReflTransGen.trans (hvsink a ha.2) hb.2
      · intro a ha b hab; rw [Finset.mem_filter] at ha ⊢
        exact ⟨hab.2.1, Relation.ReflTransGen.tail ha.2 hab⟩
    exact Finset.card_pos.mpr ⟨Kv, hKv⟩
  have hr1 : (sinksHK h).card = 1 := by omega
  set m := (cyclicSet h.a).card
  set ht := n - m
  set ell := transHeight h.a
  have hm_le_n : m ≤ n := by
    calc m ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hell_le : ell ≤ ht := transHeight_le_transient h.a
  -- Algebraic inequalities (second and third parts)
  have halg2 : (m - 1) * (n - 1) + m * ell -
      (@ite ℕ (IsMultiCycle h) (Classical.propDecidable _) (m - 2) 0) ≤
      (n - 1) ^ 2 - ht * (ht - 1) := by
    have h1 : (m - 1) * (n - 1) + m * ell ≤ (m - 1) * (n - 1) + m * ht := by
      have := Nat.mul_le_mul_left m hell_le; omega
    have h2 : (m - 1) * (n - 1) + m * ht + ht * (ht - 1) = (n - 1) ^ 2 := by
      by_cases hht0 : ht = 0
      · have hmn : m = n := by omega
        rw [hht0, hmn]; simp [sq]
      · zify [show 1 ≤ m by omega, show 1 ≤ n by omega, show 1 ≤ ht by omega,
          show m ≤ n by omega]
        have hm_eq : (m : ℤ) = (n : ℤ) - (ht : ℤ) := by omega
        rw [hm_eq]; ring
    omega
  have halg3 : (n - 1) ^ 2 - ht * (ht - 1) ≤ (n - 1) ^ 2 := Nat.sub_le _ _
  -- Case split: `m = 1` vs `m ≥ 2`
  by_cases hm1 : m = 1
  · -- `a^ℓ` resets in length `ℓ`!
    let w := List.replicate ell h.aIdx
    have hrep : ∀ r q, (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
      intro r; induction r with
      | zero => intro q; rfl
      | succ r ihr => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ihr, Function.iterate_succ_apply]
    have himg : imgSet f w = cyclicSet h.a := by
      rw [← image_a_transHeight h.a]; ext q; simp [w, imgSet, hrep, ell]
    have hres : IsResetSequence f w := (isReset_iff_card_le_one f).mpr (by rw [himg]; omega)
    refine ⟨w, hres, ?_, halg2, halg3⟩
    have hmc0 : (@ite ℕ (IsMultiCycle h) (Classical.propDecidable _) (m - 2) 0) = 0 := by
      split_ifs <;> omega
    rw [hmc0]
    simp only [w, List.length_replicate, hm1]
    omega
  · -- `m ≥ 2`: apply `general_map_min_rank_word`!
    have hm2 : 2 ≤ m := by omega
    obtain ⟨w, hw_card, hw_len⟩ := general_map_min_rank_word h (by omega)
    rw [hr1] at hw_card hw_len
    refine ⟨w, (isReset_iff_card_le_one f).mpr (le_of_eq hw_card), ?_, halg2, halg3⟩
    -- Compare `ell + (m - 1) * (ht + ell + 1) + (m - 2) * b` with `(m - 1) * (n - 1) + m * ell - mc`
    unfold horizon rotBudget at hw_len
    by_cases hmc : IsMultiCycle h
    · rw [if_pos hmc] at hw_len ⊢
      have hw_len' : w.length ≤ ell + (m - 1) * (ht + ell + 1) + (m - 2) * (m - 2) := by
        have hsub : m - 1 - 1 = m - 2 := by omega
        simpa [m, ht, ell, hsub] using hw_len
      have hle_sub : m - 2 ≤ (m - 1) * (n - 1) + m * ell := by
        have h1 : m - 1 ≤ (m - 1) * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hEq : ell + (m - 1) * (ht + ell + 1) + (m - 2) * (m - 2) =
          (m - 1) * (n - 1) + m * ell - (m - 2) := by
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ n by omega,
          show m ≤ n by omega, hle_sub]
        have hht : (ht : ℤ) = (n : ℤ) - (m : ℤ) := by omega
        rw [hht]; ring
      omega
    · rw [if_neg hmc] at hw_len ⊢
      have hw_len' : w.length ≤ ell + (m - 1) * (ht + ell + 1) + (m - 2) * (m - 1) := by
        have hsub : m - 1 - 1 = m - 2 := by omega
        simpa [m, ht, ell, hsub] using hw_len
      have hEq : ell + (m - 1) * (ht + ell + 1) + (m - 2) * (m - 1) =
          (m - 1) * (n - 1) + m * ell := by
        zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 1 ≤ n by omega, show m ≤ n by omega]
        have hht : (ht : ℤ) = (n : ℤ) - (m : ℤ) := by omega
        rw [hht]; ring
      omega

end GeneralMapTheory

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.GeneralMap
