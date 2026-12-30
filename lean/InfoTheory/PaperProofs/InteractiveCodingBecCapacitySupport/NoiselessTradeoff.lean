import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreeOffPath
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunStructure
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.Inversions
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.KappaIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem shannonEntropy_congr_fintype {α : Type*} {inst1 inst2 : Fintype α}
    (P1 : @ProbDist α inst1) (P2 : @ProbDist α inst2)
    (h : ∀ a, @ProbDist.pmf α inst1 P1 a = @ProbDist.pmf α inst2 P2 a) :
    @shannonEntropy α inst1 P1 = @shannonEntropy α inst2 P2 := by
  have heq : inst1 = inst2 := Subsingleton.elim inst1 inst2
  subst heq
  unfold shannonEntropy
  apply Finset.sum_congr rfl; intro a _; rw [h a]

private theorem intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have hfn : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := funext fun x => Finset.sum_apply x s f
      rw [← hfn]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_cons_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]

private theorem distExpect_mul_const {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ) (c : ℝ) :
    distExpect P (fun a => f a * c) = distExpect P f * c := by
  unfold distExpect; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _; ring

private theorem probDist_map_pmf_ge {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (a : α) :
    P.pmf a ≤ (P.map f).pmf (f a) := by
  simp only [ProbDist.map]
  have h := Finset.single_le_sum (s := (Finset.univ : Finset α))
    (f := fun x => if f x = f a then P.pmf x else 0)
    (fun x _ => by by_cases hx : f x = f a <;> simp [hx, ProbDist.nonneg])
    (Finset.mem_univ a)
  simpa using h

private theorem condDist_rect_map {α β γ δ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Fintype δ] [Nonempty δ]
    (g : α × β → γ) (c : γ) (A : Finset α) (B : Finset β) (hA : A.Nonempty) (hB : B.Nonempty)
    (hiff : ∀ a b, g (a, b) = c ↔ a ∈ A ∧ b ∈ B)
    (f₁ f₂ : α × β → δ) (hagree : ∀ p, g p = c → f₁ p = f₂ p) :
    condDist (((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).map fun p => (f₁ p, g p)) c =
    ((uniformOn A hA).prod (uniformOn B hB)).map f₂ := by
  have hrect := uniform_prod_cond_rectangle g c A B hiff hA hB
  have hpos : 0 < (((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).map fun p => (f₁ p, g p)).snd.pmf c := by
    rw [probDist_map_snd]; have h := hrect.1; rw [probDist_map_snd] at h; exact h
  apply probDist_eq_of_pmf'; intro d
  rw [condDist_pmf _ hpos, probDist_map_snd, ← hrect.2]
  simp only [ProbDist.map]
  have h1 : ∀ p : α × β,
      (if f₂ p = d then (condDist (((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).map fun q => (q, g q)) c).pmf p else 0) =
      (if f₂ p = d ∧ g p = c then ((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).pmf p else 0) /
      (((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).map g).pmf c := by
    intro p
    by_cases hf : f₂ p = d
    · simp only [hf, ↓reduceIte, true_and]
      have hc := condDist_pmf _ hrect.1 p
      rw [probDist_map_snd] at hc; rw [hc]
      congr 1; simp only [ProbDist.map]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).1)]
      · simp
    · simp [hf]
  trans ((∑ p : α × β,
      if f₂ p = d ∧ g p = c then ((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).pmf p else 0) /
      (((ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β))).map g).pmf c)
  · congr 1
    apply Finset.sum_congr rfl; intro p _
    by_cases hg : g p = c
    · simp [hg, hagree p hg]
    · simp [hg]
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => (h1 p).symm

private theorem treeProtocol_transcript_alice {T : ℕ} (x : TreeInput T 0) (y : TreeInput T 1)
    (k : Fin T) (hk : k.val % 2 = 0) :
    (treeProtocol T).transcript x y k = x.labels ⟨⟨k, hk⟩, (treeProtocol T).prefix x y k.val k.isLt.le⟩ := by
  have hstep := (treeProtocol T).transcript_step x y k
  have hp : (fun j : Fin k.val => (treeProtocol T).transcript x y (Fin.castLE k.isLt.le j)) =
      (treeProtocol T).prefix x y k.val k.isLt.le :=
    funext fun j => ((treeProtocol T).prefix_castLE x y k.isLt.le le_rfl j)
  rw [hp] at hstep
  simp only [treeProtocol, hk, ↓reduceIte, ↓reduceDIte] at hstep
  exact hstep

private theorem treeProtocol_transcript_bob {T : ℕ} (x : TreeInput T 0) (y : TreeInput T 1)
    (k : Fin T) (hk : k.val % 2 = 1) :
    (treeProtocol T).transcript x y k = y.labels ⟨⟨k, hk⟩, (treeProtocol T).prefix x y k.val k.isLt.le⟩ := by
  have hstep := (treeProtocol T).transcript_step x y k
  have hp : (fun j : Fin k.val => (treeProtocol T).transcript x y (Fin.castLE k.isLt.le j)) =
      (treeProtocol T).prefix x y k.val k.isLt.le :=
    funext fun j => ((treeProtocol T).prefix_castLE x y k.isLt.le le_rfl j)
  rw [hp] at hstep
  simp only [treeProtocol, hk, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte] at hstep
  exact hstep

private theorem treeLaw_prefix_rect {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : ℕ) (hm : m ≤ T) (t : ℕ)
    (v : Fin m → Bool) (π : DeliveredBefore mask t → Bool) :
    ∃ (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1)),
      ∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t (x, y)) = (v, π) ↔
        x ∈ A ∧ y ∈ B := by
  by_cases hpos : 0 < ((treeLaw T).map fun xy =>
      (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π)
  · obtain ⟨A, B, _, _, hiff, _⟩ := treeLaw_cond_prefix_prod s m hm t v π hpos
    exact ⟨A, B, hiff⟩
  · refine ⟨∅, ∅, fun x y => ⟨fun heq => ?_, fun h => by simp at h⟩⟩
    exfalso; apply hpos
    rw [probDist_map_snd]; simp only [ProbDist.map]
    have hxy : 0 < (treeLaw T).pmf (x, y) := by
      simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
    refine lt_of_lt_of_le hxy ?_
    have hle := Finset.single_le_sum
      (f := fun a : TreeInput T 0 × TreeInput T 1 =>
        if ((treeProtocol T).prefix a.1 a.2 m hm, transcriptBefore s t a) = (v, π) then
          (treeLaw T).pmf a else 0)
      (fun a _ => by by_cases h : ((treeProtocol T).prefix a.1 a.2 m hm, transcriptBefore s t a) = (v, π) <;> simp [h, ProbDist.nonneg])
      (Finset.mem_univ (x, y))
    simpa [heq] using hle

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have heq : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by funext x; simp
  rw [heq]; exact IntervalIntegrable.sum s hf

/-! ### Theorem 1 (`thm:noiseless`): Noiseless Run-Length Trade-off for `π_tree` -/

/-! #### Part 1: Run boundary invariants for `computeRuns` -/

/-- Monotonicity and slot-speaker coverage of `computeRuns`. -/
private theorem computeRuns_invariants {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) :
    let runs := computeRuns mask sched
    (∀ j : ℕ, (hj : j + 1 < runs.length) →
      (runs[j]'(by omega)).2 < (runs[j + 1]'hj).2) ∧
    (∀ j : ℕ, (hj : j < runs.length) → (runs[j]'hj).2 ≤ N) ∧
    (∀ t : Delivered mask, ∃ j : ℕ, ∃ hj : j < runs.length,
      (if j = 0 then 0 else (runs[j - 1]'(by omega)).2) ≤ t.val.val ∧
      t.val.val < (runs[j]'hj).2 ∧
      sched t = (runs[j]'hj).1) := by
  -- Prove invariant of `computeRuns.go` by induction on `k`!
  have hgo : ∀ (k : ℕ) (hk : k ≤ N) (acc : List (Bool × ℕ)),
      let rev := acc.reverse
      (∀ j : ℕ, (hj : j + 1 < rev.length) → (rev[j]'(by omega)).2 < (rev[j + 1]'hj).2) →
      (∀ j : ℕ, (hj : j < rev.length) → (rev[j]'hj).2 ≤ N - k) →
      (∀ t : Delivered mask, t.val.val < N - k →
        ∃ j : ℕ, ∃ hj : j < rev.length,
          (if j = 0 then 0 else (rev[j - 1]'(by omega)).2) ≤ t.val.val ∧
          t.val.val < (rev[j]'hj).2 ∧
          sched t = (rev[j]'hj).1) →
      let runs := computeRuns.go mask sched k hk acc
      (∀ j : ℕ, (hj : j + 1 < runs.length) → (runs[j]'(by omega)).2 < (runs[j + 1]'hj).2) ∧
      (∀ j : ℕ, (hj : j < runs.length) → (runs[j]'hj).2 ≤ N) ∧
      (∀ t : Delivered mask, ∃ j : ℕ, ∃ hj : j < runs.length,
        (if j = 0 then 0 else (runs[j - 1]'(by omega)).2) ≤ t.val.val ∧
        t.val.val < (runs[j]'hj).2 ∧
        sched t = (runs[j]'hj).1) := by
    intro k
    induction k with
    | zero =>
      intro hk acc; dsimp only; intro hmono hle hcov
      simp only [computeRuns.go.eq_1]
      exact ⟨hmono, fun j hj => by simpa [Nat.sub_zero] using hle j hj, fun t => hcov t (by omega)⟩
    | succ k ih =>
      intro hk acc; dsimp only; intro hmono hle hcov
      simp only [computeRuns.go.eq_2]
      let t0 : Fin N := ⟨N - (k + 1), by omega⟩
      have ht0_val : t0.val = N - (k + 1) := rfl
      have hsub : N - k = t0.val + 1 := by omega
      by_cases hm : mask t0 = false
      · simp only [show mask ⟨N - (k + 1), by omega⟩ = false from hm, ↓reduceDIte]
        set sp := sched ⟨t0, hm⟩
        cases acc with
        | nil =>
          apply ih (Nat.le_of_succ_le hk) [(sp, t0.val + 1)]
          · intro j hj; simp at hj
          · intro j hj; simp only [List.reverse_singleton, List.length_singleton] at hj ⊢
            have hj0 : j = 0 := by omega
            subst hj0; simp [hsub]
          · intro t ht
            have ht_eq : t.val.val = t0.val := by
              by_contra hne
              have hlt : t.val.val < N - (k + 1) := by omega
              obtain ⟨j, hj, _⟩ := hcov t hlt
              simp at hj
            have hteq : t = ⟨t0, hm⟩ := Subtype.ext (Fin.ext ht_eq)
            refine ⟨0, by simp, by simp, by simp [ht_eq], by simp [hteq, sp]⟩
        | cons hd tl =>
          rcases hd with ⟨sp0, e0⟩
          have hrev_eq : ((sp0, e0) :: tl).reverse = tl.reverse ++ [(sp0, e0)] := by simp
          dsimp only
          by_cases hsp : sp0 = sched ⟨⟨N - (k + 1), by omega⟩, hm⟩
          · simp only [if_pos hsp]
            set L := tl.reverse
            have hrev1 : ((sp0, N - (k + 1) + 1) :: tl).reverse = L ++ [(sp0, N - (k + 1) + 1)] := List.reverse_cons
            simp only [hrev_eq] at hmono hle hcov
            apply ih (Nat.le_of_succ_le hk) _
            · intro j hj
              simp only [hrev1, List.length_append, List.length_singleton] at hj ⊢
              by_cases hj2 : j + 1 < L.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hj2]
                have h := hmono j (by simp only [List.length_append, List.length_singleton]; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_left hj2] at h
                exact h
              · have hj_eq : j + 1 = L.length := by omega
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have he0 : e0 ≤ t0.val := by
                  have h := hle L.length (by simp only [List.length_append, List.length_singleton]; omega)
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h
                  exact h
                have hlt := hmono j (by simp only [List.length_append, List.length_singleton]; omega)
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hlt
                simp only [hj_eq, Nat.sub_self, List.getElem_singleton] at hlt ⊢
                omega
            · intro j hj
              simp only [hrev1, List.length_append, List.length_singleton] at hj ⊢
              by_cases hj1 : j < L.length
              · rw [List.getElem_append_left hj1]
                have h := hle j (by simp only [List.length_append, List.length_singleton]; omega)
                rw [List.getElem_append_left hj1] at h; omega
              · have hj_eq : j = L.length := by omega
                rw [List.getElem_append_right (by omega)]
                simp only [hj_eq, Nat.sub_self, List.getElem_singleton]; omega
            · intro t ht
              by_cases hlt : t.val.val < N - (k + 1)
              · obtain ⟨j, hj, hlo, hhi, hsp_t⟩ := hcov t hlt
                simp only [List.length_append, List.length_singleton] at hj
                refine ⟨j, by simp only [hrev1, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
                · by_cases hj0 : j = 0
                  · simp [hj0]
                  · simp only [hj0, ↓reduceIte, hrev1] at hlo ⊢
                    have hjm : j - 1 < L.length := by omega
                    rw [List.getElem_append_left hjm] at hlo ⊢; exact hlo
                · simp only [hrev1]
                  by_cases hjl : j < L.length
                  · rw [List.getElem_append_left hjl] at hhi ⊢; exact hhi
                  · have hj_eq : j = L.length := by omega
                    rw [List.getElem_append_right (by omega)]
                    simp only [hj_eq, Nat.sub_self, List.getElem_singleton]; omega
                · simp only [hrev1]
                  by_cases hjl : j < L.length
                  · rw [List.getElem_append_left hjl] at hsp_t ⊢; exact hsp_t
                  · have hj_eq : j = L.length := by omega
                    rw [List.getElem_append_right (by omega)] at hsp_t ⊢
                    simp only [hj_eq, Nat.sub_self, List.getElem_singleton] at hsp_t ⊢
                    exact hsp_t
              · have ht_eq : t.val.val = t0.val := by omega
                have hteq : t = ⟨t0, hm⟩ := Subtype.ext (Fin.ext ht_eq)
                refine ⟨L.length, by simp only [hrev1, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
                · by_cases hlen0 : L.length = 0
                  · simp [hlen0]
                  · simp only [hlen0, ↓reduceIte, hrev1]
                    rw [List.getElem_append_left (by omega)]
                    have h := hle (L.length - 1) (by simp only [List.length_append, List.length_singleton]; omega)
                    rw [List.getElem_append_left (by omega)] at h; omega
                · simp only [hrev1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]; omega
                · simp only [hrev1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, hteq]; exact hsp.symm
          · simp only [if_neg hsp]
            set L := ((sp0, e0) :: tl).reverse
            have hrev2 : ((sched ⟨⟨N - (k + 1), by omega⟩, hm⟩, N - (k + 1) + 1) :: (sp0, e0) :: tl).reverse =
                L ++ [(sched ⟨⟨N - (k + 1), by omega⟩, hm⟩, N - (k + 1) + 1)] := List.reverse_cons
            apply ih (Nat.le_of_succ_le hk) _
            · intro j hj
              simp only [hrev2, List.length_append, List.length_singleton] at hj ⊢
              by_cases hj2 : j + 1 < L.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hj2]
                exact hmono j hj2
              · have hj_eq : j + 1 = L.length := by omega
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have := hle j (by omega)
                simp only [hj_eq, Nat.sub_self, List.getElem_singleton]
                omega
            · intro j hj
              simp only [hrev2, List.length_append, List.length_singleton] at hj ⊢
              by_cases hj1 : j < L.length
              · rw [List.getElem_append_left hj1]
                have := hle j hj1; omega
              · have hj_eq : j = L.length := by omega
                rw [List.getElem_append_right (by omega)]
                simp only [hj_eq, Nat.sub_self, List.getElem_singleton]; omega
            · intro t ht
              by_cases hlt : t.val.val < N - (k + 1)
              · obtain ⟨j, hj, hlo, hhi, hsp_t⟩ := hcov t hlt
                refine ⟨j, by simp only [hrev2, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hj, ?_, ?_, ?_⟩
                · by_cases hj0 : j = 0
                  · simp [hj0]
                  · simp only [hj0, ↓reduceIte, hrev2] at hlo ⊢
                    rw [List.getElem_append_left (Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos) hj)]
                    exact hlo
                · simp only [hrev2]; rw [List.getElem_append_left hj]; exact hhi
                · simp only [hrev2]; rw [List.getElem_append_left hj]; exact hsp_t
              · have ht_eq : t.val.val = t0.val := by omega
                have hteq : t = ⟨t0, hm⟩ := Subtype.ext (Fin.ext ht_eq)
                refine ⟨L.length, by simp only [hrev2, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
                · have hpos : L.length ≠ 0 := by simp [L]
                  simp only [hpos, ↓reduceIte, hrev2]
                  rw [List.getElem_append_left (by omega)]
                  have := hle (L.length - 1) (by omega)
                  omega
                · simp only [hrev2, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]; omega
                · simp only [hrev2, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton, hteq]; rfl
      · simp only [show ¬ mask ⟨N - (k + 1), by omega⟩ = false from hm, ↓reduceDIte]
        apply ih (Nat.le_of_succ_le hk) acc hmono
        · intro j hj; have := hle j hj; omega
        · intro t ht
          have hne : t.val.val ≠ t0.val := by
            intro heq
            have : t.val = t0 := Fin.ext heq
            exact hm (this ▸ t.2)
          exact hcov t (by omega)
  exact hgo N le_rfl [] (fun j hj => by simp at hj) (fun j hj => by simp at hj)
    (fun t ht => by omega)

theorem runEnd_zero {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) :
    runEnd mask sched 0 = 0 := by simp [runEnd]

theorem runEnd_le_N {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) (j : ℕ) :
    runEnd mask sched j ≤ N := by
  unfold runEnd
  split_ifs with hj
  · exact Nat.zero_le _
  · cases h : (computeRuns mask sched)[j - 1]? with
    | none => exact le_rfl
    | some p =>
      have hlt : j - 1 < (computeRuns mask sched).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at h; cases h
      have hp : (computeRuns mask sched)[j - 1]'hlt = p := by
        rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
      rw [← hp]
      exact (computeRuns_invariants mask sched).2.1 (j - 1) hlt

theorem runEnd_mono {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    runEnd mask sched j₁ ≤ runEnd mask sched j₂ := by
  have hstep : ∀ j : ℕ, runEnd mask sched j ≤ runEnd mask sched (j + 1) := by
    intro j
    unfold runEnd
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      by_cases hlt : j < (computeRuns mask sched).length
      · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt]
        have := (computeRuns_invariants mask sched).1 (j - 1) (by omega)
        have hjm : j - 1 + 1 = j := by omega
        simpa [hjm] using this.le
      · have hge : (computeRuns mask sched).length ≤ j := Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge]
        cases h2 : (computeRuns mask sched)[j - 1]? with
        | none => simp
        | some p =>
          have hlt1 : j - 1 < (computeRuns mask sched).length := by
            by_contra hge1; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge1)] at h2; cases h2
          have hp : (computeRuns mask sched)[j - 1]'hlt1 = p := by
            rw [List.getElem?_eq_getElem hlt1] at h2; exact Option.some.inj h2
          simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, ← hp]
          exact (computeRuns_invariants mask sched).2.1 (j - 1) hlt1
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

/-- Every delivered slot `t` in `[runEnd j, runEnd (j + 1))` has speaker `runSpeaker j`. -/
theorem runSpeaker_of_mem_run {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool)
    {j : ℕ} (hj : j < (computeRuns mask sched).length)
    (t : Delivered mask)
    (hlo : runEnd mask sched j ≤ t.val.val)
    (hhi : t.val.val < runEnd mask sched (j + 1)) :
    sched t = runSpeaker mask sched j := by
  obtain ⟨hmono, _, hcov⟩ := computeRuns_invariants mask sched
  obtain ⟨j', hj', hlo', hhi', hsp'⟩ := hcov t
  have hEq : j' = j := by
    by_contra hne
    have hre_j : runEnd mask sched j = if j = 0 then 0 else ((computeRuns mask sched)[j - 1]'(by omega)).2 := by
      unfold runEnd; split_ifs with h0; rfl; rw [List.getElem?_eq_getElem (by omega)]
    have hre_j1 : runEnd mask sched (j + 1) = ((computeRuns mask sched)[j]'hj).2 := by
      unfold runEnd; simp [List.getElem?_eq_getElem hj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((computeRuns mask sched)[j']'hj').2 ≤ ((computeRuns mask sched)[j - 1]'(by omega)).2 := by
        have hstep : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < (computeRuns mask sched).length) →
            ((computeRuns mask sched)[a]'(lt_of_le_of_lt hab hb)).2 ≤ ((computeRuns mask sched)[b]'hb).2 := by
          intro a b hab hb
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact (ih (by omega)).trans (hmono _ hb).le
        exact hstep j' (j - 1) (by omega) (by omega)
      have hj0 : j ≠ 0 := by omega
      rw [hre_j, if_neg hj0] at hlo
      omega
    · have hj'0 : j' ≠ 0 := by omega
      rw [if_neg hj'0] at hlo'
      have hle : ((computeRuns mask sched)[j]'hj).2 ≤ ((computeRuns mask sched)[j' - 1]'(by omega)).2 := by
        have hstep : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < (computeRuns mask sched).length) →
            ((computeRuns mask sched)[a]'(lt_of_le_of_lt hab hb)).2 ≤ ((computeRuns mask sched)[b]'hb).2 := by
          intro a b hab hb
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact (ih (by omega)).trans (hmono _ hb).le
        exact hstep j (j' - 1) (by omega) (by omega)
      rw [hre_j1] at hhi
      omega
  subst hEq
  unfold runSpeaker
  rw [List.getElem?_eq_getElem hj]
  exact hsp'

/-- No delivered slot lies at or after `runEnd R` where `R = (computeRuns mask sched).length`. -/
theorem delivered_lt_runEnd_last {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool)
    (t : Delivered mask) :
    t.val.val < runEnd mask sched (computeRuns mask sched).length := by
  obtain ⟨hmono, _, hcov⟩ := computeRuns_invariants mask sched
  obtain ⟨j, hj, _, hhi, _⟩ := hcov t
  have hR_pos : (computeRuns mask sched).length ≠ 0 := by omega
  have hre : runEnd mask sched (computeRuns mask sched).length =
      ((computeRuns mask sched)[(computeRuns mask sched).length - 1]'(by omega)).2 := by
    unfold runEnd; rw [if_neg hR_pos, List.getElem?_eq_getElem (by omega)]
  rw [hre]
  have hstep : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < (computeRuns mask sched).length) →
      ((computeRuns mask sched)[a]'(lt_of_le_of_lt hab hb)).2 ≤ ((computeRuns mask sched)[b]'hb).2 := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact (ih (by omega)).trans (hmono _ hb).le
  exact lt_of_lt_of_le hhi (hstep j ((computeRuns mask sched).length - 1) (by omega) (by omega))

/-! #### Part 2: `bitCondEntropy` and `bitCondProb` properties along runs -/

/-- At `t = 0`, `transcriptBefore s 0` is trivial, so `P_k` given `V_{k-1}` is `Bernoulli(1/2)`. -/
theorem bitCondProb_zero {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (xy : TreeInput T 0 × TreeInput T 1) :
    bitCondProb s k 0 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s 0 xy) = 1 / 2 := by
  unfold bitCondProb
  set v := (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le
  set π0 := transcriptBefore s 0 xy
  obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s k.val k.isLt.le 0 v π0
  have hA : A.Nonempty := ⟨xy.1, ((hrect xy.1 xy.2).mp rfl).1⟩
  have hB : B.Nonempty := ⟨xy.2, ((hrect xy.1 xy.2).mp rfl).2⟩
  -- At `t = 0`, `transcriptBefore s 0` is constant (`DeliveredBefore mask 0` is empty!),
  -- so `x ∈ A` depends ONLY on `x.labels` at nodes of depth `< k`, and `y ∈ B` similarly!
  have htr0 : ∀ xy' : TreeInput T 0 × TreeInput T 1, transcriptBefore s 0 xy' = π0 := by
    intro xy'; funext ⟨t, ht⟩; omega
  by_cases hpar : k.val % 2 = 0
  · -- Alice owns bit `k`: flipping `x.labels ⟨⟨k, hpar⟩, v⟩` preserves `x ∈ A`!
    let u0 : TreeNode T 0 := ⟨⟨k, hpar⟩, v⟩
    let flipX : TreeInput T 0 → TreeInput T 0 := fun x =>
      (treeLabelsEquiv T 0).symm (Function.update x.labels u0 (!(x.labels u0)))
    have hflip_inv : Function.Involutive flipX := by
      intro x; apply (treeLabelsEquiv T 0).injective
      have hlab : (flipX x).labels = Function.update x.labels u0 (!(x.labels u0)) := by
        change (treeLabelsEquiv T 0) (flipX x) = _
        exact (treeLabelsEquiv T 0).apply_symm_apply _
      dsimp only [flipX]; rw [Equiv.apply_symm_apply, hlab]
      funext u; by_cases hu : u = u0
      · subst hu; simp [Function.update]; rfl
      · simp [Function.update, hu]; rfl
    have hflip_mem : ∀ x, x ∈ A → flipX x ∈ A := by
      intro x hx
      have hxy := (hrect x xy.2).mpr ⟨hx, ((hrect xy.1 xy.2).mp rfl).2⟩
      have hpref_eq : (treeProtocol T).prefix (flipX x) xy.2 k.val k.isLt.le = v := by
        have hpref_x : (treeProtocol T).prefix x xy.2 k.val k.isLt.le = v := congrArg Prod.fst hxy
        rw [← hpref_x]
        -- Induction on `m ≤ k.val`: prefix of length `m` only queries depths `< m ≤ k.val`!
        have hgen : ∀ (m : ℕ) (hm : m ≤ k.val),
            (treeProtocol T).prefix (flipX x) xy.2 m (hm.trans k.isLt.le) =
            (treeProtocol T).prefix x xy.2 m (hm.trans k.isLt.le) := by
          intro m; induction m with
          | zero => intro _; funext j; exact Fin.elim0 j
          | succ m ihm =>
            intro hm
            have hprev := ihm (Nat.le_of_succ_le hm)
            funext j
            by_cases hlt : j.val < m
            · have h1 := (treeProtocol T).prefix_castLE (flipX x) xy.2 (Nat.le_succ m) (hm.trans k.isLt.le) ⟨j.val, hlt⟩
              have h2 := (treeProtocol T).prefix_castLE x xy.2 (Nat.le_succ m) (hm.trans k.isLt.le) ⟨j.val, hlt⟩
              have hj : (⟨j.val, hlt⟩ : Fin m).castLE (Nat.le_succ m) = j := Fin.ext rfl
              rw [hj] at h1 h2
              rw [h1, h2, hprev]
            · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              rw [hj]
              have hmT : m < T := by omega
              simp only [AlternatingProtocol.prefix, Fin.lastCases_last]
              rw [hprev]
              by_cases hmev : m % 2 = 0
              · simp only [treeProtocol, hmev, ↓reduceIte, ↓reduceDIte]
                have hne : (⟨⟨⟨m, hmT⟩, hmev⟩, (treeProtocol T).prefix x xy.2 m (Nat.le_of_succ_le hm |>.trans k.isLt.le)⟩ : TreeNode T 0) ≠ u0 := by
                  intro heq
                  have := congrArg (fun u : TreeNode T 0 => u.1.1.val) heq
                  dsimp [u0] at this; omega
                have hfl : (flipX x).labels = Function.update x.labels u0 (!(x.labels u0)) := by
                  change (treeLabelsEquiv T 0) (flipX x) = _
                  exact (treeLabelsEquiv T 0).apply_symm_apply _
                exact (congrFun hfl _).trans (Function.update_of_ne hne _ _)
              · simp [treeProtocol, hmev]
        exact hgen k.val le_rfl
      exact ((hrect (flipX x) xy.2).mp (Prod.ext hpref_eq (htr0 _))).1
    -- Express `bitCondProb` via `condDist_treeLaw_fst`!
    have hbit_eq : ∀ xy' : TreeInput T 0 × TreeInput T 1,
        ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy') = (v, π0) →
        (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.1.labels u0 := by
      intro xy' hEq
      have hp : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := (Prod.mk.inj hEq).1
      rw [treeProtocol_transcript_alice xy'.1 xy'.2 k hpar, hp]
    have hcd_eq : condDist ((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 k,
         ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))) (v, π0) =
        (uniformOn A hA).map (fun x => x.labels u0) := by
      rw [← condDist_treeLaw_fst s k.val k.isLt.le 0 v π0 A B hA hB hrect (fun x => x.labels u0)]
      have hpos : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))).snd.pmf (v, π0) := by
        rw [probDist_map_snd]
        have h := (uniform_prod_cond_rectangle
          (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))
          (v, π0) A B hrect hA hB).1
        rw [probDist_map_snd] at h; exact h
      have hpos2 : 0 < ((treeLaw T).map fun xy' =>
          (xy'.1.labels u0,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))).snd.pmf (v, π0) := by
        rw [probDist_map_snd]; rw [probDist_map_snd] at hpos; exact hpos
      apply probDist_eq_of_pmf'; intro b
      rw [condDist_pmf _ hpos, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
      congr 1
      simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro xy' _
      by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy') = (v, π0)
      · simp [hEq, hbit_eq xy' hEq]
      · simp [hEq]
    rw [hcd_eq]
    -- `flipX` is a bijection on `A` swapping `{x ∈ A | x.labels u0 = true}` and `{x ∈ A | x.labels u0 = false}`!
    have hcard_eq : (A.filter fun x => x.labels u0 = true).card = (A.filter fun x => x.labels u0 = false).card := by
      apply Finset.card_bij (fun x _ => flipX x)
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hflip_mem x hx.1, ?_⟩
        change (treeLabelsEquiv T 0 (flipX x)) u0 = false
        rw [Equiv.apply_symm_apply]; simp [hx.2]
      · intro x₁ _ x₂ _ heq; exact hflip_inv.injective heq
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨flipX x, Finset.mem_filter.mpr ⟨hflip_mem x hx.1, ?_⟩, hflip_inv x⟩
        change (treeLabelsEquiv T 0 (flipX x)) u0 = true
        rw [Equiv.apply_symm_apply]; simp [hx.2]
    have hsum_card : (A.filter fun x => x.labels u0 = true).card + (A.filter fun x => x.labels u0 = false).card = A.card := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun x : TreeInput T 0 => x.labels u0 = true)
      have hconv : A.filter (fun x : TreeInput T 0 => ¬ x.labels u0 = true) = A.filter (fun x => x.labels u0 = false) := by
        ext x; cases x.labels u0 <;> simp
      rw [hconv] at h; exact h
    simp only [ProbDist.map, uniformOn]
    have hsum : ∑ x : TreeInput T 0, (if x.labels u0 = true then (if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) else 0) =
        ((A.filter fun x => x.labels u0 = true).card : ℝ) / (A.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hflt : (Finset.univ.filter fun x : TreeInput T 0 => x.labels u0 = true) =
          (Finset.univ.filter fun x : TreeInput T 0 => x.labels u0 = true) := rfl
      calc ∑ x ∈ Finset.univ.filter (fun x : TreeInput T 0 => x.labels u0 = true),
              (if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0)
          = ∑ x ∈ (Finset.univ.filter (fun x : TreeInput T 0 => x.labels u0 = true)).filter (· ∈ A),
              ((1 : ℝ) / (A.card : ℝ)) := by rw [← Finset.sum_filter]
        _ = ((A.filter fun x => x.labels u0 = true).card : ℝ) / (A.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hf : (Finset.univ.filter (fun x : TreeInput T 0 => x.labels u0 = true)).filter (· ∈ A) =
                A.filter (fun x => x.labels u0 = true) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
            rw [hf]
    trans ((A.filter fun x => x.labels u0 = true).card : ℝ) / (A.card : ℝ)
    · convert hsum
    have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    have hhalf : (2 : ℝ) * ((A.filter fun x => x.labels u0 = true).card : ℝ) = (A.card : ℝ) := by
      have : 2 * (A.filter fun x => x.labels u0 = true).card = A.card := by omega
      exact_mod_cast this
    field_simp [hApos]; linarith
  · -- Bob owns bit `k`: symmetric via `flipY`!
    have hpar1 : k.val % 2 = 1 := by omega
    let u0 : TreeNode T 1 := ⟨⟨k, hpar1⟩, v⟩
    let flipY : TreeInput T 1 → TreeInput T 1 := fun y =>
      (treeLabelsEquiv T 1).symm (Function.update y.labels u0 (!(y.labels u0)))
    have hflip_inv : Function.Involutive flipY := by
      intro y; apply (treeLabelsEquiv T 1).injective
      have hlab : (flipY y).labels = Function.update y.labels u0 (!(y.labels u0)) := by
        change (treeLabelsEquiv T 1) (flipY y) = _
        exact (treeLabelsEquiv T 1).apply_symm_apply _
      dsimp only [flipY]; rw [Equiv.apply_symm_apply, hlab]
      funext u; by_cases hu : u = u0
      · subst hu; simp [Function.update]; rfl
      · simp [Function.update, hu]; rfl
    have hflip_mem : ∀ y, y ∈ B → flipY y ∈ B := by
      intro y hy
      have hxy := (hrect xy.1 y).mpr ⟨((hrect xy.1 xy.2).mp rfl).1, hy⟩
      have hpref_eq : (treeProtocol T).prefix xy.1 (flipY y) k.val k.isLt.le = v := by
        have hpref_y : (treeProtocol T).prefix xy.1 y k.val k.isLt.le = v := congrArg Prod.fst hxy
        rw [← hpref_y]
        have hgen : ∀ (m : ℕ) (hm : m ≤ k.val),
            (treeProtocol T).prefix xy.1 (flipY y) m (hm.trans k.isLt.le) =
            (treeProtocol T).prefix xy.1 y m (hm.trans k.isLt.le) := by
          intro m; induction m with
          | zero => intro _; funext j; exact Fin.elim0 j
          | succ m ihm =>
            intro hm
            have hprev := ihm (Nat.le_of_succ_le hm)
            funext j
            by_cases hlt : j.val < m
            · have h1 := (treeProtocol T).prefix_castLE xy.1 (flipY y) (Nat.le_succ m) (hm.trans k.isLt.le) ⟨j.val, hlt⟩
              have h2 := (treeProtocol T).prefix_castLE xy.1 y (Nat.le_succ m) (hm.trans k.isLt.le) ⟨j.val, hlt⟩
              have hj : (⟨j.val, hlt⟩ : Fin m).castLE (Nat.le_succ m) = j := Fin.ext rfl
              rw [hj] at h1 h2
              rw [h1, h2, hprev]
            · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              rw [hj]
              have hmT : m < T := by omega
              simp only [AlternatingProtocol.prefix, Fin.lastCases_last]
              rw [hprev]
              by_cases hmev : m % 2 = 0
              · simp [treeProtocol, hmev]
              · have hm1 : m % 2 = 1 := by omega
                simp only [treeProtocol, hm1, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]
                have hne : (⟨⟨⟨m, hmT⟩, hm1⟩, (treeProtocol T).prefix xy.1 y m (Nat.le_of_succ_le hm |>.trans k.isLt.le)⟩ : TreeNode T 1) ≠ u0 := by
                  intro heq
                  have := congrArg (fun u : TreeNode T 1 => u.1.1.val) heq
                  dsimp [u0] at this; omega
                have hfl : (flipY y).labels = Function.update y.labels u0 (!(y.labels u0)) := by
                  change (treeLabelsEquiv T 1) (flipY y) = _
                  exact (treeLabelsEquiv T 1).apply_symm_apply _
                exact (congrFun hfl _).trans (Function.update_of_ne hne _ _)
        exact hgen k.val le_rfl
      exact ((hrect xy.1 (flipY y)).mp (Prod.ext hpref_eq (htr0 _))).2
    have hbit_eq : ∀ xy' : TreeInput T 0 × TreeInput T 1,
        ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy') = (v, π0) →
        (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels u0 := by
      intro xy' hEq
      have hp : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := (Prod.mk.inj hEq).1
      rw [treeProtocol_transcript_bob xy'.1 xy'.2 k hpar1, hp]
    have hcd_eq : condDist ((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 k,
         ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))) (v, π0) =
        (uniformOn B hB).map (fun y => y.labels u0) := by
      rw [← condDist_treeLaw_snd s k.val k.isLt.le 0 v π0 A B hA hB hrect (fun y => y.labels u0)]
      have hpos : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))).snd.pmf (v, π0) := by
        rw [probDist_map_snd]
        have h := (uniform_prod_cond_rectangle
          (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))
          (v, π0) A B hrect hA hB).1
        rw [probDist_map_snd] at h; exact h
      have hpos2 : 0 < ((treeLaw T).map fun xy' =>
          (xy'.2.labels u0,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy'))).snd.pmf (v, π0) := by
        rw [probDist_map_snd]; rw [probDist_map_snd] at hpos; exact hpos
      apply probDist_eq_of_pmf'; intro b
      rw [condDist_pmf _ hpos, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
      congr 1
      simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro xy' _
      by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s 0 xy') = (v, π0)
      · simp [hEq, hbit_eq xy' hEq]
      · simp [hEq]
    rw [hcd_eq]
    have hcard_eq : (B.filter fun y => y.labels u0 = true).card = (B.filter fun y => y.labels u0 = false).card := by
      apply Finset.card_bij (fun y _ => flipY y)
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨hflip_mem y hy.1, ?_⟩
        change (treeLabelsEquiv T 1 (flipY y)) u0 = false
        rw [Equiv.apply_symm_apply]; simp [hy.2]
      · intro y₁ _ y₂ _ heq; exact hflip_inv.injective heq
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨flipY y, Finset.mem_filter.mpr ⟨hflip_mem y hy.1, ?_⟩, hflip_inv y⟩
        change (treeLabelsEquiv T 1 (flipY y)) u0 = true
        rw [Equiv.apply_symm_apply]; simp [hy.2]
    have hsum_card : (B.filter fun y => y.labels u0 = true).card + (B.filter fun y => y.labels u0 = false).card = B.card := by
      have h := Finset.card_filter_add_card_filter_not (s := B) (fun y : TreeInput T 1 => y.labels u0 = true)
      have hconv : B.filter (fun y : TreeInput T 1 => ¬ y.labels u0 = true) = B.filter (fun y => y.labels u0 = false) := by
        ext y; cases y.labels u0 <;> simp
      rw [hconv] at h; exact h
    simp only [ProbDist.map, uniformOn]
    have hsum : ∑ y : TreeInput T 1, (if y.labels u0 = true then (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) =
        ((B.filter fun y => y.labels u0 = true).card : ℝ) / (B.card : ℝ) := by
      rw [← Finset.sum_filter]
      calc ∑ y ∈ Finset.univ.filter (fun y : TreeInput T 1 => y.labels u0 = true),
              (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0)
          = ∑ y ∈ (Finset.univ.filter (fun y : TreeInput T 1 => y.labels u0 = true)).filter (· ∈ B),
              ((1 : ℝ) / (B.card : ℝ)) := by rw [← Finset.sum_filter]
        _ = ((B.filter fun y => y.labels u0 = true).card : ℝ) / (B.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hf : (Finset.univ.filter (fun y : TreeInput T 1 => y.labels u0 = true)).filter (· ∈ B) =
                B.filter (fun y => y.labels u0 = true) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
            rw [hf]
    trans ((B.filter fun y => y.labels u0 = true).card : ℝ) / (B.card : ℝ)
    · convert hsum
    have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    have hhalf : (2 : ℝ) * ((B.filter fun y => y.labels u0 = true).card : ℝ) = (B.card : ℝ) := by
      have : 2 * (B.filter fun y => y.labels u0 = true).card = B.card := by omega
      exact_mod_cast this
    field_simp [hBpos]; linarith

theorem bitCondEntropy_zero {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (xy : TreeInput T 0 × TreeInput T 1) :
    bitCondEntropy s k 0 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s 0 xy) = 1 := by
  rw [bitCondEntropy_eq_binaryEntropy, bitCondProb_zero]
  exact binaryEntropy_half

/-- On a segment `[t1, t2)` where ONLY Bob speaks (`∀ t ∈ [t1, t2), s.schedule t = true`),
the Alice-factor `A` of the rectangle `{V_{m-1} = v, Π_{<t} = π}` does not change! -/
theorem rect_fst_invariant_bob_segment {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {m : ℕ} (hm : m ≤ T) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (hbob : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = true)
    (xy : TreeInput T 0 × TreeInput T 1) :
    let v := (treeProtocol T).prefix xy.1 xy.2 m hm
    let π1 := transcriptBefore s t1 xy
    let π2 := transcriptBefore s t2 xy
    ∀ (A1 : Finset (TreeInput T 0)) (B1 : Finset (TreeInput T 1))
      (A2 : Finset (TreeInput T 0)) (B2 : Finset (TreeInput T 1)),
      (∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t1 (x, y)) = (v, π1) ↔ x ∈ A1 ∧ y ∈ B1) →
      (∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t2 (x, y)) = (v, π2) ↔ x ∈ A2 ∧ y ∈ B2) →
      A2 = A1 := by
  intro v π1 π2 A1 B1 A2 B2 h1 h2
  have hxy2 : xy.1 ∈ A2 ∧ xy.2 ∈ B2 := (h2 xy.1 xy.2).mp rfl
  have hxy1 : xy.1 ∈ A1 ∧ xy.2 ∈ B1 := (h1 xy.1 xy.2).mp rfl
  ext x
  constructor
  · intro hx2
    have hEq2 := (h2 x xy.2).mpr ⟨hx2, hxy2.2⟩
    have hp : (treeProtocol T).prefix x xy.2 m hm = v := congrArg Prod.fst hEq2
    have ht1 : transcriptBefore s t1 (x, xy.2) = π1 := by
      funext ⟨t, ht⟩
      have h2t := congrFun (congrArg Prod.snd hEq2) ⟨t, lt_of_lt_of_le ht hle⟩
      exact h2t
    exact ((h1 x xy.2).mp (Prod.ext hp ht1)).1
  · intro hx1
    have hEq1 := (h1 x xy.2).mpr ⟨hx1, hxy1.2⟩
    have hp : (treeProtocol T).prefix x xy.2 m hm = v := congrArg Prod.fst hEq1
    have ht1 : transcriptBefore s t1 (x, xy.2) = π1 := congrArg Prod.snd hEq1
    -- Show `transcriptBefore s t2 (x, xy.2) = π2` by strong induction on slot `t < t2`!
    have ht2 : transcriptBefore s t2 (x, xy.2) = π2 := by
      have hslot : ∀ (k : ℕ) (hk : k < t2) (t : Delivered mask), t.val.val = k →
          s.transcript x xy.2 t = s.transcript xy.1 xy.2 t := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk t htk
          by_cases hlt1 : k < t1
          · have := congrFun ht1 ⟨t, by omega⟩
            exact this
          · have hsp : s.schedule t = true := hbob t (by omega) (by omega)
            rw [NoiselessStrategy.transcript, NoiselessStrategy.transcript]
            simp only [hsp, ↓reduceIte]
            congr 1; funext ⟨t', ht'⟩
            exact ih t'.val.val (by omega) (by omega) t' rfl
      funext ⟨t, ht⟩
      exact hslot t.val.val ht t rfl
    exact ((h2 x xy.2).mp (Prod.ext hp ht2)).1

/-- Symmetric version: on a segment `[t1, t2)` where ONLY Alice speaks, the Bob-factor `B` is invariant. -/
theorem rect_snd_invariant_alice_segment {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {m : ℕ} (hm : m ≤ T) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (halice : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = false)
    (xy : TreeInput T 0 × TreeInput T 1) :
    let v := (treeProtocol T).prefix xy.1 xy.2 m hm
    let π1 := transcriptBefore s t1 xy
    let π2 := transcriptBefore s t2 xy
    ∀ (A1 : Finset (TreeInput T 0)) (B1 : Finset (TreeInput T 1))
      (A2 : Finset (TreeInput T 0)) (B2 : Finset (TreeInput T 1)),
      (∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t1 (x, y)) = (v, π1) ↔ x ∈ A1 ∧ y ∈ B1) →
      (∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t2 (x, y)) = (v, π2) ↔ x ∈ A2 ∧ y ∈ B2) →
      B2 = B1 := by
  intro v π1 π2 A1 B1 A2 B2 h1 h2
  have hxy2 : xy.1 ∈ A2 ∧ xy.2 ∈ B2 := (h2 xy.1 xy.2).mp rfl
  have hxy1 : xy.1 ∈ A1 ∧ xy.2 ∈ B1 := (h1 xy.1 xy.2).mp rfl
  ext y
  constructor
  · intro hy2
    have hEq2 := (h2 xy.1 y).mpr ⟨hxy2.1, hy2⟩
    have hp : (treeProtocol T).prefix xy.1 y m hm = v := congrArg Prod.fst hEq2
    have ht1 : transcriptBefore s t1 (xy.1, y) = π1 := by
      funext ⟨t, ht⟩
      exact congrFun (congrArg Prod.snd hEq2) ⟨t, lt_of_lt_of_le ht hle⟩
    exact ((h1 xy.1 y).mp (Prod.ext hp ht1)).2
  · intro hy1
    have hEq1 := (h1 xy.1 y).mpr ⟨hxy1.1, hy1⟩
    have hp : (treeProtocol T).prefix xy.1 y m hm = v := congrArg Prod.fst hEq1
    have ht1 : transcriptBefore s t1 (xy.1, y) = π1 := congrArg Prod.snd hEq1
    have ht2 : transcriptBefore s t2 (xy.1, y) = π2 := by
      have hslot : ∀ (k : ℕ) (hk : k < t2) (t : Delivered mask), t.val.val = k →
          s.transcript xy.1 y t = s.transcript xy.1 xy.2 t := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk t htk
          by_cases hlt1 : k < t1
          · exact congrFun ht1 ⟨t, by omega⟩
          · have hsp : s.schedule t = false := halice t (by omega) (by omega)
            rw [NoiselessStrategy.transcript, NoiselessStrategy.transcript]
            simp only [hsp, Bool.false_eq_true, ↓reduceIte]
            congr 1; funext ⟨t', ht'⟩
            exact ih t'.val.val (by omega) (by omega) t' rfl
      funext ⟨t, ht⟩
      exact hslot t.val.val ht t rfl
    exact ((h2 xy.1 y).mp (Prod.ext hp ht2)).2

/-- On a Bob-only segment `[t1, t2)`, Alice's `subtreeDeficitX` and Alice-owned `bitCondEntropy` are invariant! -/
theorem subtreeDeficitX_invariant_bob_segment {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (hbob : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = true)
    (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitX s m b t2 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t2 xy) =
    subtreeDeficitX s m b t1 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t1 xy) := by
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  obtain ⟨A1, B1, h1⟩ := treeLaw_prefix_rect s m.val m.isLt.le t1 v (transcriptBefore s t1 xy)
  obtain ⟨A2, B2, h2⟩ := treeLaw_prefix_rect s m.val m.isLt.le t2 v (transcriptBefore s t2 xy)
  have hA1 : A1.Nonempty := ⟨xy.1, ((h1 xy.1 xy.2).mp rfl).1⟩
  have hB1 : B1.Nonempty := ⟨xy.2, ((h1 xy.1 xy.2).mp rfl).2⟩
  have hA2 : A2.Nonempty := ⟨xy.1, ((h2 xy.1 xy.2).mp rfl).1⟩
  have hB2 : B2.Nonempty := ⟨xy.2, ((h2 xy.1 xy.2).mp rfl).2⟩
  have hAeq : A2 = A1 := rect_fst_invariant_bob_segment s m.isLt.le hle hbob xy A1 B1 A2 B2 h1 h2
  unfold subtreeDeficitX; dsimp only
  have hc1 := condDist_treeLaw_fst s m.val m.isLt.le t1 v _ A1 B1 hA1 hB1 h1 (fun x (u : childSubtreeNodes T 0 m v b) => x.labels u.1)
  have hc2 := condDist_treeLaw_fst s m.val m.isLt.le t2 v _ A2 B2 hA2 hB2 h2 (fun x (u : childSubtreeNodes T 0 m v b) => x.labels u.1)
  rw [hc2, hc1]; subst hAeq; rfl

theorem subtreeDeficitY_invariant_alice_segment {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (halice : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = false)
    (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitY s m b t2 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t2 xy) =
    subtreeDeficitY s m b t1 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t1 xy) := by
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  obtain ⟨A1, B1, h1⟩ := treeLaw_prefix_rect s m.val m.isLt.le t1 v (transcriptBefore s t1 xy)
  obtain ⟨A2, B2, h2⟩ := treeLaw_prefix_rect s m.val m.isLt.le t2 v (transcriptBefore s t2 xy)
  have hA1 : A1.Nonempty := ⟨xy.1, ((h1 xy.1 xy.2).mp rfl).1⟩
  have hB1 : B1.Nonempty := ⟨xy.2, ((h1 xy.1 xy.2).mp rfl).2⟩
  have hA2 : A2.Nonempty := ⟨xy.1, ((h2 xy.1 xy.2).mp rfl).1⟩
  have hB2 : B2.Nonempty := ⟨xy.2, ((h2 xy.1 xy.2).mp rfl).2⟩
  have hBeq : B2 = B1 := rect_snd_invariant_alice_segment s m.isLt.le hle halice xy A1 B1 A2 B2 h1 h2
  unfold subtreeDeficitY; dsimp only
  have hc1 := condDist_treeLaw_snd s m.val m.isLt.le t1 v _ A1 B1 hA1 hB1 h1 (fun y (u : childSubtreeNodes T 1 m v b) => y.labels u.1)
  have hc2 := condDist_treeLaw_snd s m.val m.isLt.le t2 v _ A2 B2 hA2 hB2 h2 (fun y (u : childSubtreeNodes T 1 m v b) => y.labels u.1)
  rw [hc2, hc1]; subst hBeq; rfl

theorem bitCondEntropy_invariant_opposite_segment {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (hopp : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 →
      s.schedule t = !(decide (k.val % 2 = 1)))
    (xy : TreeInput T 0 × TreeInput T 1) :
    bitCondEntropy s k t2 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t2 xy) =
    bitCondEntropy s k t1 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t1 xy) := by
  set v := (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le
  obtain ⟨A1, B1, h1⟩ := treeLaw_prefix_rect s k.val k.isLt.le t1 v (transcriptBefore s t1 xy)
  obtain ⟨A2, B2, h2⟩ := treeLaw_prefix_rect s k.val k.isLt.le t2 v (transcriptBefore s t2 xy)
  have hA1 : A1.Nonempty := ⟨xy.1, ((h1 xy.1 xy.2).mp rfl).1⟩
  have hB1 : B1.Nonempty := ⟨xy.2, ((h1 xy.1 xy.2).mp rfl).2⟩
  have hA2 : A2.Nonempty := ⟨xy.1, ((h2 xy.1 xy.2).mp rfl).1⟩
  have hB2 : B2.Nonempty := ⟨xy.2, ((h2 xy.1 xy.2).mp rfl).2⟩
  by_cases hpar : k.val % 2 = 0
  · have hbob : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = true := by
      intro t hlo hhi; have := hopp t hlo hhi; simp [hpar] at this; exact this
    have hAeq : A2 = A1 := rect_fst_invariant_bob_segment s k.isLt.le hle hbob xy A1 B1 A2 B2 h1 h2
    let u0 : TreeNode T 0 := ⟨⟨k, hpar⟩, v⟩
    have hcd : ∀ (t : ℕ) (π : DeliveredBefore mask t → Bool) (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1))
        (hA : A.Nonempty) (hB : B.Nonempty)
        (hr : ∀ x y, ((treeProtocol T).prefix x y k.val k.isLt.le, transcriptBefore s t (x, y)) = (v, π) ↔ x ∈ A ∧ y ∈ B),
        condDist ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))) (v, π) =
        (uniformOn A hA).map (fun x => x.labels u0) := by
      intro t π A B hA hB hr
      rw [← condDist_treeLaw_fst s k.val k.isLt.le t v π A B hA hB hr (fun x => x.labels u0)]
      have hpos : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
        rw [probDist_map_snd]
        have h := (uniform_prod_cond_rectangle
          (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))
          (v, π) A B hr hA hB).1
        rw [probDist_map_snd] at h; exact h
      have hpos2 : 0 < ((treeLaw T).map fun xy' =>
          (xy'.1.labels u0,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
        rw [probDist_map_snd]; rw [probDist_map_snd] at hpos; exact hpos
      apply probDist_eq_of_pmf'; intro b
      rw [condDist_pmf _ hpos, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
      congr 1; simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro xy' _
      by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy') = (v, π)
      · have hp : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := congrArg Prod.fst hEq
        have hb : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.1.labels u0 := by
          rw [treeProtocol_transcript_alice xy'.1 xy'.2 k hpar, hp]
        simp [hEq, hb]
      · simp [hEq]
    unfold bitCondEntropy
    rw [hcd t2 _ A2 B2 hA2 hB2 h2, hcd t1 _ A1 B1 hA1 hB1 h1]
    subst hAeq; rfl
  · have hpar1 : k.val % 2 = 1 := by omega
    have halice : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = false := by
      intro t hlo hhi; have := hopp t hlo hhi; simp [hpar1] at this; exact this
    have hBeq : B2 = B1 := rect_snd_invariant_alice_segment s k.isLt.le hle halice xy A1 B1 A2 B2 h1 h2
    let u0 : TreeNode T 1 := ⟨⟨k, hpar1⟩, v⟩
    have hcd : ∀ (t : ℕ) (π : DeliveredBefore mask t → Bool) (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1))
        (hA : A.Nonempty) (hB : B.Nonempty)
        (hr : ∀ x y, ((treeProtocol T).prefix x y k.val k.isLt.le, transcriptBefore s t (x, y)) = (v, π) ↔ x ∈ A ∧ y ∈ B),
        condDist ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))) (v, π) =
        (uniformOn B hB).map (fun y => y.labels u0) := by
      intro t π A B hA hB hr
      rw [← condDist_treeLaw_snd s k.val k.isLt.le t v π A B hA hB hr (fun y => y.labels u0)]
      have hpos : 0 < ((treeLaw T).map fun xy' =>
          ((treeProtocol T).transcript xy'.1 xy'.2 k,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
        rw [probDist_map_snd]
        have h := (uniform_prod_cond_rectangle
          (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))
          (v, π) A B hr hA hB).1
        rw [probDist_map_snd] at h; exact h
      have hpos2 : 0 < ((treeLaw T).map fun xy' =>
          (xy'.2.labels u0,
           ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
        rw [probDist_map_snd]; rw [probDist_map_snd] at hpos; exact hpos
      apply probDist_eq_of_pmf'; intro b
      rw [condDist_pmf _ hpos, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
      congr 1; simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro xy' _
      by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t xy') = (v, π)
      · have hp : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = v := congrArg Prod.fst hEq
        have hb : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels u0 := by
          rw [treeProtocol_transcript_bob xy'.1 xy'.2 k hpar1, hp]
        simp [hEq, hb]
      · simp [hEq]
    unfold bitCondEntropy
    rw [hcd t2 _ A2 B2 hA2 hB2 h2, hcd t1 _ A1 B1 hA1 hB1 h1]
    subst hBeq; rfl

/-- At `t = N` (or `runEnd R`), `∑ k : Fin T, E[H_k(t)] = pathEntropyErr s`. -/
theorem bitCondEntropy_sum_end {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    ∑ k : Fin T, distExpect (treeLaw T) (fun xy =>
      bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
        (transcriptBefore s N xy)) = pathEntropyErr s := by
  -- For each `k`, `E[H_k(N)] = H(B_k | V_{k-1}, Π_N)`.
  -- By rectangle independence, `H(B_k | V_{k-1}, Π_N) = H(B_k | V_{k-1}, Y, Π_N)` for even `k`,
  -- and `= H(B_k | V_{k-1}, X, Π_N)` for odd `k`!
  -- And by chain rule, `H(P | Y, Π_N) = ∑_{k even} H(B_k | V_{k-1}, Y, Π_N)` and
  -- `H(P | X, Π_N) = ∑_{k odd} H(B_k | V_{k-1}, X, Π_N)`!
  have hterm_eq : ∀ k : Fin T,
      distExpect (treeLaw T) (fun xy =>
        bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s N xy)) =
      condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).transcript xy.1 xy.2 k,
         ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s N xy))) := by
    intro k
    rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; rfl
  simp_rw [hterm_eq]
  -- Chain rule for `H(P | Y, Π_N)` and `H(P | X, Π_N)` by induction on prefix length `m ≤ T`!
  have hchainY : ∀ (m : ℕ) (hm : m ≤ T),
      condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).prefix xy.1 xy.2 m hm, (xy.2, transcriptBefore s N xy))) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin T => k.val < m ∧ k.val % 2 = 0),
        condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2 k,
           ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s N xy))) := by
    intro m; induction m with
    | zero =>
      intro hm
      have hfilt : (Finset.univ.filter fun k : Fin T => k.val < 0 ∧ k.val % 2 = 0) = ∅ := by
        ext k; simp
      rw [hfilt, Finset.sum_empty]
      have hdet := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, transcriptBefore s N xy))
        (fun _ => (Fin.elim0 : Fin 0 → Bool))
      rw [probDist_map_map] at hdet
      exact (congrArg condEntropy (congrArg (fun f => ProbDist.map f _)
        (funext fun xy => Prod.ext (funext fun j => Fin.elim0 j) rfl))).trans hdet
    | succ m ihm =>
      intro hm
      have hm0 : m ≤ T := Nat.le_of_succ_le hm
      -- Split `prefix (m + 1)` into `(prefix m, transcript ⟨m, hm⟩)`!
      let eSnoc : (Fin (m + 1) → Bool) ≃ ((Fin m → Bool) × Bool) :=
        { toFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by funext j; exact Fin.snoc_init_self f |> fun h => congrFun h j
          right_inv := fun ⟨f, b⟩ => Prod.ext (by funext j; simp) (by simp) }
      have hsplit : condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).prefix xy.1 xy.2 (m + 1) hm, (xy.2, transcriptBefore s N xy))) =
          condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy))) +
          condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))) := by
        rw [← condEntropy_map_equiv_fst _ eSnoc, probDist_map_map]
        have hpair := condEntropy_pair ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩,
           ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy))))
        have hswap := condEntropy_map_equiv_fst
          ((treeLaw T).map fun xy =>
            (((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩, (treeProtocol T).prefix xy.1 xy.2 m hm0),
             (xy.2, transcriptBefore s N xy)))
          (Equiv.prodComm Bool (Fin m → Bool))
        rw [probDist_map_map] at hpair hswap
        have hmap_eq : ((treeLaw T).map (fun xy =>
            (eSnoc ((treeProtocol T).prefix xy.1 xy.2 (m + 1) hm), (xy.2, transcriptBefore s N xy)))) =
            ((treeLaw T).map (fun xy =>
              (((treeProtocol T).prefix xy.1 xy.2 m hm0, (treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩),
               (xy.2, transcriptBefore s N xy)))) := by
          congr 1; funext xy; simp only [eSnoc, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
          refine ⟨funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ m) hm j,
            ((treeProtocol T).prefix_castLE xy.1 xy.2 hm le_rfl (Fin.last m)).symm⟩
        dsimp only [Function.comp_def]
        rw [hmap_eq]
        simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap
        linarith
      rw [hsplit, ihm hm0]
      let k0 : Fin T := ⟨m, hm⟩
      by_cases hmev : m % 2 = 0
      · -- Drop `xy.2` from conditioning because `B_m` depends only on `X` and `X ⊥ Y | (V_{m-1}, Π_N)`!
        have hdropY : condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 k0,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))) =
            condEntropy ((treeLaw T).map fun xy =>
              ((treeProtocol T).transcript xy.1 xy.2 k0,
               ((treeProtocol T).prefix xy.1 xy.2 m hm0, transcriptBefore s N xy))) := by
          rw [condEntropy_eq_expect, condEntropy_eq_expect, probDist_map_snd, probDist_map_snd,
            distExpect_map, distExpect_map]
          apply Finset.sum_congr rfl; intro xy _
          congr 1; apply congrArg shannonEntropy
          set v := (treeProtocol T).prefix xy.1 xy.2 m hm0
          set π := transcriptBefore s N xy
          obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m hm0 N v π
          have hA : A.Nonempty := ⟨xy.1, ((hrect xy.1 xy.2).mp rfl).1⟩
          have hB : B.Nonempty := ⟨xy.2, ((hrect xy.1 xy.2).mp rfl).2⟩
          let u0 : TreeNode T 0 := ⟨⟨k0, hmev⟩, v⟩
          -- Both conditional distributions equal `(uniformOn A hA).map (fun x => x.labels u0)`!
          have hrectY : ∀ x y, ((treeProtocol T).prefix x y m hm0, (y, transcriptBefore s N (x, y))) =
              (v, (xy.2, π)) ↔ x ∈ A ∧ y ∈ ({xy.2} : Finset (TreeInput T 1)) := by
            intro x y; simp only [Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hp, rfl, ht⟩; exact ⟨((hrect x xy.2).mp (Prod.ext hp ht)).1, rfl⟩
            · rintro ⟨hx, rfl⟩
              have hEq := (hrect x xy.2).mpr ⟨hx, ((hrect xy.1 xy.2).mp rfl).2⟩
              exact ⟨congrArg Prod.fst hEq, rfl, congrArg Prod.snd hEq⟩
          have hcd1 := uniform_prod_cond_rectangle
            (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, (xy'.2, transcriptBefore s N xy')))
            (v, (xy.2, π)) A {xy.2} hrectY hA (Finset.singleton_nonempty _)
          have hcd2 := uniform_prod_cond_rectangle
            (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, transcriptBefore s N xy'))
            (v, π) A B hrect hA hB
          -- Both map to `(uniformOn A hA).map (fun x => x.labels u0)`
          have hlaw1 : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k0,
               ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, (xy'.2, transcriptBefore s N xy')))) (v, (xy.2, π)) =
              (uniformOn A hA).map (fun x => x.labels u0) := by
            refine (condDist_rect_map _ _ A {xy.2} hA (Finset.singleton_nonempty _) hrectY
              (fun xy' => (treeProtocol T).transcript xy'.1 xy'.2 k0) (fun xy' => xy'.1.labels u0)
              (fun xy' hEq => by
                have hp : (treeProtocol T).prefix xy'.1 xy'.2 m hm0 = v := (Prod.mk.inj hEq).1
                rw [treeProtocol_transcript_alice xy'.1 xy'.2 k0 hmev, hp])).trans ?_
            exact prod_map_fst (uniformOn A hA) (uniformOn {xy.2} (Finset.singleton_nonempty _)) (fun x => x.labels u0)
          have hlaw2 : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k0,
               ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, transcriptBefore s N xy'))) (v, π) =
              (uniformOn A hA).map (fun x => x.labels u0) := by
            refine (condDist_rect_map _ _ A B hA hB hrect
              (fun xy' => (treeProtocol T).transcript xy'.1 xy'.2 k0) (fun xy' => xy'.1.labels u0)
              (fun xy' hEq => by
                have hp : (treeProtocol T).prefix xy'.1 xy'.2 m hm0 = v := (Prod.mk.inj hEq).1
                rw [treeProtocol_transcript_alice xy'.1 xy'.2 k0 hmev, hp])).trans ?_
            exact prod_map_fst (uniformOn A hA) (uniformOn B hB) (fun x => x.labels u0)
          rw [hlaw1, hlaw2]
        rw [hdropY]
        have hfilt : (Finset.univ.filter fun k : Fin T => k.val < m + 1 ∧ k.val % 2 = 0) =
            insert k0 (Finset.univ.filter fun k : Fin T => k.val < m ∧ k.val % 2 = 0) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k0, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp [k0]), add_comm]
      · -- `m` is odd: `B_m` is a deterministic function of `(V_{m-1}, Y)`, so conditional entropy is `0`!
        have hzero : condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 k0,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))) = 0 := by
          have hm1 : m % 2 = 1 := by omega
          have hdet := condEntropy_det_zero ((treeLaw T).map fun xy =>
              ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))
            (fun q => q.2.1.labels ⟨⟨k0, hm1⟩, q.1⟩)
          rw [probDist_map_map] at hdet
          have heq : ((treeLaw T).map fun xy =>
              ((treeProtocol T).transcript xy.1 xy.2 k0,
               ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))) =
              ((treeLaw T).map ((fun x => (x.2.1.labels ⟨⟨k0, hm1⟩, x.1⟩, x)) ∘
                fun xy => ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.2, transcriptBefore s N xy)))) := by
            congr 1; funext xy; exact Prod.ext (treeProtocol_transcript_bob xy.1 xy.2 k0 hm1) rfl
          rw [heq]; exact hdet
        rw [hzero, add_zero]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  -- Symmetric chain rule for `H(P | X, Π_N)`!
  have hchainX : ∀ (m : ℕ) (hm : m ≤ T),
      condEntropy ((treeLaw T).map fun xy =>
        ((treeProtocol T).prefix xy.1 xy.2 m hm, (xy.1, transcriptBefore s N xy))) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin T => k.val < m ∧ k.val % 2 = 1),
        condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2 k,
           ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s N xy))) := by
    intro m; induction m with
    | zero =>
      intro hm
      have hfilt : (Finset.univ.filter fun k : Fin T => k.val < 0 ∧ k.val % 2 = 1) = ∅ := by
        ext k; simp
      rw [hfilt, Finset.sum_empty]
      have hdet := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, transcriptBefore s N xy))
        (fun _ => (Fin.elim0 : Fin 0 → Bool))
      rw [probDist_map_map] at hdet
      exact (congrArg condEntropy (congrArg (fun f => ProbDist.map f _)
        (funext fun xy => Prod.ext (funext fun j => Fin.elim0 j) rfl))).trans hdet
    | succ m ihm =>
      intro hm
      have hm0 : m ≤ T := Nat.le_of_succ_le hm
      let eSnoc : (Fin (m + 1) → Bool) ≃ ((Fin m → Bool) × Bool) :=
        { toFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by funext j; exact Fin.snoc_init_self f |> fun h => congrFun h j
          right_inv := fun ⟨f, b⟩ => Prod.ext (by funext j; simp) (by simp) }
      have hsplit : condEntropy ((treeLaw T).map fun xy =>
          ((treeProtocol T).prefix xy.1 xy.2 (m + 1) hm, (xy.1, transcriptBefore s N xy))) =
          condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy))) +
          condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))) := by
        rw [← condEntropy_map_equiv_fst _ eSnoc, probDist_map_map]
        have hpair := condEntropy_pair ((treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩,
           ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy))))
        have hswap := condEntropy_map_equiv_fst
          ((treeLaw T).map fun xy =>
            (((treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩, (treeProtocol T).prefix xy.1 xy.2 m hm0),
             (xy.1, transcriptBefore s N xy)))
          (Equiv.prodComm Bool (Fin m → Bool))
        rw [probDist_map_map] at hpair hswap
        have hmap_eq : ((treeLaw T).map (fun xy =>
            (eSnoc ((treeProtocol T).prefix xy.1 xy.2 (m + 1) hm), (xy.1, transcriptBefore s N xy)))) =
            ((treeLaw T).map (fun xy =>
              (((treeProtocol T).prefix xy.1 xy.2 m hm0, (treeProtocol T).transcript xy.1 xy.2 ⟨m, hm⟩),
               (xy.1, transcriptBefore s N xy)))) := by
          congr 1; funext xy; simp only [eSnoc, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
          refine ⟨funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ m) hm j,
            ((treeProtocol T).prefix_castLE xy.1 xy.2 hm le_rfl (Fin.last m)).symm⟩
        dsimp only [Function.comp_def]
        rw [hmap_eq]
        simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap
        linarith
      rw [hsplit, ihm hm0]
      let k0 : Fin T := ⟨m, hm⟩
      by_cases hmev : m % 2 = 0
      · have hzero : condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 k0,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))) = 0 := by
          have hdet := condEntropy_det_zero ((treeLaw T).map fun xy =>
              ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))
            (fun q => q.2.1.labels ⟨⟨k0, hmev⟩, q.1⟩)
          rw [probDist_map_map] at hdet
          have heq : ((treeLaw T).map fun xy =>
              ((treeProtocol T).transcript xy.1 xy.2 k0,
               ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))) =
              ((treeLaw T).map ((fun x => (x.2.1.labels ⟨⟨k0, hmev⟩, x.1⟩, x)) ∘
                fun xy => ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))) := by
            congr 1; funext xy; exact Prod.ext (treeProtocol_transcript_alice xy.1 xy.2 k0 hmev) rfl
          rw [heq]; exact hdet
        rw [hzero, add_zero]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hm1 : m % 2 = 1 := by omega
        have hdropX : condEntropy ((treeLaw T).map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 k0,
             ((treeProtocol T).prefix xy.1 xy.2 m hm0, (xy.1, transcriptBefore s N xy)))) =
            condEntropy ((treeLaw T).map fun xy =>
              ((treeProtocol T).transcript xy.1 xy.2 k0,
               ((treeProtocol T).prefix xy.1 xy.2 m hm0, transcriptBefore s N xy))) := by
          rw [condEntropy_eq_expect, condEntropy_eq_expect, probDist_map_snd, probDist_map_snd,
            distExpect_map, distExpect_map]
          apply Finset.sum_congr rfl; intro xy _
          congr 1; apply congrArg shannonEntropy
          set v := (treeProtocol T).prefix xy.1 xy.2 m hm0
          set π := transcriptBefore s N xy
          obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m hm0 N v π
          have hA : A.Nonempty := ⟨xy.1, ((hrect xy.1 xy.2).mp rfl).1⟩
          have hB : B.Nonempty := ⟨xy.2, ((hrect xy.1 xy.2).mp rfl).2⟩
          let u0 : TreeNode T 1 := ⟨⟨k0, hm1⟩, v⟩
          have hrectX : ∀ x y, ((treeProtocol T).prefix x y m hm0, (x, transcriptBefore s N (x, y))) =
              (v, (xy.1, π)) ↔ x ∈ ({xy.1} : Finset (TreeInput T 0)) ∧ y ∈ B := by
            intro x y; simp only [Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hp, rfl, ht⟩; exact ⟨rfl, ((hrect xy.1 y).mp (Prod.ext hp ht)).2⟩
            · rintro ⟨rfl, hy⟩
              have hEq := (hrect xy.1 y).mpr ⟨((hrect xy.1 xy.2).mp rfl).1, hy⟩
              exact ⟨congrArg Prod.fst hEq, rfl, congrArg Prod.snd hEq⟩
          have hcd1 := uniform_prod_cond_rectangle
            (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, (xy'.1, transcriptBefore s N xy')))
            (v, (xy.1, π)) {xy.1} B hrectX (Finset.singleton_nonempty _) hB
          have hcd2 := uniform_prod_cond_rectangle
            (fun xy' : TreeInput T 0 × TreeInput T 1 => ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, transcriptBefore s N xy'))
            (v, π) A B hrect hA hB
          have hlaw1 : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k0,
               ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, (xy'.1, transcriptBefore s N xy')))) (v, (xy.1, π)) =
              (uniformOn B hB).map (fun y => y.labels u0) := by
            refine (condDist_rect_map _ _ {xy.1} B (Finset.singleton_nonempty _) hB hrectX
              (fun xy' => (treeProtocol T).transcript xy'.1 xy'.2 k0) (fun xy' => xy'.2.labels u0)
              (fun xy' hEq => by
                have hp : (treeProtocol T).prefix xy'.1 xy'.2 m hm0 = v := (Prod.mk.inj hEq).1
                rw [treeProtocol_transcript_bob xy'.1 xy'.2 k0 hm1, hp])).trans ?_
            exact prod_map_snd (uniformOn {xy.1} (Finset.singleton_nonempty _)) (uniformOn B hB) (fun y => y.labels u0)
          have hlaw2 : condDist ((treeLaw T).map fun xy' =>
              ((treeProtocol T).transcript xy'.1 xy'.2 k0,
               ((treeProtocol T).prefix xy'.1 xy'.2 m hm0, transcriptBefore s N xy'))) (v, π) =
              (uniformOn B hB).map (fun y => y.labels u0) := by
            refine (condDist_rect_map _ _ A B hA hB hrect
              (fun xy' => (treeProtocol T).transcript xy'.1 xy'.2 k0) (fun xy' => xy'.2.labels u0)
              (fun xy' hEq => by
                have hp : (treeProtocol T).prefix xy'.1 xy'.2 m hm0 = v := (Prod.mk.inj hEq).1
                rw [treeProtocol_transcript_bob xy'.1 xy'.2 k0 hm1, hp])).trans ?_
            exact prod_map_snd (uniformOn A hA) (uniformOn B hB) (fun y => y.labels u0)
          rw [hlaw1, hlaw2]
        rw [hdropX]
        have hfilt : (Finset.univ.filter fun k : Fin T => k.val < m + 1 ∧ k.val % 2 = 1) =
            insert k0 (Finset.univ.filter fun k : Fin T => k.val < m ∧ k.val % 2 = 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k0, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp [k0]), add_comm]
  have hY := hchainY T le_rfl
  have hX := hchainX T le_rfl
  have hprefT : ∀ xy : TreeInput T 0 × TreeInput T 1,
      (treeProtocol T).prefix xy.1 xy.2 T le_rfl = (treeProtocol T).transcript xy.1 xy.2 :=
    fun xy => rfl
  simp_rw [hprefT] at hY hX
  unfold pathEntropyErr
  rw [hY, hX]
  have hev : (Finset.univ.filter fun k : Fin T => k.val < T ∧ k.val % 2 = 0) =
      Finset.univ.filter (fun k : Fin T => k.val % 2 = 0) := by
    ext k; simp [k.isLt]
  have hodd : (Finset.univ.filter fun k : Fin T => k.val < T ∧ k.val % 2 = 1) =
      Finset.univ.filter (fun k : Fin T => ¬ k.val % 2 = 0) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k.isLt]; omega
  rw [hev, hodd, Finset.sum_filter_add_sum_filter_not]

/-- Supermartingale property of `bitCondEntropy` along any monotone time increase `t1 ≤ t2`:
for any event `E` measurable w.r.t. `(V_{k-1}, Π_{<t1})`, `E[H_k(t2) * 1_E] ≤ E[H_k(t1) * 1_E]`. -/
theorem bitCondEntropy_supermartingale {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (E : (Fin k.val → Bool) → (DeliveredBefore mask t1 → Bool) → Prop) :
    distExpect (treeLaw T) (fun xy =>
      if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t1 xy) then
        bitCondEntropy s k t2 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t2 xy)
      else 0) ≤
    distExpect (treeLaw T) (fun xy =>
      if E ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t1 xy) then
        bitCondEntropy s k t1 ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t1 xy)
      else 0) := by
  -- Conditioning on each atom `(v, π1)` with `E v π1`, `E[H(B_k | v, Π_{<t2}) | v, π1] ≤ H(B_k | v, π1)`
  -- by concavity of `shannonEntropy` (or directly `condEntropy_conditioning_le` on the conditional law)!
  let restr : (DeliveredBefore mask t2 → Bool) → (DeliveredBefore mask t1 → Bool) :=
    fun π2 ⟨t, ht⟩ => π2 ⟨t, lt_of_lt_of_le ht hle⟩
  have hrestr : ∀ xy, restr (transcriptBefore s t2 xy) = transcriptBefore s t1 xy := fun _ => rfl
  let g1 : TreeInput T 0 × TreeInput T 1 → (Fin k.val → Bool) × (DeliveredBefore mask t1 → Bool) :=
    fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t1 xy)
  let g2 : TreeInput T 0 × TreeInput T 1 → (Fin k.val → Bool) × (DeliveredBefore mask t2 → Bool) :=
    fun xy => ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t2 xy)
  -- Group both sides by `c1 = g1 xy`!
  have hgroup : ∀ (f : TreeInput T 0 × TreeInput T 1 → ℝ),
      distExpect (treeLaw T) (fun xy => if E (g1 xy).1 (g1 xy).2 then f xy else 0) =
      ∑ c1 ∈ Finset.univ.filter (fun c : (Fin k.val → Bool) × (DeliveredBefore mask t1 → Bool) => E c.1 c.2),
        ((treeLaw T).map g1).pmf c1 *
          distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) c1) f := by
    intro f
    unfold distExpect
    have h1 : ∑ xy : TreeInput T 0 × TreeInput T 1,
        (treeLaw T).pmf xy * (if E (g1 xy).1 (g1 xy).2 then f xy else 0) =
        ∑ c1 ∈ Finset.univ.filter (fun c : (Fin k.val → Bool) × (DeliveredBefore mask t1 → Bool) => E c.1 c.2),
          ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = c1), (treeLaw T).pmf xy * f xy := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro c1 _
      by_cases hE : E c1.1 c1.2
      · simp only [hE, ↓reduceIte]
        apply Finset.sum_congr rfl; intro xy hxy
        rw [(Finset.mem_filter.mp hxy).2]; simp [hE]
      · simp only [hE, ↓reduceIte]
        apply Finset.sum_eq_zero; intro xy hxy
        rw [(Finset.mem_filter.mp hxy).2]; simp [hE]
    rw [h1]
    apply Finset.sum_congr rfl; intro c1 _
    by_cases hp0 : ((treeLaw T).map g1).pmf c1 = 0
    · rw [hp0, zero_mul]
      apply Finset.sum_eq_zero; intro xy hxy
      have hpmf0 : (treeLaw T).pmf xy = 0 := by
        have hle' : (treeLaw T).pmf xy ≤ ((treeLaw T).map g1).pmf c1 := by
          rw [← (Finset.mem_filter.mp hxy).2]; exact probDist_map_pmf_ge _ g1 xy
        exact le_antisymm (hle'.trans hp0.le) (ProbDist.nonneg _ _)
      rw [hpmf0, zero_mul]
    · have hpos : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf c1 := by
        rw [probDist_map_snd]; exact lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp0)
      rw [Finset.mul_sum]
      have hterm : ∀ xy : TreeInput T 0 × TreeInput T 1,
          ((treeLaw T).map g1).pmf c1 * ((condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) c1).pmf xy * f xy) =
          if g1 xy = c1 then (treeLaw T).pmf xy * f xy else 0 := by
        intro xy
        rw [condDist_pmf _ hpos, probDist_map_snd]
        have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, c1) =
            if g1 xy = c1 then (treeLaw T).pmf xy else 0 := by
          simp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp
          · intro xy' _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).1)]
          · simp
        rw [hJ]
        by_cases hEq : g1 xy = c1
        · simp only [hEq, ↓reduceIte]; field_simp [hp0]
        · simp [hEq]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hgroup, hgroup]
  apply Finset.sum_le_sum; intro c1 _
  by_cases hp0 : ((treeLaw T).map g1).pmf c1 = 0
  · simp [hp0]
  · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
    have hpos : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf c1 := by
      rw [probDist_map_snd]; exact lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp0)
    -- On `P := condDist (treeLaw T | g1 = c1)`, `E_P[H(B_k | g2)] = H_P(B_k | g2) ≤ H_P(B_k) = H(B_k | g1 = c1)`!
    let P := condDist ((treeLaw T).map fun xy => (xy, g1 xy)) c1
    have hRHS : distExpect P (fun xy => bitCondEntropy s k t1 (g1 xy).1 (g1 xy).2) =
        shannonEntropy (P.map fun xy => (treeProtocol T).transcript xy.1 xy.2 k) := by
      have hconst : ∀ xy, P.pmf xy ≠ 0 → g1 xy = c1 := by
        intro xy hnz
        rw [condDist_pmf _ hpos] at hnz
        by_contra hne
        apply hnz
        have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, c1) = 0 := by
          simp only [ProbDist.map]
          apply Finset.sum_eq_zero; intro xy' _
          by_cases h1 : xy' = xy
          · subst h1; simp [hne]
          · simp [h1]
        simp [hJ]
      have hLHS_eq : distExpect P (fun xy => bitCondEntropy s k t1 (g1 xy).1 (g1 xy).2) =
          bitCondEntropy s k t1 c1.1 c1.2 := by
        unfold distExpect
        have : ∑ xy, P.pmf xy * bitCondEntropy s k t1 (g1 xy).1 (g1 xy).2 =
            ∑ xy, P.pmf xy * bitCondEntropy s k t1 c1.1 c1.2 := by
          apply Finset.sum_congr rfl; intro xy _
          by_cases hnz : P.pmf xy = 0
          · simp [hnz]
          · rw [hconst xy hnz]
        rw [this, ← Finset.sum_mul, P.sum_one, one_mul]
      rw [hLHS_eq]; unfold bitCondEntropy
      congr 1; apply probDist_eq_of_pmf'; intro b
      have hpos_b : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, g1 xy)).snd.pmf c1 := by
        rw [probDist_map_snd]; rw [probDist_map_snd] at hpos; exact hpos
      rw [condDist_pmf _ hpos_b, probDist_map_snd]
      simp only [ProbDist.map, P]
      have h1 : ∀ xy, (if (treeProtocol T).transcript xy.1 xy.2 k = b then
          (condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) c1).pmf xy else 0) =
          (if (treeProtocol T).transcript xy.1 xy.2 k = b ∧ g1 xy = c1 then (treeLaw T).pmf xy else 0) /
          ((treeLaw T).map g1).pmf c1 := by
        intro xy
        rw [condDist_pmf _ hpos, probDist_map_snd]
        have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, c1) =
            if g1 xy = c1 then (treeLaw T).pmf xy else 0 := by
          simp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp
          · intro xy' _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).1)]
          · simp
        rw [hJ]
        by_cases h1 : (treeProtocol T).transcript xy.1 xy.2 k = b <;> by_cases h2 : g1 xy = c1 <;> simp [h1, h2]
      trans ((∑ xy : TreeInput T 0 × TreeInput T 1,
          if (treeProtocol T).transcript xy.1 xy.2 k = b ∧ g1 xy = c1 then (treeLaw T).pmf xy else 0) /
          ((treeLaw T).map g1).pmf c1)
      · congr 1
        apply Finset.sum_congr rfl; intro xy _
        by_cases h1 : (treeProtocol T).transcript xy.1 xy.2 k = b <;> by_cases h2 : g1 xy = c1 <;> simp [h1, h2]
      · rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro xy _
        by_cases h1b : (treeProtocol T).transcript xy.1 xy.2 k = b <;> by_cases h2b : g1 xy = c1
        · simp only [h1b, h2b, and_self, ↓reduceIte]
          have := h1 xy; simp only [h1b, h2b, and_self, ↓reduceIte] at this; exact this.symm
        · simp only [h1b, h2b, and_false, ↓reduceIte, zero_div]
          have := h1 xy; simp only [h1b, h2b, and_false, ↓reduceIte, zero_div] at this; exact this.symm
        · simp only [h1b, h2b, false_and, ↓reduceIte, zero_div]
        · simp only [h1b, h2b, false_and, ↓reduceIte, zero_div]
    have hLHS : distExpect P (fun xy => bitCondEntropy s k t2 (g2 xy).1 (g2 xy).2) =
        condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, g2 xy)) := by
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
      unfold distExpect
      apply Finset.sum_congr rfl; intro xy _
      by_cases hP0 : P.pmf xy = 0
      · simp [hP0]
      · congr 1; unfold bitCondEntropy; apply congrArg shannonEntropy
        have hg1 : g1 xy = c1 := by
          rw [condDist_pmf _ hpos] at hP0
          by_contra hne; apply hP0
          have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, c1) = 0 := by
            simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy' _
            by_cases h1 : xy' = xy; subst h1; simp [hne]; simp [h1]
          simp [hJ]
        have hposP : 0 < (P.map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k, g2 xy')).snd.pmf (g2 xy) := by
          rw [probDist_map_snd]
          have hPpos : 0 < P.pmf xy := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hP0)
          exact lt_of_lt_of_le hPpos (probDist_map_pmf_ge P g2 xy)
        have hposG : 0 < ((treeLaw T).map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k, g2 xy')).snd.pmf (g2 xy) := by
          rw [probDist_map_snd]
          have hTpos : 0 < (treeLaw T).pmf xy := by
            unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
          exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g2 xy)
        apply probDist_eq_of_pmf'; intro b
        rw [condDist_pmf _ hposP, condDist_pmf _ hposG, probDist_map_snd, probDist_map_snd]
        -- On `{xy' | g2 xy' = g2 xy}`, automatically `g1 xy' = c1`, so `P.pmf xy' = (treeLaw T).pmf xy' / ((treeLaw T).map g1).pmf c1`!
        have hg2_imp : ∀ xy', g2 xy' = g2 xy → g1 xy' = c1 := by
          intro xy' h2
          rw [← hg1]
          exact Prod.ext (Prod.mk.inj h2).1 (congrArg restr (Prod.mk.inj h2).2)
        have hnum : (P.map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k, g2 xy')).pmf (b, g2 xy) =
            (((treeLaw T).map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k, g2 xy')).pmf (b, g2 xy)) /
            ((treeLaw T).map g1).pmf c1 := by
          simp only [ProbDist.map]; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro xy' _
          by_cases hEq : ((treeProtocol T).transcript xy'.1 xy'.2 k, g2 xy') = (b, g2 xy)
          · have hg1' : g1 xy' = c1 := hg2_imp xy' (Prod.mk.inj hEq).2
            rw [if_pos hEq, if_pos hEq]
            dsimp only [P]; rw [condDist_pmf _ hpos, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy'' => (xy'', g1 xy'')).pmf (xy', c1) = (treeLaw T).pmf xy' := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy']
              · simp [hg1']
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; rfl
          · rw [if_neg hEq, if_neg hEq, zero_div]
        have hden : (P.map g2).pmf (g2 xy) = ((treeLaw T).map g2).pmf (g2 xy) / ((treeLaw T).map g1).pmf c1 := by
          simp only [ProbDist.map]; rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro xy' _
          by_cases hEq : g2 xy' = g2 xy
          · have hg1' : g1 xy' = c1 := hg2_imp xy' hEq
            rw [if_pos hEq, if_pos hEq]
            dsimp only [P]; rw [condDist_pmf _ hpos, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy'' => (xy'', g1 xy'')).pmf (xy', c1) = (treeLaw T).pmf xy' := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy']
              · simp [hg1']
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; rfl
          · rw [if_neg hEq, if_neg hEq, zero_div]
        rw [hnum, hden, div_div_div_cancel_right₀ hp0]
    rw [hLHS, hRHS]
    have hle_ent := condEntropy_conditioning_le (P.map fun xy =>
      ((treeProtocol T).transcript xy.1 xy.2 k, (g2 xy, ())))
    rw [probDist_map_map, probDist_map_map] at hle_ent
    have hunit : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, ())) =
        shannonEntropy (P.map fun xy => (treeProtocol T).transcript xy.1 xy.2 k) := by
      have hprod : (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, ())) =
          (P.map fun xy => (treeProtocol T).transcript xy.1 xy.2 k).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨b, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_punit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro xy _; simp [Prod.mk.injEq]
      rw [hprod, condEntropy_prod]
    have heqv : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, (g2 xy, ()))) =
        condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, g2 xy)) := by
      have h := condEntropy_map_equiv_snd
        (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k, (g2 xy, ())))
        (Equiv.prodPUnit _)
      rw [probDist_map_map] at h; exact h.symm
    exact (le_of_eq heqv.symm).trans (hle_ent.trans (le_of_eq hunit))

/-! #### Part 3: Step 3 — Layer-cake submartingale bound for `subtreeDeficitX` and `subtreeDeficitY` -/

/-- Exact KL-increment bound on a single Alice run `[t1, t2)` for Bob-owned level `m` (`m.val % 2 = 1`):
for any event `E` measurable w.r.t. `(V_{m-1}, Π_{<t1})` on which `min(q, 1 - q) > η`,
`E[(D_{1-B_m}^X(t2) - D_{1-B_m}^X(t1)) * 1_E] ≥ (η / (1 - η)) * E[(D_{B_m}^X(t2) - D_{B_m}^X(t1)) * 1_E]`.
More strongly, pointwise on each `(v, π1)`, writing `Q := min(q, 1 - q)`:
`E[D_{1-B_m}^X(t2) - D_{1-B_m}^X(t1) | v, π1] ≥ (Q / (1 - Q)) * E[D_{B_m}^X(t2) - D_{B_m}^X(t1) | v, π1]`. -/
theorem subtreeDeficitX_step_ratio {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 1) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (halice : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = false)
    (v : Fin m.val → Bool) (π1 : DeliveredBefore mask t1 → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t1 xy)).pmf (v, π1)) :
    let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t1 xy)
    let P := condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)
    let q := bitCondProb s m t1 v π1
    let Q := min q (1 - q)
    0 ≤ distExpect P (fun xy =>
        subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) ∧
    0 ≤ distExpect P (fun xy =>
        subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) ∧
    (Q / (1 - Q)) * distExpect P (fun xy =>
        subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) ≤
      distExpect P (fun xy =>
        subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) := by
  intro g1 P q Q
  obtain ⟨A1, B1, hrect1⟩ := treeLaw_prefix_rect s m.val m.isLt.le t1 v π1
  -- Since `hpos > 0`, there is some `xy0` with `g1 xy0 = (v, π1)`!
  have hex : ∃ xy0 : TreeInput T 0 × TreeInput T 1, g1 xy0 = (v, π1) := by
    by_contra hno; push_neg at hno
    have h0 : ((treeLaw T).map g1).pmf (v, π1) = 0 := by
      simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
    linarith
  obtain ⟨xy0, hxy0⟩ := hex
  have hA1 : A1.Nonempty := ⟨xy0.1, ((hrect1 xy0.1 xy0.2).mp hxy0).1⟩
  have hB1 : B1.Nonempty := ⟨xy0.2, ((hrect1 xy0.1 xy0.2).mp hxy0).2⟩
  have hP_prod : P = (uniformOn A1 hA1).prod (uniformOn B1 hB1) :=
    (uniform_prod_cond_rectangle g1 (v, π1) A1 B1 hrect1 hA1 hB1).2
  -- On `[t1, t2)` only Alice speaks, so `transcriptBefore s t2 (x, y)` for `(x, y) ∈ A1 × B1`
  -- depends ONLY on `x` (call it `π2OfX x`)!
  have hπ2_indep_y : ∀ x ∈ A1, ∀ y₁ ∈ B1, ∀ y₂ ∈ B1,
      transcriptBefore s t2 (x, y₁) = transcriptBefore s t2 (x, y₂) := by
    intro x hx y₁ hy₁ y₂ hy₂
    have hEq1 := (hrect1 x y₁).mpr ⟨hx, hy₁⟩
    have hEq2 := (hrect1 x y₂).mpr ⟨hx, hy₂⟩
    have hslot : ∀ (k : ℕ) (hk : k < t2) (t : Delivered mask), t.val.val = k →
        s.transcript x y₁ t = s.transcript x y₂ t := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk t htk
        by_cases hlt1 : k < t1
        · have h1 := congrFun (congrArg Prod.snd hEq1) ⟨t, by omega⟩
          have h2 := congrFun (congrArg Prod.snd hEq2) ⟨t, by omega⟩
          exact h1.trans h2.symm
        · have hsp : s.schedule t = false := halice t (by omega) (by omega)
          rw [NoiselessStrategy.transcript, NoiselessStrategy.transcript]
          simp only [hsp, Bool.false_eq_true, ↓reduceIte]
          congr 1; funext ⟨t', ht'⟩
          exact ih t'.val.val (by omega) (by omega) t' rfl
    funext ⟨t, ht⟩; exact hslot t.val.val ht t rfl
  let π2OfX : TreeInput T 0 → (DeliveredBefore mask t2 → Bool) := fun x => transcriptBefore s t2 (x, xy0.2)
  let u0 : TreeNode T 1 := ⟨⟨m, hm⟩, v⟩
  -- For `b : Bool`, let `Δ b := E_{x ~ uniformOn A1}[subtreeDeficitX s m b t2 v (π2OfX x) - subtreeDeficitX s m b t1 v π1]`!
  let Δ : Bool → ℝ := fun b =>
    distExpect (uniformOn A1 hA1) (fun x =>
      subtreeDeficitX s m b t2 v (π2OfX x) - subtreeDeficitX s m b t1 v π1)
  -- Show `0 ≤ Δ b` for each `b : Bool`!
  have hΔ_nn : ∀ b : Bool, 0 ≤ Δ b := by
    intro b
    unfold Δ subtreeDeficitX
    rw [distExpect_sub, distExpect_const]
    -- `shannonEntropy (condDist J1 (v, π1)) - E_{x ~ A1}[shannonEntropy (condDist J2 (v, π2OfX x))] ≥ 0`
    -- because `condDist J2 (v, π2OfX x)` is `condDist (uniformOn A1 | π2OfX = π2OfX x)` mapped to `X_{sub(v, b)}`!
    let fSub : TreeInput T 0 → (childSubtreeNodes T 0 m v b → Bool) := fun x u => x.labels u.1
    have hH1 : shannonEntropy (condDist ((treeLaw T).map fun xy =>
        (fSub xy.1, g1 xy)) (v, π1)) =
        shannonEntropy ((uniformOn A1 hA1).map fSub) := by
      rw [condDist_treeLaw_fst s m.val m.isLt.le t1 v π1 A1 B1 hA1 hB1 hrect1 fSub]
    have hH2 : distExpect (uniformOn A1 hA1) (fun x =>
        shannonEntropy (condDist ((treeLaw T).map fun xy =>
          (fSub xy.1, ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t2 xy))) (v, π2OfX x))) =
        condEntropy ((uniformOn A1 hA1).map fun x => (fSub x, π2OfX x)) := by
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
      unfold distExpect
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ A1
      · apply congrArg ((uniformOn A1 hA1).pmf x * ·); apply congrArg shannonEntropy
        obtain ⟨A2, B2, hrect2⟩ := treeLaw_prefix_rect s m.val m.isLt.le t2 v (π2OfX x)
        have hxy2 : ((treeProtocol T).prefix x xy0.2 m.val m.isLt.le, transcriptBefore s t2 (x, xy0.2)) = (v, π2OfX x) := by
          have h1 := (hrect1 x xy0.2).mpr ⟨hx, ((hrect1 xy0.1 xy0.2).mp hxy0).2⟩
          exact Prod.ext (Prod.mk.inj h1).1 rfl
        have hA2 : A2.Nonempty := ⟨x, ((hrect2 x xy0.2).mp hxy2).1⟩
        have hB2 : B2.Nonempty := ⟨xy0.2, ((hrect2 x xy0.2).mp hxy2).2⟩
        rw [condDist_treeLaw_fst s m.val m.isLt.le t2 v (π2OfX x) A2 B2 hA2 hB2 hrect2 fSub]
        -- Show `A2 = A1.filter (fun x' => π2OfX x' = π2OfX x)`!
        have hA2_eq : ∀ x', x' ∈ A2 ↔ x' ∈ A1 ∧ π2OfX x' = π2OfX x := by
          intro x'; constructor
          · intro hx'2
            have hEq := (hrect2 x' xy0.2).mpr ⟨hx'2, hB2.choose_spec |> fun _ => ((hrect2 x xy0.2).mp hxy2).2⟩
            have hp : (treeProtocol T).prefix x' xy0.2 m.val m.isLt.le = v := congrArg Prod.fst hEq
            have ht1 : transcriptBefore s t1 (x', xy0.2) = π1 := by
              funext ⟨t, ht⟩
              have h1 := congrFun (congrArg Prod.snd hEq) ⟨t, lt_of_lt_of_le ht hle⟩
              have h2 := congrFun (congrArg Prod.snd ((hrect1 x xy0.2).mpr ⟨hx, ((hrect1 xy0.1 xy0.2).mp hxy0).2⟩)) ⟨t, ht⟩
              exact h1.trans h2
            exact ⟨((hrect1 x' xy0.2).mp (Prod.ext hp ht1)).1, congrArg Prod.snd hEq⟩
          · rintro ⟨hx'1, hπ'⟩
            have hp : (treeProtocol T).prefix x' xy0.2 m.val m.isLt.le = v :=
              congrArg Prod.fst ((hrect1 x' xy0.2).mpr ⟨hx'1, ((hrect1 xy0.1 xy0.2).mp hxy0).2⟩)
            exact ((hrect2 x' xy0.2).mp (Prod.ext hp hπ')).1
        have hpos_π : 0 < ((uniformOn A1 hA1).map fun x' => (fSub x', π2OfX x')).snd.pmf (π2OfX x) := by
          rw [probDist_map_snd]
          have hpos_x : 0 < (uniformOn A1 hA1).pmf x := by simp [uniformOn, hx]; exact hA1
          exact lt_of_lt_of_le hpos_x (probDist_map_pmf_ge (uniformOn A1 hA1) π2OfX x)
        apply probDist_eq_of_pmf'; intro val
        rw [condDist_pmf _ hpos_π, probDist_map_snd]
        simp only [ProbDist.map, uniformOn]
        have hden : (∑ x' : TreeInput T 0, if π2OfX x' = π2OfX x then (if x' ∈ A1 then (1 : ℝ) / (A1.card : ℝ) else 0) else 0) =
            (A2.card : ℝ) / (A1.card : ℝ) := by
          have h1 : ∀ x' : TreeInput T 0,
              (if π2OfX x' = π2OfX x then (if x' ∈ A1 then (1 : ℝ) / (A1.card : ℝ) else 0) else 0) =
              if x' ∈ A2 then (1 : ℝ) / (A1.card : ℝ) else 0 := by
            intro x'; by_cases h2 : x' ∈ A2
            · obtain ⟨h1, hπ⟩ := (hA2_eq x').mp h2; simp [h1, h2, hπ]
            · by_cases hπ : π2OfX x' = π2OfX x <;> by_cases h1 : x' ∈ A1
              · exact absurd ((hA2_eq x').mpr ⟨h1, hπ⟩) h2
              · simp [h1, h2, hπ]
              · simp [h1, h2, hπ]
              · simp [h1, h2, hπ]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hnum : (∑ x' : TreeInput T 0, if (fSub x', π2OfX x') = (val, π2OfX x) then
              (if x' ∈ A1 then (1 : ℝ) / (A1.card : ℝ) else 0) else 0) =
            ((A2.filter fun x' => fSub x' = val).card : ℝ) / (A1.card : ℝ) := by
          have h1 : ∀ x' : TreeInput T 0,
              (if (fSub x', π2OfX x') = (val, π2OfX x) then (if x' ∈ A1 then (1 : ℝ) / (A1.card : ℝ) else 0) else 0) =
              if x' ∈ A2.filter (fun x' => fSub x' = val) then (1 : ℝ) / (A1.card : ℝ) else 0 := by
            intro x'; simp only [Finset.mem_filter, Prod.mk.injEq, hA2_eq]
            by_cases h1 : fSub x' = val <;> by_cases h2 : π2OfX x' = π2OfX x <;> by_cases h3 : x' ∈ A1 <;> simp [h1, h2, h3]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hnum2 : (∑ x' : TreeInput T 0, if fSub x' = val then (if x' ∈ A2 then (1 : ℝ) / (A2.card : ℝ) else 0) else 0) =
            ((A2.filter fun x' => fSub x' = val).card : ℝ) / (A2.card : ℝ) := by
          have h1 : ∀ x' : TreeInput T 0,
              (if fSub x' = val then (if x' ∈ A2 then (1 : ℝ) / (A2.card : ℝ) else 0) else 0) =
              if x' ∈ A2.filter (fun x' => fSub x' = val) then (1 : ℝ) / (A2.card : ℝ) else 0 := by
            intro x'; simp only [Finset.mem_filter]
            by_cases h1 : fSub x' = val <;> by_cases h2 : x' ∈ A2 <;> simp [h1, h2]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        trans (((A2.filter fun x' => fSub x' = val).card : ℝ) / (A2.card : ℝ))
        · convert hnum2
        · rw [← div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hA1.card_pos.ne')]
          congr 1
          · convert hnum.symm
          · convert hden.symm
      · simp [uniformOn, hx]
    have hsub_eq : distExpect (uniformOn A1 hA1) (fun x =>
        ((childSubtreeNodes T 0 m v b).card : ℝ) -
        shannonEntropy (condDist ((treeLaw T).map fun xy =>
          (fSub xy.1, ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t2 xy))) (v, π2OfX x))) =
        ((childSubtreeNodes T 0 m v b).card : ℝ) - condEntropy ((uniformOn A1 hA1).map fun x => (fSub x, π2OfX x)) := by
      rw [distExpect_sub, distExpect_const, hH2]
    dsimp only
    rw [hsub_eq, hH1]
    have hle_ent := condEntropy_conditioning_le ((uniformOn A1 hA1).map fun x => (fSub x, (π2OfX x, ())))
    rw [probDist_map_map, probDist_map_map] at hle_ent
    have hunit : condEntropy ((uniformOn A1 hA1).map fun x => (fSub x, ())) =
        shannonEntropy ((uniformOn A1 hA1).map fSub) := by
      have hprod : ((uniformOn A1 hA1).map fun x => (fSub x, ())) =
          ((uniformOn A1 hA1).map fSub).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨val, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_punit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro x _; simp [Prod.mk.injEq]
      rw [hprod, condEntropy_prod]
    have heqv : condEntropy ((uniformOn A1 hA1).map fun x => (fSub x, (π2OfX x, ()))) =
        condEntropy ((uniformOn A1 hA1).map fun x => (fSub x, π2OfX x)) := by
      have h := condEntropy_map_equiv_snd ((uniformOn A1 hA1).map fun x => (fSub x, (π2OfX x, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at h; exact h.symm
    have hle' := (le_of_eq heqv.symm).trans (hle_ent.trans (le_of_eq hunit))
    linarith
  -- Compute both expectations under `P = (uniformOn A1).prod (uniformOn B1)`!
  have hq_eq : q = ((uniformOn B1 hB1).map fun y => y.labels u0).pmf true := by
    unfold q bitCondProb
    rw [← condDist_treeLaw_snd s m.val m.isLt.le t1 v π1 A1 B1 hA1 hB1 hrect1 (fun y => y.labels u0)]
    have hpos_m : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 m, g1 xy)).snd.pmf (v, π1) := by
      rw [probDist_map_snd]; exact hpos
    have hpos_y : 0 < ((treeLaw T).map fun xy => (xy.2.labels u0, g1 xy)).snd.pmf (v, π1) := by
      rw [probDist_map_snd]; exact hpos
    rw [condDist_pmf _ hpos_m, condDist_pmf _ hpos_y, probDist_map_snd, probDist_map_snd]
    congr 1; simp only [ProbDist.map]
    apply Finset.sum_congr rfl; intro xy _
    by_cases hEq : g1 xy = (v, π1)
    · have hp : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg Prod.fst hEq
      have hb : (treeProtocol T).transcript xy.1 xy.2 m = xy.2.labels u0 := by
        rw [treeProtocol_transcript_bob xy.1 xy.2 m hm, hp]
      simp [hEq, hb]
    · simp [hEq]
  have h1q_eq : 1 - q = ((uniformOn B1 hB1).map fun y => y.labels u0).pmf false := by
    have hsum := ((uniformOn B1 hB1).map fun y => y.labels u0).sum_one
    rw [Fintype.sum_bool] at hsum; linarith [hq_eq]
  have hexp_eval : ∀ (flip : Bool),
      distExpect P (fun xy =>
        subtreeDeficitX s m (xor ((treeProtocol T).transcript xy.1 xy.2 m) flip) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitX s m (xor ((treeProtocol T).transcript xy.1 xy.2 m) flip) t1 v π1) =
      q * Δ (xor true flip) + (1 - q) * Δ (xor false flip) := by
    intro flip
    rw [hP_prod]
    unfold distExpect
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y,
        ((uniformOn A1 hA1).prod (uniformOn B1 hB1)).pmf (x, y) *
          (subtreeDeficitX s m (xor ((treeProtocol T).transcript x y m) flip) t2 v (transcriptBefore s t2 (x, y)) -
           subtreeDeficitX s m (xor ((treeProtocol T).transcript x y m) flip) t1 v π1) =
        (uniformOn B1 hB1).pmf y * ((uniformOn A1 hA1).pmf x *
          (subtreeDeficitX s m (xor (y.labels u0) flip) t2 v (π2OfX x) -
           subtreeDeficitX s m (xor (y.labels u0) flip) t1 v π1)) := by
      intro x y
      simp only [ProbDist.prod]
      by_cases hx : x ∈ A1 <;> by_cases hy : y ∈ B1
      · have hEq := (hrect1 x y).mpr ⟨hx, hy⟩
        have hp : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg Prod.fst hEq
        have hb : (treeProtocol T).transcript x y m = y.labels u0 := by
          rw [treeProtocol_transcript_bob x y m hm, hp]
        have hπ : transcriptBefore s t2 (x, y) = π2OfX x :=
          hπ2_indep_y x hx y hy xy0.2 ((hrect1 xy0.1 xy0.2).mp hxy0).2
        rw [hb, hπ]; ring
      · simp [uniformOn, hx, hy]
      · simp [uniformOn, hx, hy]
      · simp [uniformOn, hx, hy]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hinner : ∀ y, ∑ x, (uniformOn B1 hB1).pmf y * ((uniformOn A1 hA1).pmf x *
        (subtreeDeficitX s m (xor (y.labels u0) flip) t2 v (π2OfX x) -
         subtreeDeficitX s m (xor (y.labels u0) flip) t1 v π1)) =
        (uniformOn B1 hB1).pmf y * Δ (xor (y.labels u0) flip) := by
      intro y; rw [← Finset.mul_sum]; rfl
    simp_rw [hinner]
    have hsplit_y : ∑ y, (uniformOn B1 hB1).pmf y * Δ (xor (y.labels u0) flip) =
        (∑ y, if y.labels u0 = true then (uniformOn B1 hB1).pmf y else 0) * Δ (xor true flip) +
        (∑ y, if y.labels u0 = false then (uniformOn B1 hB1).pmf y else 0) * Δ (xor false flip) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      cases y.labels u0 <;> simp
    rw [hsplit_y, h1q_eq, hq_eq]
    simp only [ProbDist.map]
    congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun y _ => by by_cases h : y.labels u0 = true <;> simp [h]
  have hLHS_eq : distExpect P (fun xy =>
      subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
      subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) =
      q * Δ true + (1 - q) * Δ false := by
    have := hexp_eval false; simpa using this
  have hRHS_eq : distExpect P (fun xy =>
      subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
      subtreeDeficitX s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) =
      q * Δ false + (1 - q) * Δ true := by
    have := hexp_eval true; simpa using this
  rw [hLHS_eq, hRHS_eq]
  have hq0 : 0 ≤ q := by rw [hq_eq]; exact ProbDist.nonneg _ _
  have hq1 : q ≤ 1 := by
    have hnn : 0 ≤ 1 - q := by rw [h1q_eq]; exact ProbDist.nonneg _ _
    linarith
  have hQ_le : Q ≤ 1 / 2 := by dsimp [Q]; rcases le_total q (1 - q) with h | h <;> simp [min_eq_left, min_eq_right, h] <;> linarith
  have h1Q : 0 < 1 - Q := by linarith
  refine ⟨by nlinarith [hΔ_nn true, hΔ_nn false], by nlinarith [hΔ_nn true, hΔ_nn false], ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h1Q]
  have hQ_le_q : Q ≤ q := min_le_left _ _
  have hQ_le_1q : Q ≤ 1 - q := min_le_right _ _
  have hq_le_1Q : q ≤ 1 - Q := by linarith
  have h1q_le_1Q : 1 - q ≤ 1 - Q := by linarith
  nlinarith [hΔ_nn true, hΔ_nn false]

/-- Symmetric single-step KL ratio for Bob's `subtreeDeficitY` on a Bob-only segment `[t1, t2)`
at Alice-owned level `m` (`m.val % 2 = 0`). -/
theorem subtreeDeficitY_step_ratio {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 0) {t1 t2 : ℕ} (hle : t1 ≤ t2)
    (hbob : ∀ t : Delivered mask, t1 ≤ t.val.val → t.val.val < t2 → s.schedule t = true)
    (v : Fin m.val → Bool) (π1 : DeliveredBefore mask t1 → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t1 xy)).pmf (v, π1)) :
    let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t1 xy)
    let P := condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)
    let q := bitCondProb s m t1 v π1
    let Q := min q (1 - q)
    0 ≤ distExpect P (fun xy =>
        subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) ∧
    0 ≤ distExpect P (fun xy =>
        subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) ∧
    (Q / (1 - Q)) * distExpect P (fun xy =>
        subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) ≤
      distExpect P (fun xy =>
        subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) := by
  intro g1 P q Q
  obtain ⟨A1, B1, hrect1⟩ := treeLaw_prefix_rect s m.val m.isLt.le t1 v π1
  have hex : ∃ xy0 : TreeInput T 0 × TreeInput T 1, g1 xy0 = (v, π1) := by
    by_contra hno; push_neg at hno
    have h0 : ((treeLaw T).map g1).pmf (v, π1) = 0 := by
      simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
    linarith
  obtain ⟨xy0, hxy0⟩ := hex
  have hA1 : A1.Nonempty := ⟨xy0.1, ((hrect1 xy0.1 xy0.2).mp hxy0).1⟩
  have hB1 : B1.Nonempty := ⟨xy0.2, ((hrect1 xy0.1 xy0.2).mp hxy0).2⟩
  have hP_prod : P = (uniformOn A1 hA1).prod (uniformOn B1 hB1) :=
    (uniform_prod_cond_rectangle g1 (v, π1) A1 B1 hrect1 hA1 hB1).2
  have hπ2_indep_x : ∀ y ∈ B1, ∀ x₁ ∈ A1, ∀ x₂ ∈ A1,
      transcriptBefore s t2 (x₁, y) = transcriptBefore s t2 (x₂, y) := by
    intro y hy x₁ hx₁ x₂ hx₂
    have hEq1 := (hrect1 x₁ y).mpr ⟨hx₁, hy⟩
    have hEq2 := (hrect1 x₂ y).mpr ⟨hx₂, hy⟩
    have hslot : ∀ (k : ℕ) (hk : k < t2) (t : Delivered mask), t.val.val = k →
        s.transcript x₁ y t = s.transcript x₂ y t := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk t htk
        by_cases hlt1 : k < t1
        · exact (congrFun (congrArg Prod.snd hEq1) ⟨t, by omega⟩).trans
            (congrFun (congrArg Prod.snd hEq2) ⟨t, by omega⟩).symm
        · have hsp : s.schedule t = true := hbob t (by omega) (by omega)
          rw [NoiselessStrategy.transcript, NoiselessStrategy.transcript]
          simp only [hsp, ↓reduceIte]
          congr 1; funext ⟨t', ht'⟩
          exact ih t'.val.val (by omega) (by omega) t' rfl
    funext ⟨t, ht⟩; exact hslot t.val.val ht t rfl
  let π2OfY : TreeInput T 1 → (DeliveredBefore mask t2 → Bool) := fun y => transcriptBefore s t2 (xy0.1, y)
  let u0 : TreeNode T 0 := ⟨⟨m, hm⟩, v⟩
  let Δ : Bool → ℝ := fun b =>
    distExpect (uniformOn B1 hB1) (fun y =>
      subtreeDeficitY s m b t2 v (π2OfY y) - subtreeDeficitY s m b t1 v π1)
  have hΔ_nn : ∀ b : Bool, 0 ≤ Δ b := by
    intro b
    unfold Δ subtreeDeficitY
    rw [distExpect_sub, distExpect_const]
    let fSub : TreeInput T 1 → (childSubtreeNodes T 1 m v b → Bool) := fun y u => y.labels u.1
    have hH1 : shannonEntropy (condDist ((treeLaw T).map fun xy => (fSub xy.2, g1 xy)) (v, π1)) =
        shannonEntropy ((uniformOn B1 hB1).map fSub) := by
      rw [condDist_treeLaw_snd s m.val m.isLt.le t1 v π1 A1 B1 hA1 hB1 hrect1 fSub]
    have hH2 : distExpect (uniformOn B1 hB1) (fun y =>
        shannonEntropy (condDist ((treeLaw T).map fun xy =>
          (fSub xy.2, ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t2 xy))) (v, π2OfY y))) =
        condEntropy ((uniformOn B1 hB1).map fun y => (fSub y, π2OfY y)) := by
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
      unfold distExpect
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : y ∈ B1
      · apply congrArg ((uniformOn B1 hB1).pmf y * ·); apply congrArg shannonEntropy
        obtain ⟨A2, B2, hrect2⟩ := treeLaw_prefix_rect s m.val m.isLt.le t2 v (π2OfY y)
        have hxy2 : ((treeProtocol T).prefix xy0.1 y m.val m.isLt.le, transcriptBefore s t2 (xy0.1, y)) = (v, π2OfY y) := by
          have h1 := (hrect1 xy0.1 y).mpr ⟨((hrect1 xy0.1 xy0.2).mp hxy0).1, hy⟩
          exact Prod.ext (Prod.mk.inj h1).1 rfl
        have hA2 : A2.Nonempty := ⟨xy0.1, ((hrect2 xy0.1 y).mp hxy2).1⟩
        have hB2 : B2.Nonempty := ⟨y, ((hrect2 xy0.1 y).mp hxy2).2⟩
        rw [condDist_treeLaw_snd s m.val m.isLt.le t2 v (π2OfY y) A2 B2 hA2 hB2 hrect2 fSub]
        have hB2_eq : ∀ y', y' ∈ B2 ↔ y' ∈ B1 ∧ π2OfY y' = π2OfY y := by
          intro y'; constructor
          · intro hy'2
            have hEq := (hrect2 xy0.1 y').mpr ⟨((hrect2 xy0.1 y).mp hxy2).1, hy'2⟩
            have hp : (treeProtocol T).prefix xy0.1 y' m.val m.isLt.le = v := congrArg Prod.fst hEq
            have ht1 : transcriptBefore s t1 (xy0.1, y') = π1 := by
              funext ⟨t, ht⟩
              have h1 := congrFun (congrArg Prod.snd hEq) ⟨t, lt_of_lt_of_le ht hle⟩
              have h2 := congrFun (congrArg Prod.snd ((hrect1 xy0.1 y).mpr ⟨((hrect1 xy0.1 xy0.2).mp hxy0).1, hy⟩)) ⟨t, ht⟩
              exact h1.trans h2
            exact ⟨((hrect1 xy0.1 y').mp (Prod.ext hp ht1)).2, congrArg Prod.snd hEq⟩
          · rintro ⟨hy'1, hπ'⟩
            have hp : (treeProtocol T).prefix xy0.1 y' m.val m.isLt.le = v :=
              congrArg Prod.fst ((hrect1 xy0.1 y').mpr ⟨((hrect1 xy0.1 xy0.2).mp hxy0).1, hy'1⟩)
            exact ((hrect2 xy0.1 y').mp (Prod.ext hp hπ')).2
        have hpos_π : 0 < ((uniformOn B1 hB1).map fun y' => (fSub y', π2OfY y')).snd.pmf (π2OfY y) := by
          rw [probDist_map_snd]
          have hpos_y : 0 < (uniformOn B1 hB1).pmf y := by simp [uniformOn, hy]; exact hB1
          exact lt_of_lt_of_le hpos_y (probDist_map_pmf_ge (uniformOn B1 hB1) π2OfY y)
        apply probDist_eq_of_pmf'; intro val
        rw [condDist_pmf _ hpos_π, probDist_map_snd]
        simp only [ProbDist.map, uniformOn]
        have hden : (∑ y' : TreeInput T 1, if π2OfY y' = π2OfY y then (if y' ∈ B1 then (1 : ℝ) / (B1.card : ℝ) else 0) else 0) =
            (B2.card : ℝ) / (B1.card : ℝ) := by
          have h1 : ∀ y' : TreeInput T 1,
              (if π2OfY y' = π2OfY y then (if y' ∈ B1 then (1 : ℝ) / (B1.card : ℝ) else 0) else 0) =
              if y' ∈ B2 then (1 : ℝ) / (B1.card : ℝ) else 0 := by
            intro y'; by_cases h2 : y' ∈ B2
            · obtain ⟨h1, hπ⟩ := (hB2_eq y').mp h2; simp [h1, h2, hπ]
            · by_cases hπ : π2OfY y' = π2OfY y <;> by_cases h1 : y' ∈ B1
              · exact absurd ((hB2_eq y').mpr ⟨h1, hπ⟩) h2
              · simp [h1, h2, hπ]
              · simp [h1, h2, hπ]
              · simp [h1, h2, hπ]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hnum : (∑ y' : TreeInput T 1, if (fSub y', π2OfY y') = (val, π2OfY y) then
              (if y' ∈ B1 then (1 : ℝ) / (B1.card : ℝ) else 0) else 0) =
            ((B2.filter fun y' => fSub y' = val).card : ℝ) / (B1.card : ℝ) := by
          have h1 : ∀ y' : TreeInput T 1,
              (if (fSub y', π2OfY y') = (val, π2OfY y) then (if y' ∈ B1 then (1 : ℝ) / (B1.card : ℝ) else 0) else 0) =
              if y' ∈ B2.filter (fun y' => fSub y' = val) then (1 : ℝ) / (B1.card : ℝ) else 0 := by
            intro y'; simp only [Finset.mem_filter, Prod.mk.injEq, hB2_eq]
            by_cases h1 : fSub y' = val <;> by_cases h2 : π2OfY y' = π2OfY y <;> by_cases h3 : y' ∈ B1 <;> simp [h1, h2, h3]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hnum2 : (∑ y' : TreeInput T 1, if fSub y' = val then (if y' ∈ B2 then (1 : ℝ) / (B2.card : ℝ) else 0) else 0) =
            ((B2.filter fun y' => fSub y' = val).card : ℝ) / (B2.card : ℝ) := by
          have h1 : ∀ y' : TreeInput T 1,
              (if fSub y' = val then (if y' ∈ B2 then (1 : ℝ) / (B2.card : ℝ) else 0) else 0) =
              if y' ∈ B2.filter (fun y' => fSub y' = val) then (1 : ℝ) / (B2.card : ℝ) else 0 := by
            intro y'; simp only [Finset.mem_filter]
            by_cases h1 : fSub y' = val <;> by_cases h2 : y' ∈ B2 <;> simp [h1, h2]
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        trans (((B2.filter fun y' => fSub y' = val).card : ℝ) / (B2.card : ℝ))
        · convert hnum2
        · rw [← div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hB1.card_pos.ne')]
          congr 1
          · convert hnum.symm
          · convert hden.symm
      · simp [uniformOn, hy]
    have hsub_eq : distExpect (uniformOn B1 hB1) (fun y =>
        ((childSubtreeNodes T 1 m v b).card : ℝ) -
        shannonEntropy (condDist ((treeLaw T).map fun xy =>
          (fSub xy.2, ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t2 xy))) (v, π2OfY y))) =
        ((childSubtreeNodes T 1 m v b).card : ℝ) - condEntropy ((uniformOn B1 hB1).map fun y => (fSub y, π2OfY y)) := by
      rw [distExpect_sub, distExpect_const, hH2]
    dsimp only
    rw [hsub_eq, hH1]
    have hle_ent := condEntropy_conditioning_le ((uniformOn B1 hB1).map fun y => (fSub y, (π2OfY y, ())))
    rw [probDist_map_map, probDist_map_map] at hle_ent
    have hunit : condEntropy ((uniformOn B1 hB1).map fun y => (fSub y, ())) =
        shannonEntropy ((uniformOn B1 hB1).map fSub) := by
      have hprod : ((uniformOn B1 hB1).map fun y => (fSub y, ())) =
          ((uniformOn B1 hB1).map fSub).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨val, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_punit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro y _; simp [Prod.mk.injEq]
      rw [hprod, condEntropy_prod]
    have heqv : condEntropy ((uniformOn B1 hB1).map fun y => (fSub y, (π2OfY y, ()))) =
        condEntropy ((uniformOn B1 hB1).map fun y => (fSub y, π2OfY y)) := by
      have h := condEntropy_map_equiv_snd ((uniformOn B1 hB1).map fun y => (fSub y, (π2OfY y, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at h; exact h.symm
    have hle' := (le_of_eq heqv.symm).trans (hle_ent.trans (le_of_eq hunit))
    linarith
  have hq_eq : q = ((uniformOn A1 hA1).map fun x => x.labels u0).pmf true := by
    unfold q bitCondProb
    rw [← condDist_treeLaw_fst s m.val m.isLt.le t1 v π1 A1 B1 hA1 hB1 hrect1 (fun x => x.labels u0)]
    have hpos_m : 0 < ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2 m, g1 xy)).snd.pmf (v, π1) := by
      rw [probDist_map_snd]; exact hpos
    have hpos_x : 0 < ((treeLaw T).map fun xy => (xy.1.labels u0, g1 xy)).snd.pmf (v, π1) := by
      rw [probDist_map_snd]; exact hpos
    rw [condDist_pmf _ hpos_m, condDist_pmf _ hpos_x, probDist_map_snd, probDist_map_snd]
    congr 1; simp only [ProbDist.map]
    apply Finset.sum_congr rfl; intro xy _
    by_cases hEq : g1 xy = (v, π1)
    · have hp : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg Prod.fst hEq
      have hb : (treeProtocol T).transcript xy.1 xy.2 m = xy.1.labels u0 := by
        rw [treeProtocol_transcript_alice xy.1 xy.2 m hm, hp]
      simp [hEq, hb]
    · simp [hEq]
  have h1q_eq : 1 - q = ((uniformOn A1 hA1).map fun x => x.labels u0).pmf false := by
    have hsum := ((uniformOn A1 hA1).map fun x => x.labels u0).sum_one
    rw [Fintype.sum_bool] at hsum; linarith [hq_eq]
  have hexp_eval : ∀ (flip : Bool),
      distExpect P (fun xy =>
        subtreeDeficitY s m (xor ((treeProtocol T).transcript xy.1 xy.2 m) flip) t2 v (transcriptBefore s t2 xy) -
        subtreeDeficitY s m (xor ((treeProtocol T).transcript xy.1 xy.2 m) flip) t1 v π1) =
      q * Δ (xor true flip) + (1 - q) * Δ (xor false flip) := by
    intro flip
    rw [hP_prod]
    unfold distExpect
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y,
        ((uniformOn A1 hA1).prod (uniformOn B1 hB1)).pmf (x, y) *
          (subtreeDeficitY s m (xor ((treeProtocol T).transcript x y m) flip) t2 v (transcriptBefore s t2 (x, y)) -
           subtreeDeficitY s m (xor ((treeProtocol T).transcript x y m) flip) t1 v π1) =
        (uniformOn A1 hA1).pmf x * ((uniformOn B1 hB1).pmf y *
          (subtreeDeficitY s m (xor (x.labels u0) flip) t2 v (π2OfY y) -
           subtreeDeficitY s m (xor (x.labels u0) flip) t1 v π1)) := by
      intro x y
      simp only [ProbDist.prod]
      by_cases hx : x ∈ A1 <;> by_cases hy : y ∈ B1
      · have hEq := (hrect1 x y).mpr ⟨hx, hy⟩
        have hp : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg Prod.fst hEq
        have hb : (treeProtocol T).transcript x y m = x.labels u0 := by
          rw [treeProtocol_transcript_alice x y m hm, hp]
        have hπ : transcriptBefore s t2 (x, y) = π2OfY y :=
          hπ2_indep_x y hy x hx xy0.1 ((hrect1 xy0.1 xy0.2).mp hxy0).1
        rw [hb, hπ]; ring
      · simp [uniformOn, hx, hy]
      · simp [uniformOn, hx, hy]
      · simp [uniformOn, hx, hy]
    simp_rw [hterm]
    have hinner : ∀ x, ∑ y, (uniformOn A1 hA1).pmf x * ((uniformOn B1 hB1).pmf y *
        (subtreeDeficitY s m (xor (x.labels u0) flip) t2 v (π2OfY y) -
         subtreeDeficitY s m (xor (x.labels u0) flip) t1 v π1)) =
        (uniformOn A1 hA1).pmf x * Δ (xor (x.labels u0) flip) := by
      intro x; rw [← Finset.mul_sum]; rfl
    simp_rw [hinner]
    have hsplit_x : ∑ x, (uniformOn A1 hA1).pmf x * Δ (xor (x.labels u0) flip) =
        (∑ x, if x.labels u0 = true then (uniformOn A1 hA1).pmf x else 0) * Δ (xor true flip) +
        (∑ x, if x.labels u0 = false then (uniformOn A1 hA1).pmf x else 0) * Δ (xor false flip) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      cases x.labels u0 <;> simp
    rw [hsplit_x, h1q_eq, hq_eq]
    simp only [ProbDist.map]
    congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun x _ => by by_cases h : x.labels u0 = true <;> simp [h]
  have hLHS_eq : distExpect P (fun xy =>
      subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t2 v (transcriptBefore s t2 xy) -
      subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t1 v π1) =
      q * Δ true + (1 - q) * Δ false := by
    have := hexp_eval false; simpa using this
  have hRHS_eq : distExpect P (fun xy =>
      subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t2 v (transcriptBefore s t2 xy) -
      subtreeDeficitY s m (!((treeProtocol T).transcript xy.1 xy.2 m)) t1 v π1) =
      q * Δ false + (1 - q) * Δ true := by
    have := hexp_eval true; simpa using this
  rw [hLHS_eq, hRHS_eq]
  have hq0 : 0 ≤ q := by rw [hq_eq]; exact ProbDist.nonneg _ _
  have hq1 : q ≤ 1 := by
    have hnn : 0 ≤ 1 - q := by rw [h1q_eq]; exact ProbDist.nonneg _ _
    linarith
  have hQ_le : Q ≤ 1 / 2 := by dsimp [Q]; rcases le_total q (1 - q) with h | h <;> simp [min_eq_left, min_eq_right, h] <;> linarith
  have h1Q : 0 < 1 - Q := by linarith
  refine ⟨by nlinarith [hΔ_nn true, hΔ_nn false], by nlinarith [hΔ_nn true, hΔ_nn false], ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ h1Q]
  have hQ_le_q : Q ≤ q := min_le_left _ _
  have hQ_le_1q : Q ≤ 1 - q := min_le_right _ _
  have hq_le_1Q : q ≤ 1 - Q := by linarith
  have h1q_le_1Q : 1 - q ≤ 1 - Q := by linarith
  nlinarith [hΔ_nn true, hΔ_nn false]

/-! #### Part 4: Step 4a (Subtree deficit ≥ sum of entropy drops) and Step 4b (Optional Stopping) -/

/-- Helper: if `f : α → β` is a map on a finite type `α` and every fiber `{a | f a = b}` has
cardinality `≤ K` (with `K ≥ 1`), then `shannonEntropy P ≤ shannonEntropy (P.map f) + log2 K`. -/
theorem shannonEntropy_le_map_add_log2_fiber {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (P : ProbDist α) (f : α → β) (K : ℕ) (hK : 1 ≤ K)
    (hfiber : ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card ≤ K) :
    shannonEntropy P ≤ shannonEntropy (P.map f) + Real.logb 2 (K : ℝ) := by
  -- Use `H(X) = H(f(X)) + H(X | f(X))` and `H(X | f(X) = b) ≤ log2(|fiber b|) ≤ log2 K`!
  let J : ProbDist (α × β) := P.map fun a => (a, f a)
  have hJ_fst : J.fst = P := by
    apply probDist_eq_of_pmf'; intro a
    simp only [ProbDist.fst, J, ProbDist.map]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; apply Finset.sum_eq_zero; intro b _; rw [if_neg (fun h => hne (Prod.mk.inj h).1)]
    · simp
  have hJ_snd : J.snd = P.map f := probDist_map_snd P id f
  have hH_J : shannonEntropy J = shannonEntropy P := by
    apply le_antisymm
    · have h1 := condEntropy_det_zero P f
      have h2 : condEntropy (P.map fun a => (f a, a)) = shannonEntropy (P.map fun a => (f a, a)) - shannonEntropy P := by
        unfold condEntropy
        have hs : (P.map fun a => (f a, a)).snd = P := by
          rw [probDist_map_snd]; exact probDist_map_id P
        rw [hs]
      have hswap : shannonEntropy J = shannonEntropy (P.map fun a => (f a, a)) := by
        have h := Bridge.shannonEntropy_map_equiv (Equiv.prodComm α β) J
        rw [probDist_map_map] at h
        exact h.symm
      linarith
    · rw [← hJ_fst]
      have hfst : J.fst = J.map Prod.fst := by
        rw [← probDist_map_fst J Prod.fst Prod.snd]; congr 1; exact (probDist_map_id J).symm
      rw [hfst]; exact Bridge.shannonEntropy_map_le Prod.fst J
  have hchain : shannonEntropy P = shannonEntropy (P.map f) + condEntropy J := by
    unfold condEntropy; rw [hH_J, hJ_snd]; ring
  rw [hchain]
  gcongr
  rw [condEntropy_eq_expect, hJ_snd]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpoint : ∀ b : β, 0 < J.snd.pmf b → shannonEntropy (condDist J b) ≤ Real.logb 2 (K : ℝ) := by
    intro b hbpos
    -- `condDist J b` is supported on `S_b := {a | f a = b}`!
    set S := Finset.univ.filter fun a : α => f a = b
    have hsupp : ∀ a : α, a ∉ S → (condDist J b).pmf a = 0 := by
      intro a ha
      rw [condDist_pmf J hbpos]
      have hne : f a ≠ b := by simpa [S] using ha
      have hJ0 : J.pmf (a, b) = 0 := by
        simp only [J, ProbDist.map]; apply Finset.sum_eq_zero; intro a' _
        by_cases h1 : a' = a
        · subst h1; simp [hne]
        · simp [h1]
      simp [hJ0]
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := (condDist J b).sum_one
      have h0 : ∑ a : α, (condDist J b).pmf a = 0 :=
        Finset.sum_eq_zero fun a _ => hsupp a (by simp [hempty])
      linarith
    -- Restrict `condDist J b` to `S` and apply `shannonEntropy_le_log2_card`!
    let Q : ProbDist S :=
      { pmf := fun a => (condDist J b).pmf a.1
        nonneg := fun a => ProbDist.nonneg _ _
        sum_one := by
          have h1 := (condDist J b).sum_one
          rw [← h1, Finset.univ_eq_attach]
          have hsum_S : ∑ a ∈ S, (condDist J b).pmf a = ∑ a : α, (condDist J b).pmf a := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            intro a _ ha; exact hsupp a ha
          rw [← hsum_S, ← Finset.sum_attach S] }
    have hHQ : shannonEntropy (condDist J b) = shannonEntropy Q := by
      unfold shannonEntropy
      have hsub : ∑ a ∈ S, negPLogP ((condDist J b).pmf a) = ∑ a : α, negPLogP ((condDist J b).pmf a) :=
        Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by simp [negPLogP, hsupp a ha])
      rw [← hsub, ← Finset.sum_attach S]; rfl
    rw [hHQ]
    have hle_card : shannonEntropy Q ≤ Real.logb 2 (S.card : ℝ) := by
      haveI : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
      have h := Bridge.shannonEntropy_le_log2_card Q
      rw [log2, ← Real.logb, Fintype.card_coe] at h; exact h
    refine hle_card.trans ?_
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr (hfiber b))
  calc distExpect (P.map f) (fun b => shannonEntropy (condDist J b))
      ≤ distExpect (P.map f) (fun _ => Real.logb 2 (K : ℝ)) := by
        unfold distExpect
        apply Finset.sum_le_sum; intro b _
        by_cases h0 : (P.map f).pmf b = 0
        · simp [h0]
        · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
          apply hpoint b
          rw [hJ_snd]; exact lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm h0)
    _ = Real.logb 2 (K : ℝ) := distExpect_const _ _

/-- Helper: `logb 2 (2 ^ n) = n`. -/
private theorem logb_two_pow_nat (n : ℕ) : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private def reconGoX {T : ℕ} (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (w : {k : Fin T // k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0)} → Bool)
    (y : TreeInput T 1) : (n : ℕ) → n ≤ T → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, hn =>
    let prev := reconGoX m v b w y n (Nat.le_of_succ_le hn)
    let bit :=
      if hlt : n < m.val then v ⟨n, hlt⟩
      else if _heq : n = m.val then b
      else if hev : n % 2 = 0 then w ⟨⟨n, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; exact hev⟩⟩
      else y.labels ⟨⟨⟨n, hn⟩, by dsimp; omega⟩, prev⟩
    Fin.snoc prev bit

private def reconGoY {T : ℕ} (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (w : {k : Fin T // k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1)} → Bool)
    (x : TreeInput T 0) : (n : ℕ) → n ≤ T → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, hn =>
    let prev := reconGoY m v b w x n (Nat.le_of_succ_le hn)
    let bit :=
      if hlt : n < m.val then v ⟨n, hlt⟩
      else if _heq : n = m.val then b
      else if hev : n % 2 = 0 then x.labels ⟨⟨⟨n, hn⟩, hev⟩, prev⟩
      else w ⟨⟨n, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
    Fin.snoc prev bit

/-- **Step 4a (Alice's side):** For Bob's move `m` (`m.val % 2 = 1`), any time `t`, and any `(v, b, π)`
with positive probability, Alice's subtree deficit `D_b^X(v, π)` is at least the sum over all even
`k > m` of `1 - E[H_k(t) | V_{m-1} = v, B_m = b, Π_{<t} = π]`. -/
theorem subtreeDeficitX_ge_sum_entropy_drop {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 1) (t : ℕ)
    (v : Fin m.val → Bool) (b : Bool) (π : DeliveredBefore mask t → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t xy)).pmf ((v, b), π)) :
    let g := fun xy : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t xy)
    let P := condDist ((treeLaw T).map fun xy => (xy, g xy)) ((v, b), π)
    ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
      (1 - distExpect P (fun xy =>
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy))) ≤
    subtreeDeficitX s m b t v π := by
  intro g P
  have hex : ∃ xy0 : TreeInput T 0 × TreeInput T 1, g xy0 = ((v, b), π) := by
    by_contra hno; push_neg at hno
    have h0 : ((treeLaw T).map g).pmf ((v, b), π) = 0 := by
      simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
    linarith
  obtain ⟨xy0, hxy0⟩ := hex
  obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m.val m.isLt.le t v π
  have hxy0_vπ : ((treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le, transcriptBefore s t xy0) = (v, π) :=
    Prod.ext (Prod.mk.inj (Prod.mk.inj hxy0).1).1 (Prod.mk.inj hxy0).2
  have hA : A.Nonempty := ⟨xy0.1, ((hrect xy0.1 xy0.2).mp hxy0_vπ).1⟩
  have hB : B.Nonempty := ⟨xy0.2, ((hrect xy0.1 xy0.2).mp hxy0_vπ).2⟩
  let u_m : TreeNode T 1 := ⟨⟨m, hm⟩, v⟩
  let B' : Finset (TreeInput T 1) := B.filter fun y => y.labels u_m = b
  have hrect' : ∀ x y, g (x, y) = ((v, b), π) ↔ x ∈ A ∧ y ∈ B' := by
    intro x y; constructor
    · intro h
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := (Prod.mk.inj (Prod.mk.inj h).1).1
      have hbm : (treeProtocol T).transcript x y m = b := (Prod.mk.inj (Prod.mk.inj h).1).2
      have hπ : transcriptBefore s t (x, y) = π := (Prod.mk.inj h).2
      obtain ⟨hx, hy⟩ := (hrect x y).mp (Prod.ext hv hπ)
      have hstep : (treeProtocol T).transcript x y m = y.labels u_m := by
        rw [treeProtocol_transcript_bob x y m hm, hv]
      exact ⟨hx, Finset.mem_filter.mpr ⟨hy, hstep.symm.trans hbm⟩⟩
    · rintro ⟨hx, hy'⟩
      obtain ⟨hy, hby⟩ := Finset.mem_filter.mp hy'
      have hvπ := (hrect x y).mpr ⟨hx, hy⟩
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := (Prod.mk.inj hvπ).1
      have hπ : transcriptBefore s t (x, y) = π := (Prod.mk.inj hvπ).2
      have hstep : (treeProtocol T).transcript x y m = y.labels u_m := by
        rw [treeProtocol_transcript_bob x y m hm, hv]
      exact Prod.ext (Prod.ext hv (hstep.trans hby)) hπ
  have hB' : B'.Nonempty := ⟨xy0.2, ((hrect' xy0.1 xy0.2).mp hxy0).2⟩
  have hP_prod : P = (uniformOn A hA).prod (uniformOn B' hB') :=
    (uniform_prod_cond_rectangle g ((v, b), π) A B' hrect' hA hB').2
  -- Define `E_m := {k : Fin T // m.val < k.val ∧ k.val % 2 = 0}` and `Sub := childSubtreeNodes T 0 m v b`.
  let E_m := Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0)
  let Sub := childSubtreeNodes T 0 m v b
  -- Lift `gSub : Sub → Bool` to a `TreeInput T 0` using `gSub` on `Sub` and `xy0.1.labels` outside `Sub`!
  let liftX (gSub : Sub → Bool) : TreeInput T 0 :=
    (treeLabelsEquiv T 0).symm fun u => if hu : u ∈ Sub then gSub ⟨u, hu⟩ else xy0.1.labels u
  -- For any `x ∈ A` and `y ∈ B'`, `liftX (restrict x)` produces the EXACT SAME transcript as `x`!
  have hlift_tr : ∀ x ∈ A, ∀ y ∈ B',
      (treeProtocol T).transcript (liftX (fun u : Sub => x.labels u.1)) y = (treeProtocol T).transcript x y := by
    intro x hx y hy
    have hEq := (hrect' x y).mpr ⟨hx, hy⟩
    have hv_eq : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq
    have hbm_eq : (treeProtocol T).transcript x y m = b := congrArg (fun q => q.1.2) hEq
    -- Strong induction on `k < T`!
    have hgen : ∀ (k : ℕ) (hk : k ≤ T),
        (treeProtocol T).prefix (liftX (fun u : Sub => x.labels u.1)) y k hk =
        (treeProtocol T).prefix x y k hk := by
      intro k; induction k with
      | zero => intro _; funext j; exact Fin.elim0 j
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_succ_le hk)
        funext j
        by_cases hlt : j.val < k
        · have h1 := (treeProtocol T).prefix_castLE (liftX fun u : Sub => x.labels u.1) y (Nat.le_succ k) hk ⟨j.val, hlt⟩
          have h2 := (treeProtocol T).prefix_castLE x y (Nat.le_succ k) hk ⟨j.val, hlt⟩
          have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
          rw [hj] at h1 h2; rw [h1, h2, hprev]
        · have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
          rw [hj]; simp only [AlternatingProtocol.prefix, Fin.lastCases_last]; rw [hprev]
          by_cases hkev : k % 2 = 0
          · simp only [treeProtocol, hkev, ↓reduceIte, ↓reduceDIte]
            let u : TreeNode T 0 := ⟨⟨⟨k, hk⟩, hkev⟩, (treeProtocol T).prefix x y k (Nat.le_of_succ_le hk)⟩
            have hfl : (liftX fun u : Sub => x.labels u.1).labels u =
                if hu : u ∈ Sub then x.labels u else xy0.1.labels u := by
              have h := (treeLabelsEquiv T 0).apply_symm_apply (fun u => if hu : u ∈ Sub then x.labels u else xy0.1.labels u)
              exact congrFun h u
            change (liftX fun u : Sub => x.labels u.1).labels u = x.labels u
            rw [hfl]
            by_cases hu : u ∈ Sub
            · simp [hu]
            · -- `u ∉ Sub` means `k ≤ m.val`, and since `m.val % 2 = 1` and `k % 2 = 0`, `k < m.val`!
              -- On depth `< m.val`, both `x` and `xy0.1` produce prefix `v`, so they agree at `u`!
              have hklt : k < m.val := by
                by_contra hge
                have hgt : m.val < k := by omega
                apply hu
                simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hgt, ?_, ?_⟩
                · have h1 := (treeProtocol T).prefix_castLE x y (Nat.le_of_succ_le hk) le_rfl ⟨m.val, hgt⟩
                  exact h1.symm.trans hbm_eq
                · intro i
                  have h1 := (treeProtocol T).prefix_castLE x y (Nat.le_of_succ_le hk) le_rfl (Fin.castLE hgt.le i)
                  have h2 := (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl i
                  exact h1.symm.trans (h2.trans (congrFun hv_eq i))
              -- `x` and `xy0.1` both satisfy `prefix m = v`, so at `u` (which is on `v`), `x.labels u = v ⟨k, hklt⟩ = xy0.1.labels u`!
              have hxv : x.labels u = v ⟨k, hklt⟩ := by
                have h1 := (treeProtocol T).prefix_castLE x y (show k + 1 ≤ m.val by omega) m.isLt.le (Fin.last k)
                rw [hv_eq] at h1
                have h2 : (treeProtocol T).prefix x y (k + 1) hk (Fin.last k) = x.labels u := by
                  simp only [AlternatingProtocol.prefix, Fin.lastCases_last, treeProtocol, hkev, ↓reduceIte, ↓reduceDIte]; rfl
                exact h2.symm.trans h1.symm
              have hxy0_v : xy0.1.labels u = v ⟨k, hklt⟩ := by
                have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le = v := (Prod.mk.inj (Prod.mk.inj hxy0).1).1
                have hpref_k : (treeProtocol T).prefix xy0.1 xy0.2 k (Nat.le_of_succ_le hk) =
                    (treeProtocol T).prefix x y k (Nat.le_of_succ_le hk) := by
                  funext i
                  have h1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (show k ≤ m.val by omega) m.isLt.le i
                  have h2 := (treeProtocol T).prefix_castLE x y (show k ≤ m.val by omega) m.isLt.le i
                  rw [hv0] at h1; rw [hv_eq] at h2; exact h1.symm.trans h2
                have h1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (show k + 1 ≤ m.val by omega) m.isLt.le (Fin.last k)
                rw [hv0] at h1
                have h2 : (treeProtocol T).prefix xy0.1 xy0.2 (k + 1) hk (Fin.last k) = xy0.1.labels u := by
                  rw [((treeProtocol T).prefix_castLE xy0.1 xy0.2 hk le_rfl (Fin.last k)).symm]
                  change (treeProtocol T).transcript xy0.1 xy0.2 ⟨k, hk⟩ = xy0.1.labels u
                  rw [treeProtocol_transcript_alice xy0.1 xy0.2 ⟨k, hk⟩ hkev, hpref_k]
                exact h2.symm.trans h1.symm
              simp [hu, hxv, hxy0_v]
          · simp [treeProtocol, hkev]
    exact hgen T le_rfl
  -- Now for EVERY fixed `y ∈ B'`, bound `subtreeDeficitX` by `|E_m| - H(P_{E_m} | X ~ A, Y = y)`!
  have hfor_y : ∀ y ∈ B',
      (E_m.card : ℝ) - shannonEntropy ((uniformOn A hA).map fun x =>
        fun k : E_m => (treeProtocol T).transcript x y k.1) ≤
      subtreeDeficitX s m b t v π := by
    intro y hy
    have hSub_dist := condDist_treeLaw_fst s m.val m.isLt.le t v π A B hA hB hrect (fun x (u : Sub) => x.labels u.1)
    unfold subtreeDeficitX; dsimp only
    set Q := (uniformOn A hA).map (fun x => fun u : Sub => x.labels u.1)
    have hHSub : shannonEntropy (condDist ((treeLaw T).map fun xy =>
        ((fun u : Sub => xy.1.labels u.1),
         ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π)) =
        shannonEntropy Q :=
      shannonEntropy_congr_fintype _ _ (fun g => congrArg (fun d => d.pmf g) hSub_dist)
    rw [hHSub]
    let f_y : (Sub → Bool) → (E_m → Bool) := fun gSub k => (treeProtocol T).transcript (liftX gSub) y k.1
    have hmap_eq : Q.map f_y = (uniformOn A hA).map (fun x => fun k : E_m => (treeProtocol T).transcript x y k.1) := by
      rw [probDist_map_map]
      apply probDist_eq_of_pmf'; intro w
      simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ A
      · have htr := hlift_tr x hx y hy
        simp [f_y, htr]
      · simp [uniformOn, hx]
    -- Every fiber `{gSub : Sub → Bool | f_y gSub = w}` has size `≤ 2^(Sub.card - E_m.card)`!
    have hE_le_Sub : E_m.card ≤ Sub.card := by
      exact Finset.card_le_card_of_injOn
        (fun k => if hk : k.val % 2 = 0 then pathNode ((treeProtocol T).transcript xy0.1 y) ⟨k, hk⟩
          else ⟨⟨⟨0, by omega⟩, by simp⟩, Fin.elim0⟩)
        (fun k hk => by
          have hev : k.val % 2 = 0 := (Finset.mem_filter.mp hk).2.2
          simp only [hev, ↓reduceDIte]
          have hkm : m.val < k.val := (Finset.mem_filter.mp hk).2.1
          have hEq0 := (hrect' xy0.1 y).mpr ⟨((hrect' xy0.1 xy0.2).mp hxy0).1, hy⟩
          have hv0 : (treeProtocol T).prefix xy0.1 y m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq0
          have hb0 : (treeProtocol T).transcript xy0.1 y m = b := congrArg (fun q => q.1.2) hEq0
          change pathNode ((treeProtocol T).transcript xy0.1 y) ⟨k, hev⟩ ∈ childSubtreeNodes T 0 m v b
          rw [childSubtreeNodes, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hkm, by simpa [pathNode, earlierBits] using hb0, fun i => by
            rw [← hv0]; exact (treeProtocol T).prefix_castLE xy0.1 y m.isLt.le le_rfl i⟩)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have hev1 : k₁.val % 2 = 0 := (Finset.mem_filter.mp hk₁).2.2
          have hev2 : k₂.val % 2 = 0 := (Finset.mem_filter.mp hk₂).2.2
          simp only [hev1, hev2, ↓reduceDIte] at heq
          have := congrArg (fun u : TreeNode T 0 => u.1.1) heq
          exact this)
    have hfiber : ∀ w : E_m → Bool,
        (Finset.univ.filter fun gSub : Sub → Bool => f_y gSub = w).card ≤ 2 ^ (Sub.card - E_m.card) := by
      intro w
      -- If the fiber is empty, card = 0 ≤ 2^(...). Otherwise pick `g0` in the fiber!
      by_cases hne : (Finset.univ.filter fun gSub : Sub → Bool => f_y gSub = w).Nonempty
      · obtain ⟨g0, hg0⟩ := hne
        have hfw0 : f_y g0 = w := (Finset.mem_filter.mp hg0).2
        let p0 := (treeProtocol T).transcript (liftX g0) y
        -- Every `gSub` in the fiber gives the EXACT SAME full transcript `p0`!
        have hsame_p : ∀ gSub : Sub → Bool, f_y gSub = w →
            (treeProtocol T).transcript (liftX gSub) y = p0 := by
          intro gSub hfw
          have hgen : ∀ (k : ℕ) (hk : k ≤ T),
              (treeProtocol T).prefix (liftX gSub) y k hk =
              (treeProtocol T).prefix (liftX g0) y k hk := by
            intro k; induction k with
            | zero => intro _; funext j; exact Fin.elim0 j
            | succ k ihk =>
              intro hk
              have hprev := ihk (Nat.le_of_succ_le hk)
              funext j
              by_cases hlt : j.val < k
              · have h1 := (treeProtocol T).prefix_castLE (liftX gSub) y (Nat.le_succ k) hk ⟨j.val, hlt⟩
                have h2 := (treeProtocol T).prefix_castLE (liftX g0) y (Nat.le_succ k) hk ⟨j.val, hlt⟩
                have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
                rw [hj] at h1 h2; rw [h1, h2, hprev]
              · have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                rw [hj]
                by_cases hkev : k % 2 = 0
                · by_cases hkm : m.val < k
                  · -- `⟨k, hk⟩ ∈ E_m`, so both equal `w ⟨⟨k, hk⟩, _⟩`!
                    have hmem : (⟨k, hk⟩ : Fin T) ∈ E_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm, hkev⟩
                    have h1 := congrFun hfw ⟨⟨k, hk⟩, hmem⟩
                    have h2 := congrFun hfw0 ⟨⟨k, hk⟩, hmem⟩
                    have hc1 := (treeProtocol T).prefix_castLE (liftX gSub) y hk le_rfl (Fin.last k)
                    have hc2 := (treeProtocol T).prefix_castLE (liftX g0) y hk le_rfl (Fin.last k)
                    exact hc1.symm.trans (h1.trans (h2.symm.trans hc2))
                  · -- `k ≤ m.val`, so the node is NOT in `Sub`, hence `liftX gSub` and `liftX g0` both return `xy0.1.labels`!
                    have hc1 := (treeProtocol T).prefix_castLE (liftX gSub) y hk le_rfl (Fin.last k)
                    have hc2 := (treeProtocol T).prefix_castLE (liftX g0) y hk le_rfl (Fin.last k)
                    rw [← hc1, ← hc2]
                    change (treeProtocol T).transcript (liftX gSub) y ⟨k, hk⟩ = (treeProtocol T).transcript (liftX g0) y ⟨k, hk⟩
                    rw [treeProtocol_transcript_alice (liftX gSub) y ⟨k, hk⟩ hkev,
                      treeProtocol_transcript_alice (liftX g0) y ⟨k, hk⟩ hkev, hprev]
                    let u : TreeNode T 0 := ⟨⟨⟨k, hk⟩, hkev⟩, (treeProtocol T).prefix (liftX g0) y k (Nat.le_of_succ_le hk)⟩
                    have hnot : u ∉ Sub := by
                      simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                      intro hgt; dsimp [u] at hgt; omega
                    change (treeLabelsEquiv T 0 (liftX gSub)) u = (treeLabelsEquiv T 0 (liftX g0)) u
                    simp [liftX, hnot]
                · -- Odd `k`: Bob speaks, depends only on `y` and `prev`!
                  have hkodd : k % 2 = 1 := by omega
                  have hc1 := (treeProtocol T).prefix_castLE (liftX gSub) y hk le_rfl (Fin.last k)
                  have hc2 := (treeProtocol T).prefix_castLE (liftX g0) y hk le_rfl (Fin.last k)
                  rw [← hc1, ← hc2]
                  change (treeProtocol T).transcript (liftX gSub) y ⟨k, hk⟩ = (treeProtocol T).transcript (liftX g0) y ⟨k, hk⟩
                  rw [treeProtocol_transcript_bob (liftX gSub) y ⟨k, hk⟩ hkodd,
                    treeProtocol_transcript_bob (liftX g0) y ⟨k, hk⟩ hkodd, hprev]
          exact hgen T le_rfl
        -- Therefore every `gSub` in the fiber is fixed on the `E_m.card` path nodes `PSet ⊆ Sub`!
        let PSet : Finset Sub :=
          E_m.attach.image fun k =>
            ⟨pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩, by
              have hkm : m.val < k.1.val := (Finset.mem_filter.mp k.2).2.1
              -- `p0` agrees with `v` on `< m` and `b` at `m`!
              have hp0_pref : ∀ (n : ℕ) (hn : n ≤ m.val + 1),
                  (treeProtocol T).prefix (liftX g0) y n (hn.trans m.isLt) =
                  (treeProtocol T).prefix xy0.1 y n (hn.trans m.isLt) := by
                intro n; induction n with
                | zero => intro _; funext j; exact Fin.elim0 j
                | succ n ihn =>
                  intro hn
                  have hprev := ihn (Nat.le_of_succ_le hn)
                  funext j
                  by_cases hlt : j.val < n
                  · have h1 := (treeProtocol T).prefix_castLE (liftX g0) y (Nat.le_succ n) (hn.trans m.isLt) ⟨j.val, hlt⟩
                    have h2 := (treeProtocol T).prefix_castLE xy0.1 y (Nat.le_succ n) (hn.trans m.isLt) ⟨j.val, hlt⟩
                    have hj : (⟨j.val, hlt⟩ : Fin n).castLE (Nat.le_succ n) = j := Fin.ext rfl
                    rw [hj] at h1 h2; rw [h1, h2, hprev]
                  · have hj : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
                    rw [hj]
                    have hc1 := (treeProtocol T).prefix_castLE (liftX g0) y (hn.trans m.isLt) le_rfl (Fin.last n)
                    have hc2 := (treeProtocol T).prefix_castLE xy0.1 y (hn.trans m.isLt) le_rfl (Fin.last n)
                    rw [← hc1, ← hc2]
                    change (treeProtocol T).transcript (liftX g0) y ⟨n, by omega⟩ = (treeProtocol T).transcript xy0.1 y ⟨n, by omega⟩
                    by_cases hnev : n % 2 = 0
                    · rw [treeProtocol_transcript_alice (liftX g0) y ⟨n, by omega⟩ hnev,
                        treeProtocol_transcript_alice xy0.1 y ⟨n, by omega⟩ hnev, hprev]
                      let u : TreeNode T 0 := ⟨⟨⟨n, by omega⟩, hnev⟩, (treeProtocol T).prefix xy0.1 y n (Nat.le_of_succ_le hn |>.trans m.isLt)⟩
                      have hnot : u ∉ Sub := by
                        simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                        intro hgt; dsimp [u] at hgt; omega
                      change (treeLabelsEquiv T 0 (liftX g0)) u = xy0.1.labels u
                      simp [liftX, hnot]
                    · have hnodd : n % 2 = 1 := by omega
                      rw [treeProtocol_transcript_bob (liftX g0) y ⟨n, by omega⟩ hnodd,
                        treeProtocol_transcript_bob xy0.1 y ⟨n, by omega⟩ hnodd, hprev]
              have hEq0 := (hrect' xy0.1 y).mpr ⟨((hrect' xy0.1 xy0.2).mp hxy0).1, hy⟩
              have hv0 : (treeProtocol T).prefix xy0.1 y m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq0
              have hb0 : (treeProtocol T).transcript xy0.1 y m = b := congrArg (fun q => q.1.2) hEq0
              change pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩ ∈ childSubtreeNodes T 0 m v b
              rw [childSubtreeNodes, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, hkm, ?_, ?_⟩
              · have h1 := (treeProtocol T).prefix_castLE (liftX g0) y m.isLt le_rfl (Fin.last m.val)
                have h2 := (treeProtocol T).prefix_castLE xy0.1 y m.isLt le_rfl (Fin.last m.val)
                have h3 := congrFun (hp0_pref (m.val + 1) le_rfl) (Fin.last m.val)
                change (treeProtocol T).transcript (liftX g0) y ⟨m.val, lt_trans hkm k.1.isLt⟩ = b
                rw [show (⟨m.val, lt_trans hkm k.1.isLt⟩ : Fin T) = (Fin.last m.val).castLE m.isLt from Fin.ext rfl]
                exact h1.trans (h3.trans (h2.symm.trans hb0))
              · intro i
                have h1 := (treeProtocol T).prefix_castLE (liftX g0) y m.isLt.le le_rfl i
                have h3 := congrFun (hp0_pref m.val (Nat.le_succ _)) i
                change (treeProtocol T).transcript (liftX g0) y ⟨i.val, lt_trans (lt_trans i.isLt hkm) k.1.isLt⟩ = v i
                rw [show (⟨i.val, lt_trans (lt_trans i.isLt hkm) k.1.isLt⟩ : Fin T) = i.castLE m.isLt.le from Fin.ext rfl]
                exact h1.trans (h3.trans (congrFun hv0 i))⟩
        have hPSet_card : PSet.card = E_m.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro k₁ k₂ heq
            have := congrArg (fun u : Sub => u.1.1.1) heq
            exact Subtype.ext this
        -- Restricting `gSub` to `Sub \ PSet` is injective on the fiber!
        let rest : Finset Sub := Finset.univ \ PSet
        have hrest_card : rest.card = Sub.card - E_m.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hPSet_card]
        have hinj_rest : Set.InjOn (fun (gSub : Sub → Bool) (u : rest) => gSub u.1)
            (Finset.univ.filter fun gSub : Sub → Bool => f_y gSub = w) := by
          intro g₁ hg₁ g₂ hg₂ hEq_rest
          have hp1 := hsame_p g₁ (Finset.mem_filter.mp hg₁).2
          have hp2 := hsame_p g₂ (Finset.mem_filter.mp hg₂).2
          funext u
          by_cases hu : u ∈ PSet
          · rcases Finset.mem_image.mp hu with ⟨k, _, hu_eq⟩
            have hmem_p : pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩ ∈ Sub := by
              have := u.2; rwa [← hu_eq] at this
            have h1 : g₁ u = p0 k.1 := by
              rw [← hu_eq]
              have hpref_eq : (treeProtocol T).prefix (liftX g₁) y k.1.val k.1.isLt.le =
                  earlierBits p0 k.1 := by
                funext j; rw [← hp1]; exact ((treeProtocol T).prefix_castLE (liftX g₁) y k.1.isLt.le le_rfl j).symm
              have htr := treeProtocol_transcript_alice (liftX g₁) y k.1 (Finset.mem_filter.mp k.2).2.2
              rw [hp1, hpref_eq] at htr
              rw [htr]; symm; change (treeLabelsEquiv T 0 (liftX g₁)) (pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩) = _
              simp [liftX, hmem_p]
            have h2 : g₂ u = p0 k.1 := by
              rw [← hu_eq]
              have hpref_eq : (treeProtocol T).prefix (liftX g₂) y k.1.val k.1.isLt.le =
                  earlierBits p0 k.1 := by
                funext j; rw [← hp2]; exact ((treeProtocol T).prefix_castLE (liftX g₂) y k.1.isLt.le le_rfl j).symm
              have htr := treeProtocol_transcript_alice (liftX g₂) y k.1 (Finset.mem_filter.mp k.2).2.2
              rw [hp2, hpref_eq] at htr
              rw [htr]; symm; change (treeLabelsEquiv T 0 (liftX g₂)) (pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩) = _
              simp [liftX, hmem_p]
            exact h1.trans h2.symm
          · have hmem : u ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
            exact congrFun hEq_rest ⟨u, hmem⟩
        have hle := Finset.card_le_card_of_injOn (fun (gSub : Sub → Bool) (u : rest) => gSub u.1)
          (fun _ _ => Finset.mem_univ _) hinj_rest
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest_card] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hsh := shannonEntropy_le_map_add_log2_fiber Q f_y (2 ^ (Sub.card - E_m.card))
      (Nat.one_le_pow _ 2 (by norm_num)) (fun w => by convert hfiber w)
    rw [hmap_eq, logb_two_pow_nat] at hsh
    have hsub_cast : ((Sub.card - E_m.card : ℕ) : ℝ) = (Sub.card : ℝ) - (E_m.card : ℝ) :=
      Nat.cast_sub hE_le_Sub
    rw [hsub_cast] at hsh
    linarith
  -- Average `hfor_y` over `y ~ uniformOn B' hB'`!
  have havg : (E_m.card : ℝ) - condEntropy (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)) ≤
      subtreeDeficitX s m b t v π := by
    have hcond_eq : condEntropy (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)) =
        distExpect (uniformOn B' hB') (fun y =>
          shannonEntropy ((uniformOn A hA).map fun x => fun k : E_m => (treeProtocol T).transcript x y k.1)) := by
      rw [condEntropy_eq_expect, probDist_map_snd]
      have hPsnd : P.map Prod.snd = uniformOn B' hB' := by
        rw [hP_prod, show (Prod.snd : TreeInput T 0 × TreeInput T 1 → TreeInput T 1) = fun xy => id xy.2 from rfl,
          prod_map_snd, probDist_map_id]
      rw [hPsnd]; unfold distExpect
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : y ∈ B'
      · congr 1; apply congrArg shannonEntropy
        have hpos_y : 0 < (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)).snd.pmf y := by
          rw [probDist_map_snd, hPsnd]; simp [uniformOn, hy]; exact hB'
        apply probDist_eq_of_pmf'; intro w
        rw [condDist_pmf _ hpos_y, probDist_map_snd, hPsnd]
        simp only [ProbDist.map, hP_prod, ProbDist.prod, Fintype.sum_prod_type]
        have h1 : ∀ x : TreeInput T 0,
            (∑ y' : TreeInput T 1, if ((fun k : E_m => (treeProtocol T).transcript x y' k.1), y') = (w, y) then
              (uniformOn A hA).pmf x * (uniformOn B' hB').pmf y' else 0) =
            (if (fun k : E_m => (treeProtocol T).transcript x y k.1) = w then (uniformOn A hA).pmf x else 0) *
              (uniformOn B' hB').pmf y := by
          intro x; rw [Finset.sum_eq_single y]
          · by_cases hw : (fun k : E_m => (treeProtocol T).transcript x y k.1) = w <;> simp [hw]
          · intro y' _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).2)]
          · simp
        simp_rw [h1, ← Finset.sum_mul]
        have hypos : (uniformOn B' hB').pmf y ≠ 0 := by
          simp only [uniformOn, hy, ↓reduceIte]
          exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hB'.card_pos.ne')
        rw [mul_div_cancel_right₀ _ hypos]
        apply Finset.sum_congr rfl; intro x _
        by_cases hw : (fun k : E_m => (treeProtocol T).transcript x y k.1) = w <;> simp [hw]
      · simp [uniformOn, hy]
    rw [hcond_eq]
    calc (E_m.card : ℝ) - distExpect (uniformOn B' hB') (fun y =>
            shannonEntropy ((uniformOn A hA).map fun x => fun k : E_m => (treeProtocol T).transcript x y k.1))
        = distExpect (uniformOn B' hB') (fun y =>
            (E_m.card : ℝ) - shannonEntropy ((uniformOn A hA).map fun x => fun k : E_m => (treeProtocol T).transcript x y k.1)) := by
          rw [distExpect_sub, distExpect_const]
      _ ≤ distExpect (uniformOn B' hB') (fun _ => subtreeDeficitX s m b t v π) := by
          unfold distExpect; apply Finset.sum_le_sum; intro y _
          by_cases hy : y ∈ B'
          · exact mul_le_mul_of_nonneg_left (hfor_y y hy) (ProbDist.nonneg _ _)
          · simp [uniformOn, hy]
      _ = subtreeDeficitX s m b t v π := distExpect_const _ _
  -- Finally, by chain rule + rectangle independence, `condEntropy (P_E_m | Y) = ∑_{k ∈ E_m} E_P[H_k(t)]`!
  -- Wait: for `k ∈ E_m`, `H(B_k | P_{<k, E_m}, Y) = H(B_k | V_{k-1}, Y, Π_{<t} = π) = H(B_k | V_{k-1}, Π_{<t} = π)`!
  -- Even simpler: by subadditivity of conditional entropy, no, we need exact chain rule along `k = m+1..T`!
  have hchain : condEntropy (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)) =
      ∑ k ∈ E_m, distExpect P (fun xy =>
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
    -- Induction on `n` from `0` to `T`: `H(prefix n | Y)` under `P` equals `∑_{k < n, k ∈ E_m} E_P[H_k(t)]`!
    -- Since `(P_{E_m}, Y)` and `(prefix T, Y)` are in bijection on `support P` (as `prefix ≤ m` is fixed to `(v, b)` and odd bits `> m` are deterministic from `Y`!),
    -- `H(P_{E_m} | Y) = H(prefix T | Y)` under `P`!
    have hbi : condEntropy (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)) =
        condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.2)) := by
      -- Both determine each other given `xy.2` on `support P`!
      have h1 := condEntropy_pair (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.2)))
      have h2 := condEntropy_pair (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)))
      have hdet1 : condEntropy (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.2))) = 0 := by
        have h := condEntropy_det_zero (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.2))
          (fun (q : (Fin T → Bool) × TreeInput T 1) (k : E_m) => q.1 k.1)
        rw [probDist_map_map] at h; exact h
      -- Conversely, on `support P`, `prefix T` is a deterministic function of `(P_{E_m}, Y)`!
      let reconP : ((E_m → Bool) × TreeInput T 1) → (Fin T → Bool) := fun wy => reconGoX m v b wy.1 wy.2 T le_rfl
      have hrecon_eq : ∀ xy, P.pmf xy ≠ 0 →
          reconP ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2) = (treeProtocol T).prefix xy.1 xy.2 T le_rfl := by
        intro xy hnz
        have hmem : xy.1 ∈ A ∧ xy.2 ∈ B' := by
          rw [hP_prod] at hnz; simp only [ProbDist.prod, uniformOn] at hnz
          by_contra hnot; apply hnz; by_cases hx : xy.1 ∈ A <;> by_cases hy : xy.2 ∈ B' <;> simp_all
        have hEq := (hrect' xy.1 xy.2).mpr hmem
        have hv_eq : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq
        have hb_eq : (treeProtocol T).transcript xy.1 xy.2 m = b := congrArg (fun q => q.1.2) hEq
        have hgen : ∀ (n : ℕ) (hn : n ≤ T),
            reconGoX m v b (fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1) xy.2 n hn =
            (treeProtocol T).prefix xy.1 xy.2 n hn := by
          intro n; induction n with
          | zero => intro _; funext j; exact Fin.elim0 j
          | succ n ihn =>
            intro hn
            have hprev := ihn (Nat.le_of_succ_le hn)
            funext j
            by_cases hlt : j.val < n
            · have h1 := (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ n) hn ⟨j.val, hlt⟩
              have hj : (⟨j.val, hlt⟩ : Fin n).castLE (Nat.le_succ n) = j := Fin.ext rfl
              rw [hj] at h1; rw [h1]
              have hj2 : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
              conv_lhs => rw [hj2]
              simp only [reconGoX, Fin.snoc_castSucc]; exact congrFun hprev ⟨j.val, hlt⟩
            · have hj : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
              rw [hj]; simp only [reconGoX, Fin.snoc_last]
              split_ifs with h1 h2 h3
              · rw [← hv_eq]
                exact (treeProtocol T).prefix_castLE xy.1 xy.2 (show n + 1 ≤ m.val by omega) m.isLt.le (Fin.last n)
              · have hmeq : (⟨n, hn⟩ : Fin T) = m := Fin.ext h2
                rw [← hb_eq, ← hmeq]
                exact (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
              · exact (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
              · have hnodd : n % 2 = 1 := by omega
                have hc := (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
                rw [← hc]
                change xy.2.labels ⟨⟨⟨n, hn⟩, hnodd⟩, reconGoX m v b (fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1) xy.2 n (Nat.le_of_succ_le hn)⟩ =
                  (treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩
                rw [treeProtocol_transcript_bob xy.1 xy.2 ⟨n, hn⟩ hnodd, hprev]
        exact hgen T le_rfl
      have hdet2 : condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2))) = 0 := by
        have h := condEntropy_det_zero (P.map fun xy => ((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.2)) reconP
        rw [probDist_map_map] at h
        convert h using 2
        apply probDist_eq_of_pmf'; intro q
        simp only [ProbDist.map]
        apply Finset.sum_congr rfl; intro xy _
        by_cases hnz : P.pmf xy = 0
        · simp [hnz]
        · simp [hrecon_eq xy hnz]
      have hswap := condEntropy_map_equiv_fst
        (P.map fun xy => (((fun k : E_m => (treeProtocol T).transcript xy.1 xy.2 k.1), (treeProtocol T).prefix xy.1 xy.2 T le_rfl), xy.2))
        (Equiv.prodComm (E_m → Bool) (Fin T → Bool))
      simp_rw [probDist_map_map] at h1 h2 hswap
      simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at h1 h2 hswap
      linarith
    rw [hbi]
    -- Now chain rule on `H(prefix n | Y)` under `P` by induction on `n ≤ T`!
    have hchainP : ∀ (n : ℕ) (hn : n ≤ T),
        condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn, xy.2)) =
        ∑ k ∈ E_m.filter (fun k : Fin T => k.val < n),
          distExpect P (fun xy =>
            bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
      intro n; induction n with
      | zero =>
        intro hn
        have hfilt : E_m.filter (fun k : Fin T => k.val < 0) = ∅ := by ext k; simp
        rw [hfilt, Finset.sum_empty]
        have hdet := condEntropy_det_zero (P.map Prod.snd) (fun _ => (Fin.elim0 : Fin 0 → Bool))
        rw [probDist_map_map] at hdet
        exact (congrArg condEntropy (congrArg (fun f => ProbDist.map f _)
        (funext fun xy => Prod.ext (funext fun j => Fin.elim0 j) rfl))).trans hdet
      | succ n ihn =>
        intro hn
        have hn0 : n ≤ T := Nat.le_of_succ_le hn
        let eSnoc : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) × Bool) :=
          { toFun := fun f => (fun j => f j.castSucc, f (Fin.last n))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun f => by funext j; exact Fin.snoc_init_self f |> fun h => congrFun h j
            right_inv := fun ⟨f, b⟩ => Prod.ext (by funext j; simp) (by simp) }
        have hsplit : condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 (n + 1) hn, xy.2)) =
            condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2)) +
            condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2))) := by
          rw [← condEntropy_map_equiv_fst _ eSnoc, probDist_map_map]
          have hpair := condEntropy_pair (P.map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩, ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2)))
          have hswap := condEntropy_map_equiv_fst
            (P.map fun xy => (((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩, (treeProtocol T).prefix xy.1 xy.2 n hn0), xy.2))
            (Equiv.prodComm Bool (Fin n → Bool))
          simp_rw [probDist_map_map] at hpair hswap
          have hmap_eq : (P.map fun xy => (eSnoc ((treeProtocol T).prefix xy.1 xy.2 (n + 1) hn), xy.2)) =
              (P.map fun xy => (((treeProtocol T).prefix xy.1 xy.2 n hn0, (treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩), xy.2)) := by
            congr 1; funext xy; simp only [eSnoc, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
            refine ⟨funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ n) hn j,
              ((treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)).symm⟩
          simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap ⊢; rw [hmap_eq]; linarith
        rw [hsplit, ihn hn0]
        let k0 : Fin T := ⟨n, hn⟩
        by_cases hk0 : k0 ∈ E_m
        · -- `n > m.val` and `n % 2 = 0`: show `H_P(B_n | V_{n-1}, Y) = E_P[bitCondEntropy s k0 t]`!
          have hnm : m.val < n := (Finset.mem_filter.mp hk0).2.1
          have hnev : n % 2 = 0 := (Finset.mem_filter.mp hk0).2.2
          have hterm_eq : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k0,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2))) =
              distExpect P (fun xy =>
                bitCondEntropy s k0 t ((treeProtocol T).prefix xy.1 xy.2 n hn0) (transcriptBefore s t xy)) := by
            rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
            unfold distExpect
            apply Finset.sum_congr rfl; intro xy _
            by_cases hP0 : P.pmf xy = 0
            · simp [hP0]
            · apply congrArg (P.pmf xy * ·); unfold bitCondEntropy; apply congrArg shannonEntropy
              have hmem : xy.1 ∈ A ∧ xy.2 ∈ B' := by
                rw [hP_prod] at hP0; simp only [ProbDist.prod, uniformOn] at hP0
                by_contra hnot; apply hP0; by_cases hx : xy.1 ∈ A <;> by_cases hy : xy.2 ∈ B' <;> simp_all
              have hEq_xy := (hrect' xy.1 xy.2).mpr hmem
              have hπ_xy : transcriptBefore s t xy = π := congrArg Prod.snd hEq_xy
              set vn := (treeProtocol T).prefix xy.1 xy.2 n hn0
              obtain ⟨An, Bn, hrect_n⟩ := treeLaw_prefix_rect s n hn0 t vn π
              have hAn : An.Nonempty := ⟨xy.1, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).1⟩
              have hBn : Bn.Nonempty := ⟨xy.2, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).2⟩
              -- Since `n > m`, `V_{n-1} = vn` ALREADY implies `V_{m-1} = v` and `B_m = b`!
              have hAn_sub : An ⊆ A := by
                intro x hx
                have hEq := (hrect_n x xy.2).mpr ⟨hx, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).2⟩
                have hEq1 : (treeProtocol T).prefix x xy.2 n hn0 = vn := congrArg Prod.fst hEq
                have hEq2 : transcriptBefore s t (x, xy.2) = π := congrArg Prod.snd hEq
                have hp : (treeProtocol T).prefix x xy.2 m.val m.isLt.le = v := by
                  funext j
                  have h1 := (treeProtocol T).prefix_castLE x xy.2 (show m.val ≤ n by omega) hn0 j
                  have h2 := (treeProtocol T).prefix_castLE xy.1 xy.2 (show m.val ≤ n by omega) hn0 j
                  rw [hEq1] at h1
                  exact h1.symm.trans (h2.trans (congrFun (congrArg (fun q => q.1.1) hEq_xy) j))
                exact ((hrect x xy.2).mp (Prod.ext hp hEq2)).1
              have hAn_iff : ∀ x, x ∈ An ↔ x ∈ A ∧ (treeProtocol T).prefix x xy.2 n hn0 = vn := by
                intro x; constructor
                · intro hx
                  exact ⟨hAn_sub hx, congrArg Prod.fst ((hrect_n x xy.2).mpr ⟨hx, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).2⟩)⟩
                · rintro ⟨hx, hp⟩
                  have hπx : transcriptBefore s t (x, xy.2) = π := congrArg Prod.snd ((hrect x xy.2).mpr ⟨hx, (Finset.mem_filter.mp hmem.2).1⟩)
                  exact ((hrect_n x xy.2).mp (Prod.ext hp hπx)).1
              let u0 : TreeNode T 0 := ⟨⟨k0, hnev⟩, vn⟩
              -- Both conditional distributions equal `(uniformOn An hAn).map (fun x => x.labels u0)`!
              have hRHS_eq : condDist ((treeLaw T).map fun xy' =>
                  ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                   ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))) (vn, transcriptBefore s t xy) =
                  (uniformOn An hAn).map (fun x => x.labels u0) := by
                rw [hπ_xy, ← condDist_treeLaw_fst s n hn0 t vn π An Bn hAn hBn hrect_n (fun x => x.labels u0)]
                have hpos1 : 0 < ((treeLaw T).map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                    ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))).snd.pmf (vn, π) := by
                  rw [probDist_map_snd]
                  have hrect_pos := (uniform_prod_cond_rectangle (fun xy' => ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy')) (vn, π) An Bn hrect_n hAn hBn).1
                  rwa [probDist_map_snd] at hrect_pos
                have hpos2 : 0 < ((treeLaw T).map fun xy' => (xy'.1.labels u0,
                    ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))).snd.pmf (vn, π) := by
                  rw [probDist_map_snd]; rw [probDist_map_snd] at hpos1; exact hpos1
                apply probDist_eq_of_pmf'; intro bit
                rw [condDist_pmf _ hpos1, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
                congr 1; simp only [ProbDist.map]
                apply Finset.sum_congr rfl; intro xy' _
                by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy') = (vn, π)
                · have hp : (treeProtocol T).prefix xy'.1 xy'.2 n hn0 = vn := congrArg Prod.fst hEq
                  have hb : (treeProtocol T).transcript xy'.1 xy'.2 k0 = xy'.1.labels u0 := by
                    rw [treeProtocol_transcript_alice xy'.1 xy'.2 k0 hnev]; dsimp only [k0, u0]; rw [hp]
                  simp [hEq, hb]
                · simp [hEq]
              rw [hRHS_eq]
              have hposL : 0 < (P.map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                  ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, xy'.2))).snd.pmf (vn, xy.2) := by
                rw [probDist_map_snd]
                have hPpos : 0 < P.pmf xy := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hP0)
                exact lt_of_lt_of_le hPpos (probDist_map_pmf_ge P (fun xy' => ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, xy'.2)) xy)
              apply probDist_eq_of_pmf'; intro bit
              rw [condDist_pmf _ hposL, probDist_map_snd]
              simp only [ProbDist.map, hP_prod, ProbDist.prod, Fintype.sum_prod_type]
              have hden : (∑ x : TreeInput T 0, ∑ y : TreeInput T 1,
                  if ((treeProtocol T).prefix x y n hn0, y) = (vn, xy.2) then
                    (uniformOn A hA).pmf x * (uniformOn B' hB').pmf y else 0) =
                  ((An.card : ℝ) / (A.card : ℝ)) * (uniformOn B' hB').pmf xy.2 := by
                have h1 : ∀ x, (∑ y : TreeInput T 1, if ((treeProtocol T).prefix x y n hn0, y) = (vn, xy.2) then
                    (uniformOn A hA).pmf x * (uniformOn B' hB').pmf y else 0) =
                    (if x ∈ An then (1 : ℝ) / (A.card : ℝ) else 0) * (uniformOn B' hB').pmf xy.2 := by
                  intro x; rw [Finset.sum_eq_single xy.2]
                  · simp only [Prod.mk.injEq, and_true, uniformOn, hAn_iff]
                    by_cases hx : x ∈ A <;> by_cases hp : (treeProtocol T).prefix x xy.2 n hn0 = vn <;> simp [hx, hp]
                  · intro y _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).2)]
                  · simp
                simp_rw [h1, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              have hnum : (∑ x : TreeInput T 0, ∑ y : TreeInput T 1,
                  if ((treeProtocol T).transcript x y k0, ((treeProtocol T).prefix x y n hn0, y)) = (bit, (vn, xy.2)) then
                    (uniformOn A hA).pmf x * (uniformOn B' hB').pmf y else 0) =
                  (((An.filter fun x => x.labels u0 = bit).card : ℝ) / (A.card : ℝ)) * (uniformOn B' hB').pmf xy.2 := by
                have h1 : ∀ x, (∑ y : TreeInput T 1, if ((treeProtocol T).transcript x y k0, ((treeProtocol T).prefix x y n hn0, y)) = (bit, (vn, xy.2)) then
                    (uniformOn A hA).pmf x * (uniformOn B' hB').pmf y else 0) =
                    (if x ∈ An.filter (fun x => x.labels u0 = bit) then (1 : ℝ) / (A.card : ℝ) else 0) * (uniformOn B' hB').pmf xy.2 := by
                  intro x; rw [Finset.sum_eq_single xy.2]
                  · simp only [Prod.mk.injEq, and_true, uniformOn, Finset.mem_filter, hAn_iff]
                    by_cases hx : x ∈ A <;> by_cases hp : (treeProtocol T).prefix x xy.2 n hn0 = vn
                    · have hb : (treeProtocol T).transcript x xy.2 k0 = x.labels u0 := by
                        rw [treeProtocol_transcript_alice x xy.2 k0 hnev]; dsimp only [k0, u0]; rw [hp]
                      by_cases hbit : x.labels u0 = bit <;> simp [hx, hp, hb, hbit]
                    · simp [hx, hp]
                    · simp [hx, hp]
                    · simp [hx, hp]
                  · intro y _ hne; rw [if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2)]
                  · simp
                simp_rw [h1, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              have hRHS_val : (∑ x : TreeInput T 0, @ite ℝ (x.labels u0 = bit) (Classical.propDecidable _) ((uniformOn An hAn).pmf x) 0) =
                  ((An.filter fun x => x.labels u0 = bit).card : ℝ) / (An.card : ℝ) := by
                have h1 : ∀ x, (@ite ℝ (x.labels u0 = bit) (Classical.propDecidable _) ((uniformOn An hAn).pmf x) 0) =
                    if x ∈ An.filter (fun x => x.labels u0 = bit) then (1 : ℝ) / (An.card : ℝ) else 0 := by
                  intro x; simp only [uniformOn, Finset.mem_filter]
                  by_cases h1 : x.labels u0 = bit <;> by_cases h2 : x ∈ An <;> simp [h1, h2]
                rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              rw [hnum, hden, hRHS_val]
              have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
              have hAnpos : (An.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAn.card_pos.ne'
              have hB'pos : (uniformOn B' hB').pmf xy.2 ≠ 0 := by
                simp only [uniformOn, hmem.2, ↓reduceIte]
                exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hB'.card_pos.ne')
              field_simp [hApos, hAnpos, hB'pos]
          rw [hterm_eq]
          have hfilt : E_m.filter (fun k : Fin T => k.val < n + 1) =
              insert k0 (E_m.filter (fun k : Fin T => k.val < n)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_insert, k0, Fin.ext_iff]
            constructor
            · rintro ⟨hk, hlt⟩; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
              · exact Or.inr ⟨hk, h⟩
              · exact Or.inl h
            · rintro (rfl | ⟨hk, hlt⟩)
              · exact ⟨hk0, Nat.lt_succ_self _⟩
              · exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          rw [hfilt, Finset.sum_insert (by simp [k0]), add_comm]
        · -- `k0 ∉ E_m`: either `n ≤ m` (constant `v` or `b` on `support P`) or `n` is odd (deterministic from `(V_{n-1}, Y)`), so entropy is `0`!
          have hzero : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k0,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2))) = 0 := by
            let fdet : ((Fin n → Bool) × TreeInput T 1) → Bool := fun q =>
              if hlt : n < m.val then v ⟨n, hlt⟩
              else if heq : n = m.val then b
              else q.2.labels ⟨⟨k0, by
                have hnot : ¬ (m.val < n ∧ n % 2 = 0) := fun h => hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                dsimp only [k0]; omega⟩, q.1⟩
            have hdet := condEntropy_det_zero (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2)) fdet
            rw [probDist_map_map] at hdet
            convert hdet using 2
            apply probDist_eq_of_pmf'; intro q
            simp only [ProbDist.map]
            apply Finset.sum_congr rfl; intro xy _
            by_cases hP0 : P.pmf xy = 0
            · simp [hP0]
            · have hmem : xy.1 ∈ A ∧ xy.2 ∈ B' := by
                rw [hP_prod] at hP0; simp only [ProbDist.prod, uniformOn] at hP0
                by_contra hnot; apply hP0; by_cases hx : xy.1 ∈ A <;> by_cases hy : xy.2 ∈ B' <;> simp_all
              have hEq_xy := (hrect' xy.1 xy.2).mpr hmem
              have hbit_eq : fdet ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.2) =
                  (treeProtocol T).transcript xy.1 xy.2 k0 := by
                dsimp only [fdet]; split_ifs with h1 h2
                · have hv_xy : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq_xy
                  rw [← hv_xy]
                  exact ((treeProtocol T).prefix_castLE xy.1 xy.2 m.isLt.le le_rfl ⟨n, h1⟩).symm
                · have hmeq : k0 = m := Fin.ext h2
                  rw [hmeq]; exact (congrArg (fun q => q.1.2) hEq_xy).symm
                · have hodd : k0.val % 2 = 1 := by
                    have hnot : ¬ (m.val < n ∧ n % 2 = 0) := fun h => hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    dsimp only [k0]; omega
                  exact (treeProtocol_transcript_bob xy.1 xy.2 k0 hodd).symm
              simp [hbit_eq]
          rw [hzero, add_zero]
          congr 1; ext k; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hk, hlt⟩; exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          · rintro ⟨hk, hlt⟩
            refine ⟨hk, ?_⟩
            have hne : k ≠ k0 := fun h => hk0 (h ▸ hk)
            have hval : k.val ≠ n := fun h => hne (Fin.ext h)
            omega
    have hT := hchainP T le_rfl
    have hfiltT : E_m.filter (fun k : Fin T => k.val < T) = E_m := by
      ext k; simp [k.isLt]
    rw [hfiltT] at hT; exact hT
  rw [hchain] at havg
  calc ∑ k ∈ E_m, (1 - distExpect P (fun xy =>
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)))
      = (E_m.card : ℝ) - ∑ k ∈ E_m, distExpect P (fun xy =>
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ subtreeDeficitX s m b t v π := havg

/-- **Step 4a (Bob's side):** Symmetric to `subtreeDeficitX_ge_sum_entropy_drop` for Alice's move `m` (`m.val % 2 = 0`). -/
theorem subtreeDeficitY_ge_sum_entropy_drop {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 0) (t : ℕ)
    (v : Fin m.val → Bool) (b : Bool) (π : DeliveredBefore mask t → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t xy)).pmf ((v, b), π)) :
    let g := fun xy : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t xy)
    let P := condDist ((treeLaw T).map fun xy => (xy, g xy)) ((v, b), π)
    ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
      (1 - distExpect P (fun xy =>
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy))) ≤
    subtreeDeficitY s m b t v π := by
  intro g P
  have hex : ∃ xy0 : TreeInput T 0 × TreeInput T 1, g xy0 = ((v, b), π) := by
    by_contra hno; push_neg at hno
    have h0 : ((treeLaw T).map g).pmf ((v, b), π) = 0 := by
      simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xy _; simp [hno xy]
    linarith
  obtain ⟨xy0, hxy0⟩ := hex
  obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m.val m.isLt.le t v π
  have hxy0_vπ : ((treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le, transcriptBefore s t xy0) = (v, π) :=
    Prod.ext (Prod.mk.inj (Prod.mk.inj hxy0).1).1 (Prod.mk.inj hxy0).2
  have hA : A.Nonempty := ⟨xy0.1, ((hrect xy0.1 xy0.2).mp hxy0_vπ).1⟩
  have hB : B.Nonempty := ⟨xy0.2, ((hrect xy0.1 xy0.2).mp hxy0_vπ).2⟩
  let u_m : TreeNode T 0 := ⟨⟨m, hm⟩, v⟩
  let A' : Finset (TreeInput T 0) := A.filter fun x => x.labels u_m = b
  have hrect' : ∀ x y, g (x, y) = ((v, b), π) ↔ x ∈ A' ∧ y ∈ B := by
    intro x y; constructor
    · intro h
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := (Prod.mk.inj (Prod.mk.inj h).1).1
      have hbm : (treeProtocol T).transcript x y m = b := (Prod.mk.inj (Prod.mk.inj h).1).2
      have hπ : transcriptBefore s t (x, y) = π := (Prod.mk.inj h).2
      obtain ⟨hx, hy⟩ := (hrect x y).mp (Prod.ext hv hπ)
      have hstep : (treeProtocol T).transcript x y m = x.labels u_m := by
        rw [treeProtocol_transcript_alice x y m hm, hv]
      exact ⟨Finset.mem_filter.mpr ⟨hx, hstep.symm.trans hbm⟩, hy⟩
    · rintro ⟨hx', hy⟩
      obtain ⟨hx, hbx⟩ := Finset.mem_filter.mp hx'
      have hvπ := (hrect x y).mpr ⟨hx, hy⟩
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := (Prod.mk.inj hvπ).1
      have hπ : transcriptBefore s t (x, y) = π := (Prod.mk.inj hvπ).2
      have hstep : (treeProtocol T).transcript x y m = x.labels u_m := by
        rw [treeProtocol_transcript_alice x y m hm, hv]
      exact Prod.ext (Prod.ext hv (hstep.trans hbx)) hπ
  have hA' : A'.Nonempty := ⟨xy0.1, ((hrect' xy0.1 xy0.2).mp hxy0).1⟩
  have hP_prod : P = (uniformOn A' hA').prod (uniformOn B hB) :=
    (uniform_prod_cond_rectangle g ((v, b), π) A' B hrect' hA' hB).2
  let O_m := Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1)
  let Sub := childSubtreeNodes T 1 m v b
  let liftY (gSub : Sub → Bool) : TreeInput T 1 :=
    (treeLabelsEquiv T 1).symm fun u => if hu : u ∈ Sub then gSub ⟨u, hu⟩ else xy0.2.labels u
  have hlift_tr : ∀ x ∈ A', ∀ y ∈ B,
      (treeProtocol T).transcript x (liftY (fun u : Sub => y.labels u.1)) = (treeProtocol T).transcript x y := by
    intro x hx y hy
    have hEq := (hrect' x y).mpr ⟨hx, hy⟩
    have hv_eq : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq
    have hbm_eq : (treeProtocol T).transcript x y m = b := congrArg (fun q => q.1.2) hEq
    have hgen : ∀ (k : ℕ) (hk : k ≤ T),
        (treeProtocol T).prefix x (liftY (fun u : Sub => y.labels u.1)) k hk =
        (treeProtocol T).prefix x y k hk := by
      intro k; induction k with
      | zero => intro _; funext j; exact Fin.elim0 j
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_succ_le hk)
        funext j
        by_cases hlt : j.val < k
        · have h1 := (treeProtocol T).prefix_castLE x (liftY fun u : Sub => y.labels u.1) (Nat.le_succ k) hk ⟨j.val, hlt⟩
          have h2 := (treeProtocol T).prefix_castLE x y (Nat.le_succ k) hk ⟨j.val, hlt⟩
          have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
          rw [hj] at h1 h2; rw [h1, h2, hprev]
        · have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
          rw [hj]; simp only [AlternatingProtocol.prefix, Fin.lastCases_last]; rw [hprev]
          by_cases hkev : k % 2 = 0
          · simp [treeProtocol, hkev]
          · have hkodd : k % 2 = 1 := by omega
            simp only [treeProtocol, hkodd, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]
            let u : TreeNode T 1 := ⟨⟨⟨k, hk⟩, hkodd⟩, (treeProtocol T).prefix x y k (Nat.le_of_succ_le hk)⟩
            have hfl : (liftY fun u : Sub => y.labels u.1).labels u =
                if hu : u ∈ Sub then y.labels u else xy0.2.labels u := by
              have h := (treeLabelsEquiv T 1).apply_symm_apply (fun u => if hu : u ∈ Sub then y.labels u else xy0.2.labels u)
              exact congrFun h u
            change (liftY fun u : Sub => y.labels u.1).labels u = y.labels u
            rw [hfl]
            by_cases hu : u ∈ Sub
            · simp [hu]
            · have hklt : k < m.val := by
                by_contra hge
                have hgt : m.val < k := by omega
                apply hu
                simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hgt, ?_, ?_⟩
                · have h1 := (treeProtocol T).prefix_castLE x y (Nat.le_of_succ_le hk) le_rfl ⟨m.val, hgt⟩
                  exact h1.symm.trans hbm_eq
                · intro i
                  have h1 := (treeProtocol T).prefix_castLE x y (Nat.le_of_succ_le hk) le_rfl (Fin.castLE hgt.le i)
                  have h2 := (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl i
                  exact h1.symm.trans (h2.trans (congrFun hv_eq i))
              have hyv : y.labels u = v ⟨k, hklt⟩ := by
                have h1 := (treeProtocol T).prefix_castLE x y (show k + 1 ≤ m.val by omega) m.isLt.le (Fin.last k)
                rw [hv_eq] at h1
                have h2 : (treeProtocol T).prefix x y (k + 1) hk (Fin.last k) = y.labels u := by
                  simp only [AlternatingProtocol.prefix, Fin.lastCases_last, treeProtocol, hkodd, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]; rfl
                exact h2.symm.trans h1.symm
              have hxy0_v : xy0.2.labels u = v ⟨k, hklt⟩ := by
                have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.val m.isLt.le = v := (Prod.mk.inj (Prod.mk.inj hxy0).1).1
                have hpref_k : (treeProtocol T).prefix xy0.1 xy0.2 k (Nat.le_of_succ_le hk) =
                    (treeProtocol T).prefix x y k (Nat.le_of_succ_le hk) := by
                  funext i
                  have h1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (show k ≤ m.val by omega) m.isLt.le i
                  have h2 := (treeProtocol T).prefix_castLE x y (show k ≤ m.val by omega) m.isLt.le i
                  rw [hv0] at h1; rw [hv_eq] at h2; exact h1.symm.trans h2
                have h1 := (treeProtocol T).prefix_castLE xy0.1 xy0.2 (show k + 1 ≤ m.val by omega) m.isLt.le (Fin.last k)
                rw [hv0] at h1
                have h2 : (treeProtocol T).prefix xy0.1 xy0.2 (k + 1) hk (Fin.last k) = xy0.2.labels u := by
                  rw [((treeProtocol T).prefix_castLE xy0.1 xy0.2 hk le_rfl (Fin.last k)).symm]
                  change (treeProtocol T).transcript xy0.1 xy0.2 ⟨k, hk⟩ = xy0.2.labels u
                  rw [treeProtocol_transcript_bob xy0.1 xy0.2 ⟨k, hk⟩ hkodd, hpref_k]
                exact h2.symm.trans h1.symm
              simp [hu, hyv, hxy0_v]
    exact hgen T le_rfl
  have hfor_x : ∀ x ∈ A',
      (O_m.card : ℝ) - shannonEntropy ((uniformOn B hB).map fun y =>
        fun k : O_m => (treeProtocol T).transcript x y k.1) ≤
      subtreeDeficitY s m b t v π := by
    intro x hx
    have hSub_dist := condDist_treeLaw_snd s m.val m.isLt.le t v π A B hA hB hrect (fun y (u : Sub) => y.labels u.1)
    unfold subtreeDeficitY; dsimp only
    set Q := (uniformOn B hB).map (fun y => fun u : Sub => y.labels u.1)
    have hHSub : shannonEntropy (condDist ((treeLaw T).map fun xy =>
        ((fun u : Sub => xy.2.labels u.1),
         ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π)) =
        shannonEntropy Q :=
      shannonEntropy_congr_fintype _ _ (fun g => congrArg (fun d => d.pmf g) hSub_dist)
    rw [hHSub]
    let f_x : (Sub → Bool) → (O_m → Bool) := fun gSub k => (treeProtocol T).transcript x (liftY gSub) k.1
    have hmap_eq : Q.map f_x = (uniformOn B hB).map (fun y => fun k : O_m => (treeProtocol T).transcript x y k.1) := by
      rw [probDist_map_map]
      apply probDist_eq_of_pmf'; intro w
      simp only [ProbDist.map]
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : y ∈ B
      · have htr := hlift_tr x hx y hy
        simp [f_x, htr]
      · simp [uniformOn, hy]
    have hO_le_Sub : O_m.card ≤ Sub.card := by
      by_cases hO0 : O_m = ∅
      · simp [hO0]
      · have hne : O_m.Nonempty := Finset.nonempty_iff_ne_empty.mpr hO0
        obtain ⟨k_def, hk_def⟩ := hne
        have hodd_def : k_def.val % 2 = 1 := (Finset.mem_filter.mp hk_def).2.2
        exact Finset.card_le_card_of_injOn
          (fun k => if hk : k.val % 2 = 1 then pathNode ((treeProtocol T).transcript x xy0.2) ⟨k, hk⟩
            else pathNode ((treeProtocol T).transcript x xy0.2) ⟨k_def, hodd_def⟩)
          (fun k hk => by
            have hodd : k.val % 2 = 1 := (Finset.mem_filter.mp hk).2.2
            simp only [hodd, ↓reduceDIte]
            have hkm : m.val < k.val := (Finset.mem_filter.mp hk).2.1
            have hEq0 := (hrect' x xy0.2).mpr ⟨hx, ((hrect' xy0.1 xy0.2).mp hxy0).2⟩
            have hv0 : (treeProtocol T).prefix x xy0.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq0
            have hb0 : (treeProtocol T).transcript x xy0.2 m = b := congrArg (fun q => q.1.2) hEq0
            change pathNode ((treeProtocol T).transcript x xy0.2) ⟨k, hodd⟩ ∈ childSubtreeNodes T 1 m v b
            rw [childSubtreeNodes, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hkm, by simpa [pathNode, earlierBits] using hb0, fun i => by
              rw [← hv0]; exact (treeProtocol T).prefix_castLE x xy0.2 m.isLt.le le_rfl i⟩)
          (fun k₁ hk₁ k₂ hk₂ heq => by
            have hodd1 : k₁.val % 2 = 1 := (Finset.mem_filter.mp hk₁).2.2
            have hodd2 : k₂.val % 2 = 1 := (Finset.mem_filter.mp hk₂).2.2
            simp only [hodd1, hodd2, ↓reduceDIte] at heq
            exact congrArg (fun u : TreeNode T 1 => u.1.1) heq)
    have hfiber : ∀ w : O_m → Bool,
        (Finset.univ.filter fun gSub : Sub → Bool => f_x gSub = w).card ≤ 2 ^ (Sub.card - O_m.card) := by
      intro w
      by_cases hne : (Finset.univ.filter fun gSub : Sub → Bool => f_x gSub = w).Nonempty
      · obtain ⟨g0, hg0⟩ := hne
        have hfw0 : f_x g0 = w := (Finset.mem_filter.mp hg0).2
        let p0 := (treeProtocol T).transcript x (liftY g0)
        have hsame_p : ∀ gSub : Sub → Bool, f_x gSub = w →
            (treeProtocol T).transcript x (liftY gSub) = p0 := by
          intro gSub hfw
          have hgen : ∀ (k : ℕ) (hk : k ≤ T),
              (treeProtocol T).prefix x (liftY gSub) k hk =
              (treeProtocol T).prefix x (liftY g0) k hk := by
            intro k; induction k with
            | zero => intro _; funext j; exact Fin.elim0 j
            | succ k ihk =>
              intro hk
              have hprev := ihk (Nat.le_of_succ_le hk)
              funext j
              by_cases hlt : j.val < k
              · have h1 := (treeProtocol T).prefix_castLE x (liftY gSub) (Nat.le_succ k) hk ⟨j.val, hlt⟩
                have h2 := (treeProtocol T).prefix_castLE x (liftY g0) (Nat.le_succ k) hk ⟨j.val, hlt⟩
                have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
                rw [hj] at h1 h2; rw [h1, h2, hprev]
              · have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
                rw [hj]
                by_cases hkev : k % 2 = 0
                · have hc1 := (treeProtocol T).prefix_castLE x (liftY gSub) hk le_rfl (Fin.last k)
                  have hc2 := (treeProtocol T).prefix_castLE x (liftY g0) hk le_rfl (Fin.last k)
                  rw [← hc1, ← hc2]
                  change (treeProtocol T).transcript x (liftY gSub) ⟨k, hk⟩ = (treeProtocol T).transcript x (liftY g0) ⟨k, hk⟩
                  rw [treeProtocol_transcript_alice x (liftY gSub) ⟨k, hk⟩ hkev,
                    treeProtocol_transcript_alice x (liftY g0) ⟨k, hk⟩ hkev, hprev]
                · have hkodd : k % 2 = 1 := by omega
                  by_cases hkm : m.val < k
                  · have hmem : (⟨k, hk⟩ : Fin T) ∈ O_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm, hkodd⟩
                    have h1 := congrFun hfw ⟨⟨k, hk⟩, hmem⟩
                    have h2 := congrFun hfw0 ⟨⟨k, hk⟩, hmem⟩
                    have hc1 := (treeProtocol T).prefix_castLE x (liftY gSub) hk le_rfl (Fin.last k)
                    have hc2 := (treeProtocol T).prefix_castLE x (liftY g0) hk le_rfl (Fin.last k)
                    exact hc1.symm.trans (h1.trans (h2.symm.trans hc2))
                  · have hc1 := (treeProtocol T).prefix_castLE x (liftY gSub) hk le_rfl (Fin.last k)
                    have hc2 := (treeProtocol T).prefix_castLE x (liftY g0) hk le_rfl (Fin.last k)
                    rw [← hc1, ← hc2]
                    change (treeProtocol T).transcript x (liftY gSub) ⟨k, hk⟩ = (treeProtocol T).transcript x (liftY g0) ⟨k, hk⟩
                    rw [treeProtocol_transcript_bob x (liftY gSub) ⟨k, hk⟩ hkodd,
                      treeProtocol_transcript_bob x (liftY g0) ⟨k, hk⟩ hkodd, hprev]
                    let u : TreeNode T 1 := ⟨⟨⟨k, hk⟩, hkodd⟩, (treeProtocol T).prefix x (liftY g0) k (Nat.le_of_succ_le hk)⟩
                    have hnot : u ∉ Sub := by
                      simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                      intro hgt; dsimp [u] at hgt; omega
                    change (treeLabelsEquiv T 1 (liftY gSub)) u = (treeLabelsEquiv T 1 (liftY g0)) u
                    simp [liftY, hnot]
          exact hgen T le_rfl
        let PSet : Finset Sub :=
          O_m.attach.image fun k =>
            ⟨pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩, by
              have hkm : m.val < k.1.val := (Finset.mem_filter.mp k.2).2.1
              have hp0_pref : ∀ (n : ℕ) (hn : n ≤ m.val + 1),
                  (treeProtocol T).prefix x (liftY g0) n (hn.trans m.isLt) =
                  (treeProtocol T).prefix x xy0.2 n (hn.trans m.isLt) := by
                intro n; induction n with
                | zero => intro _; funext j; exact Fin.elim0 j
                | succ n ihn =>
                  intro hn
                  have hprev := ihn (Nat.le_of_succ_le hn)
                  funext j
                  by_cases hlt : j.val < n
                  · have h1 := (treeProtocol T).prefix_castLE x (liftY g0) (Nat.le_succ n) (hn.trans m.isLt) ⟨j.val, hlt⟩
                    have h2 := (treeProtocol T).prefix_castLE x xy0.2 (Nat.le_succ n) (hn.trans m.isLt) ⟨j.val, hlt⟩
                    have hj : (⟨j.val, hlt⟩ : Fin n).castLE (Nat.le_succ n) = j := Fin.ext rfl
                    rw [hj] at h1 h2; rw [h1, h2, hprev]
                  · have hj : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
                    rw [hj]
                    have hc1 := (treeProtocol T).prefix_castLE x (liftY g0) (hn.trans m.isLt) le_rfl (Fin.last n)
                    have hc2 := (treeProtocol T).prefix_castLE x xy0.2 (hn.trans m.isLt) le_rfl (Fin.last n)
                    rw [← hc1, ← hc2]
                    change (treeProtocol T).transcript x (liftY g0) ⟨n, by omega⟩ = (treeProtocol T).transcript x xy0.2 ⟨n, by omega⟩
                    by_cases hnev : n % 2 = 0
                    · rw [treeProtocol_transcript_alice x (liftY g0) ⟨n, by omega⟩ hnev,
                        treeProtocol_transcript_alice x xy0.2 ⟨n, by omega⟩ hnev, hprev]
                    · have hnodd : n % 2 = 1 := by omega
                      rw [treeProtocol_transcript_bob x (liftY g0) ⟨n, by omega⟩ hnodd,
                        treeProtocol_transcript_bob x xy0.2 ⟨n, by omega⟩ hnodd, hprev]
                      let u : TreeNode T 1 := ⟨⟨⟨n, by omega⟩, hnodd⟩, (treeProtocol T).prefix x xy0.2 n (Nat.le_of_succ_le hn |>.trans m.isLt)⟩
                      have hnot : u ∉ Sub := by
                        simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                        intro hgt; dsimp [u] at hgt; omega
                      change (treeLabelsEquiv T 1 (liftY g0)) u = xy0.2.labels u
                      simp [liftY, hnot]
              have hEq0 := (hrect' x xy0.2).mpr ⟨hx, ((hrect' xy0.1 xy0.2).mp hxy0).2⟩
              have hv0 : (treeProtocol T).prefix x xy0.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq0
              have hb0 : (treeProtocol T).transcript x xy0.2 m = b := congrArg (fun q => q.1.2) hEq0
              change pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩ ∈ childSubtreeNodes T 1 m v b
              rw [childSubtreeNodes, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, hkm, ?_, ?_⟩
              · have h1 := (treeProtocol T).prefix_castLE x (liftY g0) m.isLt le_rfl (Fin.last m.val)
                have h2 := (treeProtocol T).prefix_castLE x xy0.2 m.isLt le_rfl (Fin.last m.val)
                have h3 := congrFun (hp0_pref (m.val + 1) le_rfl) (Fin.last m.val)
                change (treeProtocol T).transcript x (liftY g0) ⟨m.val, lt_trans hkm k.1.isLt⟩ = b
                rw [show (⟨m.val, lt_trans hkm k.1.isLt⟩ : Fin T) = (Fin.last m.val).castLE m.isLt from Fin.ext rfl]
                exact h1.trans (h3.trans (h2.symm.trans hb0))
              · intro i
                have h1 := (treeProtocol T).prefix_castLE x (liftY g0) m.isLt.le le_rfl i
                have h3 := congrFun (hp0_pref m.val (Nat.le_succ _)) i
                change (treeProtocol T).transcript x (liftY g0) ⟨i.val, lt_trans (lt_trans i.isLt hkm) k.1.isLt⟩ = v i
                rw [show (⟨i.val, lt_trans (lt_trans i.isLt hkm) k.1.isLt⟩ : Fin T) = i.castLE m.isLt.le from Fin.ext rfl]
                exact h1.trans (h3.trans (congrFun hv0 i))⟩
        have hPSet_card : PSet.card = O_m.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro k₁ k₂ heq; exact Subtype.ext (congrArg (fun u : Sub => u.1.1.1) heq)
        let rest : Finset Sub := Finset.univ \ PSet
        have hrest_card : rest.card = Sub.card - O_m.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hPSet_card]
        have hinj_rest : Set.InjOn (fun (gSub : Sub → Bool) (u : rest) => gSub u.1)
            (Finset.univ.filter fun gSub : Sub → Bool => f_x gSub = w) := by
          intro g₁ hg₁ g₂ hg₂ hEq_rest
          have hp1 := hsame_p g₁ (Finset.mem_filter.mp hg₁).2
          have hp2 := hsame_p g₂ (Finset.mem_filter.mp hg₂).2
          funext u
          by_cases hu : u ∈ PSet
          · rcases Finset.mem_image.mp hu with ⟨k, _, hu_eq⟩
            have hmem_p : pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩ ∈ Sub := by
              have := u.2; rwa [← hu_eq] at this
            have h1 : g₁ u = p0 k.1 := by
              rw [← hu_eq]
              have hpref_eq : (treeProtocol T).prefix x (liftY g₁) k.1.val k.1.isLt.le =
                  earlierBits p0 k.1 := by
                funext j; rw [← hp1]; exact ((treeProtocol T).prefix_castLE x (liftY g₁) k.1.isLt.le le_rfl j).symm
              have htr := treeProtocol_transcript_bob x (liftY g₁) k.1 (Finset.mem_filter.mp k.2).2.2
              rw [hp1, hpref_eq] at htr
              rw [htr]; symm; change (treeLabelsEquiv T 1 (liftY g₁)) (pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩) = _
              simp [liftY, hmem_p]
            have h2 : g₂ u = p0 k.1 := by
              rw [← hu_eq]
              have hpref_eq : (treeProtocol T).prefix x (liftY g₂) k.1.val k.1.isLt.le =
                  earlierBits p0 k.1 := by
                funext j; rw [← hp2]; exact ((treeProtocol T).prefix_castLE x (liftY g₂) k.1.isLt.le le_rfl j).symm
              have htr := treeProtocol_transcript_bob x (liftY g₂) k.1 (Finset.mem_filter.mp k.2).2.2
              rw [hp2, hpref_eq] at htr
              rw [htr]; symm; change (treeLabelsEquiv T 1 (liftY g₂)) (pathNode p0 ⟨k.1, (Finset.mem_filter.mp k.2).2.2⟩) = _
              simp [liftY, hmem_p]
            exact h1.trans h2.symm
          · exact congrFun hEq_rest ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩
        have hle := Finset.card_le_card_of_injOn (fun (gSub : Sub → Bool) (u : rest) => gSub u.1)
          (fun _ _ => Finset.mem_univ _) hinj_rest
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest_card] at hle
        exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hsh := shannonEntropy_le_map_add_log2_fiber Q f_x (2 ^ (Sub.card - O_m.card))
      (Nat.one_le_pow _ 2 (by norm_num)) (fun w => by convert hfiber w)
    rw [hmap_eq, logb_two_pow_nat] at hsh
    rw [Nat.cast_sub hO_le_Sub] at hsh
    linarith
  have havg : (O_m.card : ℝ) - condEntropy (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)) ≤
      subtreeDeficitY s m b t v π := by
    have hcond_eq : condEntropy (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)) =
        distExpect (uniformOn A' hA') (fun x =>
          shannonEntropy ((uniformOn B hB).map fun y => fun k : O_m => (treeProtocol T).transcript x y k.1)) := by
      rw [condEntropy_eq_expect, probDist_map_snd]
      have hPfst : P.map Prod.fst = uniformOn A' hA' := by
        rw [hP_prod, show (Prod.fst : TreeInput T 0 × TreeInput T 1 → TreeInput T 0) = fun xy => id xy.1 from rfl,
          prod_map_fst, probDist_map_id]
      rw [hPfst]; unfold distExpect
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ A'
      · congr 1; apply congrArg shannonEntropy
        have hpos_x : 0 < (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)).snd.pmf x := by
          rw [probDist_map_snd, hPfst]; simp [uniformOn, hx]; exact hA'
        apply probDist_eq_of_pmf'; intro w
        rw [condDist_pmf _ hpos_x, probDist_map_snd, hPfst]
        simp only [ProbDist.map, hP_prod, ProbDist.prod, Fintype.sum_prod_type_right]
        have h1 : ∀ y : TreeInput T 1,
            (∑ x' : TreeInput T 0, if ((fun k : O_m => (treeProtocol T).transcript x' y k.1), x') = (w, x) then
              (uniformOn A' hA').pmf x' * (uniformOn B hB).pmf y else 0) =
            (uniformOn A' hA').pmf x *
              (if (fun k : O_m => (treeProtocol T).transcript x y k.1) = w then (uniformOn B hB).pmf y else 0) := by
          intro y; rw [Finset.sum_eq_single x]
          · by_cases hw : (fun k : O_m => (treeProtocol T).transcript x y k.1) = w <;> simp [hw]
          · intro x' _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).2)]
          · simp
        simp_rw [h1, ← Finset.mul_sum]
        have hxpos : (uniformOn A' hA').pmf x ≠ 0 := by
          simp only [uniformOn, hx, ↓reduceIte]
          exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hA'.card_pos.ne')
        rw [mul_div_cancel_left₀ _ hxpos]
        apply Finset.sum_congr rfl; intro y _
        by_cases hw : (fun k : O_m => (treeProtocol T).transcript x y k.1) = w <;> simp [hw]
      · simp [uniformOn, hx]
    rw [hcond_eq]
    calc (O_m.card : ℝ) - distExpect (uniformOn A' hA') (fun x =>
            shannonEntropy ((uniformOn B hB).map fun y => fun k : O_m => (treeProtocol T).transcript x y k.1))
        = distExpect (uniformOn A' hA') (fun x =>
            (O_m.card : ℝ) - shannonEntropy ((uniformOn B hB).map fun y => fun k : O_m => (treeProtocol T).transcript x y k.1)) := by
          rw [distExpect_sub, distExpect_const]
      _ ≤ distExpect (uniformOn A' hA') (fun _ => subtreeDeficitY s m b t v π) := by
          unfold distExpect; apply Finset.sum_le_sum; intro x _
          by_cases hx : x ∈ A'
          · exact mul_le_mul_of_nonneg_left (hfor_x x hx) (ProbDist.nonneg _ _)
          · simp [uniformOn, hx]
      _ = subtreeDeficitY s m b t v π := distExpect_const _ _
  have hchain : condEntropy (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)) =
      ∑ k ∈ O_m, distExpect P (fun xy =>
        bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
    have hbi : condEntropy (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)) =
        condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.1)) := by
      have h1 := condEntropy_pair (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.1)))
      have h2 := condEntropy_pair (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)))
      have hdet1 : condEntropy (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.1))) = 0 := by
        have h := condEntropy_det_zero (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, xy.1))
          (fun (q : (Fin T → Bool) × TreeInput T 0) (k : O_m) => q.1 k.1)
        rw [probDist_map_map] at h; exact h
      let reconP : ((O_m → Bool) × TreeInput T 0) → (Fin T → Bool) := fun wx => reconGoY m v b wx.1 wx.2 T le_rfl
      have hrecon_eq : ∀ xy, P.pmf xy ≠ 0 →
          reconP ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1) = (treeProtocol T).prefix xy.1 xy.2 T le_rfl := by
        intro xy hnz
        have hmem : xy.1 ∈ A' ∧ xy.2 ∈ B := by
          rw [hP_prod] at hnz; simp only [ProbDist.prod, uniformOn] at hnz
          by_contra hnot; apply hnz; by_cases hx : xy.1 ∈ A' <;> by_cases hy : xy.2 ∈ B <;> simp_all
        have hEq := (hrect' xy.1 xy.2).mpr hmem
        have hv_eq : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq
        have hb_eq : (treeProtocol T).transcript xy.1 xy.2 m = b := congrArg (fun q => q.1.2) hEq
        have hgen : ∀ (n : ℕ) (hn : n ≤ T),
            reconGoY m v b (fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1) xy.1 n hn =
            (treeProtocol T).prefix xy.1 xy.2 n hn := by
          intro n; induction n with
          | zero => intro _; funext j; exact Fin.elim0 j
          | succ n ihn =>
            intro hn
            have hprev := ihn (Nat.le_of_succ_le hn)
            funext j
            by_cases hlt : j.val < n
            · have h1 := (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ n) hn ⟨j.val, hlt⟩
              have hj : (⟨j.val, hlt⟩ : Fin n).castLE (Nat.le_succ n) = j := Fin.ext rfl
              rw [hj] at h1; rw [h1]
              have hj2 : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
              conv_lhs => rw [hj2]
              simp only [reconGoY, Fin.snoc_castSucc]; exact congrFun hprev ⟨j.val, hlt⟩
            · have hj : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
              rw [hj]; simp only [reconGoY, Fin.snoc_last]
              split_ifs with h1 h2 h3
              · rw [← hv_eq]
                exact (treeProtocol T).prefix_castLE xy.1 xy.2 (show n + 1 ≤ m.val by omega) m.isLt.le (Fin.last n)
              · have hmeq : (⟨n, hn⟩ : Fin T) = m := Fin.ext h2
                rw [← hb_eq, ← hmeq]
                exact (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
              · have hc := (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
                rw [← hc]
                change xy.1.labels ⟨⟨⟨n, hn⟩, h3⟩, reconGoY m v b (fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1) xy.1 n (Nat.le_of_succ_le hn)⟩ =
                  (treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩
                rw [treeProtocol_transcript_alice xy.1 xy.2 ⟨n, hn⟩ h3, hprev]
              · exact (treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)
        exact hgen T le_rfl
      have hdet2 : condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 T le_rfl, ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1))) = 0 := by
        have h := condEntropy_det_zero (P.map fun xy => ((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), xy.1)) reconP
        rw [probDist_map_map] at h
        convert h using 2
        apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map]
        apply Finset.sum_congr rfl; intro xy _
        by_cases hnz : P.pmf xy = 0
        · simp [hnz]
        · simp [hrecon_eq xy hnz]
      have hswap := condEntropy_map_equiv_fst
        (P.map fun xy => (((fun k : O_m => (treeProtocol T).transcript xy.1 xy.2 k.1), (treeProtocol T).prefix xy.1 xy.2 T le_rfl), xy.1))
        (Equiv.prodComm (O_m → Bool) (Fin T → Bool))
      simp_rw [probDist_map_map] at h1 h2 hswap
      simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at h1 h2 hswap
      linarith
    rw [hbi]
    have hchainP : ∀ (n : ℕ) (hn : n ≤ T),
        condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn, xy.1)) =
        ∑ k ∈ O_m.filter (fun k : Fin T => k.val < n),
          distExpect P (fun xy =>
            bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
      intro n; induction n with
      | zero =>
        intro hn
        have hfilt : O_m.filter (fun k : Fin T => k.val < 0) = ∅ := by ext k; simp
        rw [hfilt, Finset.sum_empty]
        have hdet := condEntropy_det_zero (P.map Prod.fst) (fun _ => (Fin.elim0 : Fin 0 → Bool))
        rw [probDist_map_map] at hdet
        exact (congrArg condEntropy (congrArg (fun f => ProbDist.map f _)
        (funext fun xy => Prod.ext (funext fun j => Fin.elim0 j) rfl))).trans hdet
      | succ n ihn =>
        intro hn
        have hn0 : n ≤ T := Nat.le_of_succ_le hn
        let eSnoc : (Fin (n + 1) → Bool) ≃ ((Fin n → Bool) × Bool) :=
          { toFun := fun f => (fun j => f j.castSucc, f (Fin.last n))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun f => by funext j; exact Fin.snoc_init_self f |> fun h => congrFun h j
            right_inv := fun ⟨f, b⟩ => Prod.ext (by funext j; simp) (by simp) }
        have hsplit : condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 (n + 1) hn, xy.1)) =
            condEntropy (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1)) +
            condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1))) := by
          rw [← condEntropy_map_equiv_fst _ eSnoc, probDist_map_map]
          have hpair := condEntropy_pair (P.map fun xy =>
            ((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩, ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1)))
          have hswap := condEntropy_map_equiv_fst
            (P.map fun xy => (((treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩, (treeProtocol T).prefix xy.1 xy.2 n hn0), xy.1))
            (Equiv.prodComm Bool (Fin n → Bool))
          simp_rw [probDist_map_map] at hpair hswap
          have hmap_eq : (P.map fun xy => (eSnoc ((treeProtocol T).prefix xy.1 xy.2 (n + 1) hn), xy.1)) =
              (P.map fun xy => (((treeProtocol T).prefix xy.1 xy.2 n hn0, (treeProtocol T).transcript xy.1 xy.2 ⟨n, hn⟩), xy.1)) := by
            congr 1; funext xy; simp only [eSnoc, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
            refine ⟨funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 (Nat.le_succ n) hn j,
              ((treeProtocol T).prefix_castLE xy.1 xy.2 hn le_rfl (Fin.last n)).symm⟩
          simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hpair hswap ⊢; rw [hmap_eq]; linarith
        rw [hsplit, ihn hn0]
        let k0 : Fin T := ⟨n, hn⟩
        by_cases hk0 : k0 ∈ O_m
        · have hnm : m.val < n := (Finset.mem_filter.mp hk0).2.1
          have hnodd : n % 2 = 1 := (Finset.mem_filter.mp hk0).2.2
          have hne0 : ¬ (n % 2 = 0) := by omega
          have hterm_eq : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k0,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1))) =
              distExpect P (fun xy =>
                bitCondEntropy s k0 t ((treeProtocol T).prefix xy.1 xy.2 n hn0) (transcriptBefore s t xy)) := by
            rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
            unfold distExpect
            apply Finset.sum_congr rfl; intro xy _
            by_cases hP0 : P.pmf xy = 0
            · simp [hP0]
            · apply congrArg (P.pmf xy * ·); unfold bitCondEntropy; apply congrArg shannonEntropy
              have hmem : xy.1 ∈ A' ∧ xy.2 ∈ B := by
                rw [hP_prod] at hP0; simp only [ProbDist.prod, uniformOn] at hP0
                by_contra hnot; apply hP0; by_cases hx : xy.1 ∈ A' <;> by_cases hy : xy.2 ∈ B <;> simp_all
              have hEq_xy := (hrect' xy.1 xy.2).mpr hmem
              have hπ_xy : transcriptBefore s t xy = π := congrArg Prod.snd hEq_xy
              set vn := (treeProtocol T).prefix xy.1 xy.2 n hn0
              obtain ⟨An, Bn, hrect_n⟩ := treeLaw_prefix_rect s n hn0 t vn π
              have hAn : An.Nonempty := ⟨xy.1, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).1⟩
              have hBn : Bn.Nonempty := ⟨xy.2, ((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).2⟩
              have hBn_sub : Bn ⊆ B := by
                intro y hy
                have hEq := (hrect_n xy.1 y).mpr ⟨((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).1, hy⟩
                have hEq1 : (treeProtocol T).prefix xy.1 y n hn0 = vn := congrArg Prod.fst hEq
                have hEq2 : transcriptBefore s t (xy.1, y) = π := congrArg Prod.snd hEq
                have hp : (treeProtocol T).prefix xy.1 y m.val m.isLt.le = v := by
                  funext j
                  have h1 := (treeProtocol T).prefix_castLE xy.1 y (show m.val ≤ n by omega) hn0 j
                  have h2 := (treeProtocol T).prefix_castLE xy.1 xy.2 (show m.val ≤ n by omega) hn0 j
                  rw [hEq1] at h1
                  exact h1.symm.trans (h2.trans (congrFun (congrArg (fun q => q.1.1) hEq_xy) j))
                exact ((hrect xy.1 y).mp (Prod.ext hp hEq2)).2
              have hBn_iff : ∀ y, y ∈ Bn ↔ y ∈ B ∧ (treeProtocol T).prefix xy.1 y n hn0 = vn := by
                intro y; constructor
                · intro hy
                  exact ⟨hBn_sub hy, congrArg Prod.fst ((hrect_n xy.1 y).mpr ⟨((hrect_n xy.1 xy.2).mp (Prod.ext rfl hπ_xy)).1, hy⟩)⟩
                · rintro ⟨hy, hp⟩
                  have hπy : transcriptBefore s t (xy.1, y) = π := congrArg Prod.snd ((hrect xy.1 y).mpr ⟨(Finset.mem_filter.mp hmem.1).1, hy⟩)
                  exact ((hrect_n xy.1 y).mp (Prod.ext hp hπy)).2
              let u0 : TreeNode T 1 := ⟨⟨k0, hnodd⟩, vn⟩
              have hRHS_eq : condDist ((treeLaw T).map fun xy' =>
                  ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                   ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))) (vn, transcriptBefore s t xy) =
                  (uniformOn Bn hBn).map (fun y => y.labels u0) := by
                rw [hπ_xy, ← condDist_treeLaw_snd s n hn0 t vn π An Bn hAn hBn hrect_n (fun y => y.labels u0)]
                have hpos1 : 0 < ((treeLaw T).map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                    ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))).snd.pmf (vn, π) := by
                  rw [probDist_map_snd]
                  have hrect_pos := (uniform_prod_cond_rectangle (fun xy' => ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy')) (vn, π) An Bn hrect_n hAn hBn).1
                  rwa [probDist_map_snd] at hrect_pos
                have hpos2 : 0 < ((treeLaw T).map fun xy' => (xy'.2.labels u0,
                    ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy'))).snd.pmf (vn, π) := by
                  rw [probDist_map_snd]; rw [probDist_map_snd] at hpos1; exact hpos1
                apply probDist_eq_of_pmf'; intro bit
                rw [condDist_pmf _ hpos1, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
                congr 1; simp only [ProbDist.map]
                apply Finset.sum_congr rfl; intro xy' _
                by_cases hEq : ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, transcriptBefore s t xy') = (vn, π)
                · have hp : (treeProtocol T).prefix xy'.1 xy'.2 n hn0 = vn := congrArg Prod.fst hEq
                  have hb : (treeProtocol T).transcript xy'.1 xy'.2 k0 = xy'.2.labels u0 := by
                    rw [treeProtocol_transcript_bob xy'.1 xy'.2 k0 hnodd]; dsimp only [k0, u0]; rw [hp]
                  simp [hEq, hb]
                · simp [hEq]
              rw [hRHS_eq]
              have hposL : 0 < (P.map fun xy' => ((treeProtocol T).transcript xy'.1 xy'.2 k0,
                  ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, xy'.1))).snd.pmf (vn, xy.1) := by
                rw [probDist_map_snd]
                have hPpos : 0 < P.pmf xy := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hP0)
                exact lt_of_lt_of_le hPpos (probDist_map_pmf_ge P (fun xy' => ((treeProtocol T).prefix xy'.1 xy'.2 n hn0, xy'.1)) xy)
              apply probDist_eq_of_pmf'; intro bit
              rw [condDist_pmf _ hposL, probDist_map_snd]
              simp only [ProbDist.map, hP_prod, ProbDist.prod, Fintype.sum_prod_type_right]
              have hden : (∑ y : TreeInput T 1, ∑ x : TreeInput T 0,
                  if ((treeProtocol T).prefix x y n hn0, x) = (vn, xy.1) then
                    (uniformOn A' hA').pmf x * (uniformOn B hB).pmf y else 0) =
                  (uniformOn A' hA').pmf xy.1 * ((Bn.card : ℝ) / (B.card : ℝ)) := by
                have h1 : ∀ y, (∑ x : TreeInput T 0, if ((treeProtocol T).prefix x y n hn0, x) = (vn, xy.1) then
                    (uniformOn A' hA').pmf x * (uniformOn B hB).pmf y else 0) =
                    (uniformOn A' hA').pmf xy.1 * (if y ∈ Bn then (1 : ℝ) / (B.card : ℝ) else 0) := by
                  intro y; rw [Finset.sum_eq_single xy.1]
                  · simp only [Prod.mk.injEq, and_true, uniformOn, hBn_iff]
                    by_cases hy : y ∈ B <;> by_cases hp : (treeProtocol T).prefix xy.1 y n hn0 = vn <;> simp [hy, hp]
                  · intro x _ hne; rw [if_neg (fun h => hne (Prod.mk.inj h).2)]
                  · simp
                simp_rw [h1, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              have hnum : (∑ y : TreeInput T 1, ∑ x : TreeInput T 0,
                  if ((treeProtocol T).transcript x y k0, ((treeProtocol T).prefix x y n hn0, x)) = (bit, (vn, xy.1)) then
                    (uniformOn A' hA').pmf x * (uniformOn B hB).pmf y else 0) =
                  (uniformOn A' hA').pmf xy.1 * (((Bn.filter fun y => y.labels u0 = bit).card : ℝ) / (B.card : ℝ)) := by
                have h1 : ∀ y, (∑ x : TreeInput T 0, if ((treeProtocol T).transcript x y k0, ((treeProtocol T).prefix x y n hn0, x)) = (bit, (vn, xy.1)) then
                    (uniformOn A' hA').pmf x * (uniformOn B hB).pmf y else 0) =
                    (uniformOn A' hA').pmf xy.1 * (if y ∈ Bn.filter (fun y => y.labels u0 = bit) then (1 : ℝ) / (B.card : ℝ) else 0) := by
                  intro y; rw [Finset.sum_eq_single xy.1]
                  · simp only [Prod.mk.injEq, and_true, uniformOn, Finset.mem_filter, hBn_iff]
                    by_cases hy : y ∈ B <;> by_cases hp : (treeProtocol T).prefix xy.1 y n hn0 = vn
                    · have hb : (treeProtocol T).transcript xy.1 y k0 = y.labels u0 := by
                        rw [treeProtocol_transcript_bob xy.1 y k0 hnodd]; dsimp only [k0, u0]; rw [hp]
                      by_cases hbit : y.labels u0 = bit <;> simp [hy, hp, hb, hbit]
                    · simp [hy, hp]
                    · simp [hy, hp]
                    · simp [hy, hp]
                  · intro x _ hne; rw [if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).2)]
                  · simp
                simp_rw [h1, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              have hRHS_val : (∑ y : TreeInput T 1, @ite ℝ (y.labels u0 = bit) (Classical.propDecidable _) ((uniformOn Bn hBn).pmf y) 0) =
                  ((Bn.filter fun y => y.labels u0 = bit).card : ℝ) / (Bn.card : ℝ) := by
                have h1 : ∀ y, (@ite ℝ (y.labels u0 = bit) (Classical.propDecidable _) ((uniformOn Bn hBn).pmf y) 0) =
                    if y ∈ Bn.filter (fun y => y.labels u0 = bit) then (1 : ℝ) / (Bn.card : ℝ) else 0 := by
                  intro y; simp only [uniformOn, Finset.mem_filter]
                  by_cases h1 : y.labels u0 = bit <;> by_cases h2 : y ∈ Bn <;> simp [h1, h2]
                rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
              rw [hnum, hden, hRHS_val]
              have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
              have hBnpos : (Bn.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBn.card_pos.ne'
              have hA'pos : (uniformOn A' hA').pmf xy.1 ≠ 0 := by
                simp only [uniformOn, hmem.1, ↓reduceIte]
                exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hA'.card_pos.ne')
              field_simp [hBpos, hBnpos, hA'pos]
          rw [hterm_eq]
          have hfilt : O_m.filter (fun k : Fin T => k.val < n + 1) =
              insert k0 (O_m.filter (fun k : Fin T => k.val < n)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_insert, k0, Fin.ext_iff]
            constructor
            · rintro ⟨hk, hlt⟩; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
              · exact Or.inr ⟨hk, h⟩
              · exact Or.inl h
            · rintro (rfl | ⟨hk, hlt⟩)
              · exact ⟨hk0, Nat.lt_succ_self _⟩
              · exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          rw [hfilt, Finset.sum_insert (by simp [k0]), add_comm]
        · have hzero : condEntropy (P.map fun xy => ((treeProtocol T).transcript xy.1 xy.2 k0,
              ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1))) = 0 := by
            let fdet : ((Fin n → Bool) × TreeInput T 0) → Bool := fun q =>
              if hlt : n < m.val then v ⟨n, hlt⟩
              else if heq : n = m.val then b
              else q.2.labels ⟨⟨k0, by
                have hnot : ¬ (m.val < n ∧ n % 2 = 1) := fun h => hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                dsimp only [k0]; omega⟩, q.1⟩
            have hdet := condEntropy_det_zero (P.map fun xy => ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1)) fdet
            rw [probDist_map_map] at hdet
            convert hdet using 2
            apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map]
            apply Finset.sum_congr rfl; intro xy _
            by_cases hP0 : P.pmf xy = 0
            · simp [hP0]
            · have hmem : xy.1 ∈ A' ∧ xy.2 ∈ B := by
                rw [hP_prod] at hP0; simp only [ProbDist.prod, uniformOn] at hP0
                by_contra hnot; apply hP0; by_cases hx : xy.1 ∈ A' <;> by_cases hy : xy.2 ∈ B <;> simp_all
              have hEq_xy := (hrect' xy.1 xy.2).mpr hmem
              have hbit_eq : fdet ((treeProtocol T).prefix xy.1 xy.2 n hn0, xy.1) =
                  (treeProtocol T).transcript xy.1 xy.2 k0 := by
                dsimp only [fdet]; split_ifs with h1 h2
                · have hv_xy : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hEq_xy
                  rw [← hv_xy]
                  exact ((treeProtocol T).prefix_castLE xy.1 xy.2 m.isLt.le le_rfl ⟨n, h1⟩).symm
                · have hmeq : k0 = m := Fin.ext h2
                  rw [hmeq]; exact (congrArg (fun q => q.1.2) hEq_xy).symm
                · have hev : k0.val % 2 = 0 := by
                    have hnot : ¬ (m.val < n ∧ n % 2 = 1) := fun h => hk0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    dsimp only [k0]; omega
                  exact (treeProtocol_transcript_alice xy.1 xy.2 k0 hev).symm
              simp [hbit_eq]
          rw [hzero, add_zero]
          congr 1; ext k; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hk, hlt⟩; exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
          · rintro ⟨hk, hlt⟩
            refine ⟨hk, ?_⟩
            have hne : k ≠ k0 := fun h => hk0 (h ▸ hk)
            have hval : k.val ≠ n := fun h => hne (Fin.ext h)
            omega
    have hT := hchainP T le_rfl
    have hfiltT : O_m.filter (fun k : Fin T => k.val < T) = O_m := by ext k; simp [k.isLt]
    rw [hfiltT] at hT; exact hT
  rw [hchain] at havg
  calc ∑ k ∈ O_m, (1 - distExpect P (fun xy =>
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)))
      = (O_m.card : ℝ) - ∑ k ∈ O_m, distExpect P (fun xy =>
          bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ subtreeDeficitY s m b t v π := havg

/-! #### Part 5: Stopping times, Optional Stopping, Layer-cake, and Theorem 1 (`thm:noiseless`) -/

/-- Stopping run `hitRun s k η xy ∈ {0, ..., R}`: the least run index `r < R` such that
`H_k(runEnd (r + 1)) ≤ binaryEntropy η`, or `R` if `H_k` never drops to `≤ binaryEntropy η`. -/
noncomputable def hitRun {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1) : ℕ :=
  let R := (computeRuns mask s.schedule).length
  if h : ∃ r : Fin R, bitCondEntropy s k (runEnd mask s.schedule (r.val + 1))
      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule (r.val + 1)) xy) ≤ binaryEntropy η then
    Nat.find (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ r : ℕ, r < R ∧ bitCondEntropy s k (runEnd mask s.schedule (r + 1))
        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) ≤ binaryEntropy η)
  else R

theorem hitRun_le {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1) :
    hitRun s k η xy ≤ (computeRuns mask s.schedule).length := by
  unfold hitRun; dsimp only; split_ifs with h
  · have hex : ∃ r : ℕ, r < (computeRuns mask s.schedule).length ∧
        bitCondEntropy s k (runEnd mask s.schedule (r + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) ≤ binaryEntropy η :=
      ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
    exact (Nat.find_spec hex).1.le
  · exact le_rfl

/-- Characterization of `r < hitRun s k η xy`: for every `j < r`, `H_k(runEnd (j + 1)) > binaryEntropy η`! -/
theorem lt_hitRun_iff {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1)
    {r : ℕ} (hr : r ≤ (computeRuns mask s.schedule).length) :
    r < hitRun s k η xy ↔
      r < (computeRuns mask s.schedule).length ∧
      ∀ j ≤ r, binaryEntropy η < bitCondEntropy s k (runEnd mask s.schedule (j + 1))
        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) := by
  unfold hitRun; dsimp only
  split_ifs with h
  · have hex : ∃ r : ℕ, r < (computeRuns mask s.schedule).length ∧
        bitCondEntropy s k (runEnd mask s.schedule (r + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) ≤ binaryEntropy η :=
      ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
    constructor
    · intro hlt
      refine ⟨lt_of_lt_of_le hlt (Nat.find_spec hex).1.le, fun j hj => ?_⟩
      by_contra hle; push_neg at hle
      have hmin := Nat.find_min hex (lt_of_le_of_lt hj hlt)
      exact hmin ⟨lt_of_le_of_lt hj (lt_of_lt_of_le hlt (Nat.find_spec hex).1.le), hle⟩
    · rintro ⟨hltR, hall⟩
      by_contra hge; push_neg at hge
      have hspec := Nat.find_spec hex
      linarith [hall (Nat.find hex) hge, hspec.2]
  · push_neg at h
    constructor
    · intro hlt; refine ⟨hlt, fun j hj => h ⟨j, lt_of_le_of_lt hj hlt⟩⟩
    · rintro ⟨hlt, _⟩; exact hlt

private theorem hitRun_spec {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1)
    (hlt : hitRun s k η xy < (computeRuns mask s.schedule).length) :
    bitCondEntropy s k (runEnd mask s.schedule (hitRun s k η xy + 1))
      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule (hitRun s k η xy + 1)) xy) ≤ binaryEntropy η := by
  by_cases h : ∃ r : Fin (computeRuns mask s.schedule).length,
      bitCondEntropy s k (runEnd mask s.schedule (r.val + 1))
        ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (r.val + 1)) xy) ≤ binaryEntropy η
  · have hex : ∃ r : ℕ, r < (computeRuns mask s.schedule).length ∧
        bitCondEntropy s k (runEnd mask s.schedule (r + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) ≤ binaryEntropy η :=
      ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
    have hEq : hitRun s k η xy = Nat.find hex := by
      unfold hitRun; dsimp only; exact dif_pos h
    generalize hr : hitRun s k η xy = r
    rw [hr] at hEq; subst hEq
    exact (Nat.find_spec hex).2
  · have hEq : hitRun s k η xy = (computeRuns mask s.schedule).length := by
      unfold hitRun; dsimp only; exact dif_neg h
    omega

/-- If `hitRun s k η xy = r < R`, then run `r` is spoken by the owner of `k` (`decide (k.val % 2 = 1)`). -/
theorem hitRun_speaker {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (xy : TreeInput T 0 × TreeInput T 1)
    (hlt : hitRun s k η xy < (computeRuns mask s.schedule).length) :
    runSpeaker mask s.schedule (hitRun s k η xy) = decide (k.val % 2 = 1) := by
  set r := hitRun s k η xy
  have hle : bitCondEntropy s k (runEnd mask s.schedule (r + 1))
      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) ≤ binaryEntropy η :=
    hitRun_spec s k η xy hlt
  have hgt : binaryEntropy η < bitCondEntropy s k (runEnd mask s.schedule r)
      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule r) xy) := by
    by_cases hr0 : r = 0
    · rw [hr0, runEnd_zero, bitCondEntropy_zero, ← binaryEntropy_half]
      exact binaryEntropy_strictMonoOn ⟨hη0.le, hη1.le⟩ ⟨by norm_num, le_rfl⟩ hη1
    · have hprev : r - 1 < hitRun s k η xy := by omega
      have := ((lt_hitRun_iff s k η xy (by omega)).mp hprev).2 (r - 1) le_rfl
      rwa [show r - 1 + 1 = r by omega] at this
  by_contra hne
  have hopp : runSpeaker mask s.schedule r = !(decide (k.val % 2 = 1)) := by
    cases h1 : runSpeaker mask s.schedule r <;> cases h2 : decide (k.val % 2 = 1) <;> simp_all
  have hinv := bitCondEntropy_invariant_opposite_segment s k (runEnd_mono mask s.schedule (Nat.le_succ r))
    (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hlt t hlo hhi).trans hopp) xy
  linarith

/-- Parity condition for `inversion_count`: if `hitRun i = hitRun j < R`, then `i.val % 2 = j.val % 2`! -/
theorem hitRun_parity {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (xy : TreeInput T 0 × TreeInput T 1)
    (i j : Fin T) (heq : hitRun s i η xy = hitRun s j η xy)
    (hlt : hitRun s i η xy < (computeRuns mask s.schedule).length) :
    i.val % 2 = j.val % 2 := by
  have hi := hitRun_speaker s i hη0 hη1 xy hlt
  have hj := hitRun_speaker s j hη0 hη1 xy (heq ▸ hlt)
  rw [heq] at hi
  have hdec : decide (i.val % 2 = 1) = decide (j.val % 2 = 1) := hi.symm.trans hj
  by_cases hi1 : i.val % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1 <;> simp_all <;> omega

/-- 1-indexed bounded stopping run `stopRun s m η xy := min (hitRun s m η xy + 1) R`.
For every `r < R`, `r < stopRun s m η xy ↔ ∀ j < r, H_m(runEnd (j + 1)) > binaryEntropy η`,
which depends ONLY on `(V_{m-1}, Π_{<runEnd r})`! -/
noncomputable def stopRun {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1) : ℕ :=
  min (hitRun s m η xy + 1) (computeRuns mask s.schedule).length

theorem stopRun_le {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1) :
    stopRun s m η xy ≤ (computeRuns mask s.schedule).length :=
  min_le_right _ _

/-- Key measurability characterization: for `r < R`, `r < stopRun s m η xy` iff
`∀ j < r, H_m(runEnd (j + 1)) > binaryEntropy η`. -/
theorem lt_stopRun_iff {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (η : ℝ) (xy : TreeInput T 0 × TreeInput T 1)
    {r : ℕ} (hr : r < (computeRuns mask s.schedule).length) :
    r < stopRun s m η xy ↔
      ∀ j < r, binaryEntropy η < bitCondEntropy s m (runEnd mask s.schedule (j + 1))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) := by
  unfold stopRun
  rw [lt_min_iff]
  have h1 : r < hitRun s m η xy + 1 ↔ r ≤ hitRun s m η xy := Nat.lt_succ_iff
  rw [h1, and_iff_left hr]
  cases r with
  | zero => simp
  | succ r =>
    have h2 : r + 1 ≤ hitRun s m η xy ↔ r < hitRun s m η xy := Nat.succ_le_iff
    rw [h2, lt_hitRun_iff s m η xy (by omega)]
    constructor
    · rintro ⟨_, hall⟩ j hj; exact hall j (Nat.le_of_lt_succ hj)
    · intro hall; exact ⟨by omega, fun j hj => hall j (Nat.lt_succ_of_le hj)⟩

/-- Whenever `r < stopRun s m η xy` (with `r < R` and `η ∈ (0, 1/2)`), at the START of run `r`
we have `binaryEntropy η < H_m(runEnd r)`, hence `η < min(q_m(runEnd r), 1 - q_m(runEnd r))`! -/
theorem eta_lt_min_prob_of_lt_stopRun {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (xy : TreeInput T 0 × TreeInput T 1) {r : ℕ}
    (hr : r < (computeRuns mask s.schedule).length) (hlt : r < stopRun s m η xy) :
    η < min (bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule r) xy))
            (1 - bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule r) xy)) := by
  have hH_gt : binaryEntropy η < bitCondEntropy s m (runEnd mask s.schedule r)
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule r) xy) := by
    cases r with
    | zero =>
      rw [runEnd_zero, bitCondEntropy_zero, ← binaryEntropy_half]
      exact binaryEntropy_strictMonoOn ⟨hη0.le, hη1.le⟩ ⟨by norm_num, le_rfl⟩ hη1
    | succ r =>
      exact ((lt_stopRun_iff s m η xy hr).mp hlt) r (Nat.lt_succ_self r)
  set q := bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule r) xy)
  have hq0 : 0 ≤ q := ProbDist.nonneg _ _
  have hq1 : q ≤ 1 := by
    have hsum := (condDist ((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 m,
       ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy')))
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy)).sum_one
    rw [Fintype.sum_bool] at hsum
    have hnn := ProbDist.nonneg (condDist ((treeLaw T).map fun xy' =>
      ((treeProtocol T).transcript xy'.1 xy'.2 m,
       ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy')))
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy)) false
    change q + _ = 1 at hsum
    linarith
  set Q := min q (1 - q)
  have hQ0 : 0 ≤ Q := le_min hq0 (by linarith)
  have hQ1 : Q ≤ 1 / 2 := by
    change min q (1 - q) ≤ 1 / 2
    rcases le_total q (1 - q) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hHQ : binaryEntropy Q = bitCondEntropy s m (runEnd mask s.schedule r)
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule r) xy) := by
    rw [bitCondEntropy_eq_binaryEntropy]
    change binaryEntropy (min q (1 - q)) = binaryEntropy q
    rcases le_total q (1 - q) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, binaryEntropy_symm]
  by_contra hle; push_neg at hle
  have hmono := binaryEntropy_strictMonoOn.monotoneOn ⟨hQ0, hQ1⟩ ⟨hη0.le, hη1.le⟩ hle
  linarith

/-- **Optional Stopping for `bitCondEntropy`:** for `m < k` and any `η ∈ (0, 1/2)`,
`E[H_k(runEnd (stopRun m)) * 1_{hitRun k < hitRun m}] ≤ binaryEntropy η * Pr[hitRun k < hitRun m]`. -/
theorem optional_stopping_inversion {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {m k : Fin T} (hmk : m < k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) ≤
    binaryEntropy η * distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then 1 else 0) := by
  set R := (computeRuns mask s.schedule).length
  have htel : ∀ xy : TreeInput T 0 × TreeInput T 1,
      (if hitRun s k η xy < hitRun s m η xy then
        bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) =
      (if hitRun s k η xy < hitRun s m η xy then
        bitCondEntropy s k (runEnd mask s.schedule (hitRun s k η xy + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (hitRun s k η xy + 1)) xy)
      else 0) +
      ∑ r ∈ Finset.range R,
        if hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy then
          bitCondEntropy s k (runEnd mask s.schedule (r + 1))
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) -
          bitCondEntropy s k (runEnd mask s.schedule r)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule r) xy)
        else 0 := by
    intro xy
    let f (r : ℕ) : ℝ := bitCondEntropy s k (runEnd mask s.schedule r)
      ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule r) xy)
    by_cases hlt : hitRun s k η xy < hitRun s m η xy
    · simp only [hlt, ↓reduceIte]
      have hst_le : stopRun s m η xy ≤ R := stopRun_le s m η xy
      have hk_le_st : hitRun s k η xy + 1 ≤ stopRun s m η xy := by
        have hm_le := hitRun_le s m η xy
        unfold stopRun; omega
      have hsum : ∑ r ∈ Finset.range R, (if hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy then f (r + 1) - f r else 0) =
          f (stopRun s m η xy) - f (hitRun s k η xy + 1) := by
        have hgen : ∀ (a b : ℕ), a ≤ b → b ≤ R →
            ∑ r ∈ Finset.range R, (if a ≤ r ∧ r < b then f (r + 1) - f r else 0) = f b - f a := by
          intro a b hab hbR
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
          | succ b ihb =>
            by_cases hab' : a ≤ b
            · have hsplit : ∀ r ∈ Finset.range R,
                  (if a ≤ r ∧ r < b + 1 then f (r + 1) - f r else 0) =
                  (if a ≤ r ∧ r < b then f (r + 1) - f r else 0) +
                  (if r = b then f (b + 1) - f b else 0) := by
                intro r _; by_cases hrb : r = b
                · subst hrb; simp [hab']
                · have hiff : (a ≤ r ∧ r < b + 1) ↔ (a ≤ r ∧ r < b) := by omega
                  rw [if_neg hrb, add_zero]; exact if_congr hiff rfl rfl
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ihb hab' (by omega),
                Finset.sum_ite_eq' (Finset.range R) b, if_pos (Finset.mem_range.mpr (by omega))]
              ring
            · have ha_eq : a = b + 1 := by omega
              subst ha_eq
              have h0 : ∀ r ∈ Finset.range R, (if b + 1 ≤ r ∧ r < b + 1 then f (r + 1) - f r else 0) = 0 := by
                intro r _; split_ifs with h; omega; rfl
              rw [Finset.sum_eq_zero h0, sub_self]
        exact hgen (hitRun s k η xy + 1) (stopRun s m η xy) hk_le_st hst_le
      linarith [hsum]
    · simp only [hlt, ↓reduceIte]
      symm; rw [zero_add]; apply Finset.sum_eq_zero; intro r _
      split_ifs with h
      · exfalso; unfold stopRun at h; omega
      · rfl
  simp_rw [htel]
  rw [distExpect_add, distExpect_finset_sum]
  have htel_le : ∑ r ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy then
        bitCondEntropy s k (runEnd mask s.schedule (r + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) -
        bitCondEntropy s k (runEnd mask s.schedule r)
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule r) xy)
      else 0) ≤ 0 := by
    apply Finset.sum_nonpos; intro r hr
    have hrR : r < R := Finset.mem_range.mp hr
    let restr (j : ℕ) (hj : j ≤ r) (π : DeliveredBefore mask (runEnd mask s.schedule r) → Bool) :
        DeliveredBefore mask (runEnd mask s.schedule j) → Bool :=
      fun ⟨d, hd⟩ => π ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hj)⟩
    let E_r (vk : Fin k.val → Bool) (πr : DeliveredBefore mask (runEnd mask s.schedule r) → Bool) : Prop :=
      (∃ j : Fin r, bitCondEntropy s k (runEnd mask s.schedule (j.val + 1)) vk (restr (j.val + 1) j.isLt πr) ≤ binaryEntropy η) ∧
      (∀ j : Fin r, binaryEntropy η < bitCondEntropy s m (runEnd mask s.schedule (j.val + 1))
        (fun i : Fin m.val => vk (Fin.castLE hmk.le i)) (restr (j.val + 1) j.isLt πr))
    have hE_iff : ∀ xy : TreeInput T 0 × TreeInput T 1,
        (hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy) ↔
        E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule r) xy) := by
      intro xy
      have hpref_m : (fun i : Fin m.val => (treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le (Fin.castLE hmk.le i)) =
          (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le :=
        funext fun i => (treeProtocol T).prefix_castLE xy.1 xy.2 hmk.le k.isLt.le i
      have hrestr_eq : ∀ (j : ℕ) (hj : j ≤ r),
          restr j hj (transcriptBefore s (runEnd mask s.schedule r) xy) =
          transcriptBefore s (runEnd mask s.schedule j) xy := fun _ _ => rfl
      rw [lt_stopRun_iff s m η xy hrR]
      constructor
      · rintro ⟨hk_le, hm_all⟩
        refine ⟨⟨⟨hitRun s k η xy, by omega⟩, ?_⟩, fun j => ?_⟩
        · rw [hrestr_eq _ (by omega)]
          exact hitRun_spec s k η xy (by omega)
        · rw [hpref_m, hrestr_eq _ j.isLt]; exact hm_all j.val j.isLt
      · rintro ⟨⟨j, hj⟩, hm_all⟩
        rw [hrestr_eq _ j.isLt] at hj
        refine ⟨?_, fun j' hj' => ?_⟩
        · by_contra hgt; push_neg at hgt
          have hlt : j.val < hitRun s k η xy := by omega
          have := ((lt_hitRun_iff s k η xy (by omega)).mp hlt).2 j.val le_rfl
          linarith
        · have := hm_all ⟨j', hj'⟩; rwa [hpref_m, hrestr_eq _ hj'] at this
    have hrewrite : distExpect (treeLaw T) (fun xy =>
        if hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy then
          bitCondEntropy s k (runEnd mask s.schedule (r + 1))
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) -
          bitCondEntropy s k (runEnd mask s.schedule r)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule r) xy)
        else 0) =
        distExpect (treeLaw T) (fun xy =>
          if E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule r) xy) then
            bitCondEntropy s k (runEnd mask s.schedule (r + 1))
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy)
          else 0) -
        distExpect (treeLaw T) (fun xy =>
          if E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule r) xy) then
            bitCondEntropy s k (runEnd mask s.schedule r)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule r) xy)
          else 0) := by
      rw [← distExpect_sub]; congr 1; funext xy
      by_cases hE : E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (runEnd mask s.schedule r) xy)
      · have hL := (hE_iff xy).mpr hE; simp [hL, hE]
      · have hL : ¬ (hitRun s k η xy + 1 ≤ r ∧ r < stopRun s m η xy) := fun h => hE ((hE_iff xy).mp h)
        rw [if_neg hL, if_neg hE, if_neg hE, sub_self]
    rw [hrewrite, sub_nonpos]
    have hsm := bitCondEntropy_supermartingale s k (runEnd_mono mask s.schedule (Nat.le_succ r)) E_r
    have heq_f : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
        distExpect (treeLaw T) (fun xy => if E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule r) xy) then f xy else 0) =
        distExpect (treeLaw T) (fun xy => @ite ℝ (E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule r) xy)) (Classical.propDecidable _) (f xy) 0) :=
      fun f => congrArg (distExpect (treeLaw T)) (funext fun xy => by
        by_cases h : E_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (runEnd mask s.schedule r) xy) <;> simp [h])
    rw [heq_f, heq_f]; exact hsm
  have hfirst_le : distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        bitCondEntropy s k (runEnd mask s.schedule (hitRun s k η xy + 1))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (hitRun s k η xy + 1)) xy)
      else 0) ≤
      binaryEntropy η * distExpect (treeLaw T) (fun xy =>
        if hitRun s k η xy < hitRun s m η xy then 1 else 0) := by
    rw [← distExpect_const_mul]
    apply distExpect_mono; intro xy
    by_cases hlt : hitRun s k η xy < hitRun s m η xy
    · simp only [hlt, ↓reduceIte, mul_one]
      exact hitRun_spec s k η xy (lt_of_lt_of_le hlt (hitRun_le s m η xy))
    · simp [hlt]
  linarith

/-- Helper: `E[D_{B_m}^X(runEnd (stopRun m η))] ≥ (1 - h_2(η)) * E[#{k > m even : hitRun k < hitRun m}]`. -/
private theorem stopped_deficitX_ge_inversions {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (1 - binaryEntropy η) *
      distExpect (treeLaw T) (fun xy =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
          if hitRun s k η xy < hitRun s m η xy then (1 : ℝ) else 0) ≤
    distExpect (treeLaw T) (fun xy =>
      subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m)
        (runEnd mask s.schedule (stopRun s m η xy))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
  set R := (computeRuns mask s.schedule).length
  -- First, decompose RHS by the value `r = stopRun s m η xy ∈ {0, ..., R}`!
  -- On `{stopRun m = r}`, `stopRun m` is `(V_{m-1}, Π_{<runEnd r})`-measurable!
  have hRHS_ge : ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
      distExpect (treeLaw T) (fun xy =>
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) ≤
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m)
          (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
    rw [← distExpect_finset_sum]
    -- Partition `xy` by `r = stopRun s m η xy ∈ Finset.range (R + 1)`!
    have hpart : ∀ (f : TreeInput T 0 × TreeInput T 1 → ℝ),
        distExpect (treeLaw T) f =
        ∑ r ∈ Finset.range (R + 1), distExpect (treeLaw T) (fun xy => if stopRun s m η xy = r then f xy else 0) := by
      intro f
      rw [← distExpect_finset_sum]; congr 1; funext xy
      rw [Finset.sum_ite_eq (Finset.range (R + 1)) (stopRun s m η xy),
        if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (stopRun_le s m η xy)))]
    rw [hpart, hpart]
    apply Finset.sum_le_sum; intro r hr
    have hrR : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    -- `stopRun s m η xy = r` depends ONLY on `g_r xy := ((prefix m, transcript m), transcriptBefore (runEnd r))`!
    let t_r := runEnd mask s.schedule r
    let g_r := fun xy : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t_r xy)
    have hmeas_r : ∀ xy₁ xy₂, g_r xy₁ = g_r xy₂ → (stopRun s m η xy₁ = r ↔ stopRun s m η xy₂ = r) := by
      intro xy₁ xy₂ hEq
      have hv_eq : (treeProtocol T).prefix xy₁.1 xy₁.2 m.val m.isLt.le = (treeProtocol T).prefix xy₂.1 xy₂.2 m.val m.isLt.le :=
        congrArg (fun q => q.1.1) hEq
      have hπ_eq : ∀ j ≤ r, transcriptBefore s (runEnd mask s.schedule j) xy₁ = transcriptBefore s (runEnd mask s.schedule j) xy₂ := by
        intro j hj; funext ⟨d, hd⟩
        exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hj)⟩
      -- `stopRun = r` iff `(∀ j < r - 1, H_m(j+1) > h_2(η)) ∧ (r = R ∨ H_m(r) ≤ h_2(η))` (for `r ≥ 1`, and false for `r = 0` when `R > 0`)!
      have hchar : ∀ xy, stopRun s m η xy = r ↔
          (∀ j : ℕ, j + 1 < r → binaryEntropy η < bitCondEntropy s m (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy)) ∧
          (r = R ∨ (0 < r ∧ bitCondEntropy s m (runEnd mask s.schedule r)
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s (runEnd mask s.schedule r) xy) ≤ binaryEntropy η)) := by
        intro xy
        cases r with
        | zero =>
          unfold stopRun; constructor
          · intro h; refine ⟨fun _ h' => by omega, Or.inl (by omega)⟩
          · rintro ⟨_, hR | ⟨h0, _⟩⟩; omega; omega
        | succ r' =>
          have hr' : r' < R := by omega
          constructor
          · intro h
            have hlt : r' < stopRun s m η xy := by omega
            have hall := (lt_stopRun_iff s m η xy hr').mp hlt
            refine ⟨fun j hj => hall j (by omega), ?_⟩
            by_cases hR : r' + 1 = R
            · exact Or.inl hR
            · right; refine ⟨Nat.succ_pos _, ?_⟩
              have hnot : ¬ (r' + 1 < stopRun s m η xy) := by omega
              rw [lt_stopRun_iff s m η xy (by omega)] at hnot
              push_neg at hnot
              obtain ⟨j, hj, hle⟩ := hnot
              have hjeq : j = r' := by
                by_contra hne; linarith [hall j (by omega)]
              subst hjeq; exact hle
          · rintro ⟨hall, hR | ⟨_, hle⟩⟩
            · have hlt : r' < stopRun s m η xy := (lt_stopRun_iff s m η xy hr').mpr (fun j hj => hall j (by omega))
              have hle' := stopRun_le s m η xy
              omega
            · have hlt : r' < stopRun s m η xy := (lt_stopRun_iff s m η xy hr').mpr (fun j hj => hall j (by omega))
              by_cases hR' : r' + 1 = R
              · have hle' := stopRun_le s m η xy; omega
              · have hnot : ¬ (r' + 1 < stopRun s m η xy) := by
                  rw [lt_stopRun_iff s m η xy (by omega)]; push_neg; exact ⟨r', Nat.lt_succ_self _, hle⟩
                omega
      rw [hchar xy₁, hchar xy₂, hv_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => by rw [← hπ_eq (j + 1) (by omega)]; exact h1 j hj, ?_⟩
        rcases h2 with hR | ⟨h0, hle⟩
        · exact Or.inl hR
        · exact Or.inr ⟨h0, by rw [← hπ_eq r le_rfl]; exact hle⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => by rw [hπ_eq (j + 1) (by omega)]; exact h1 j hj, ?_⟩
        rcases h2 with hR | ⟨h0, hle⟩
        · exact Or.inl hR
        · exact Or.inr ⟨h0, by rw [hπ_eq r le_rfl]; exact hle⟩
    -- Group both expectations by fibers of `g_r`, and apply `subtreeDeficitX_ge_sum_entropy_drop` on each fiber!
    unfold distExpect
    rw [← Finset.sum_fiberwise_of_maps_to (g := g_r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := g_r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_le_sum; intro ⟨⟨v, b⟩, π⟩ _
    by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g_r xy = ((v, b), π)).Nonempty
    · obtain ⟨xy0, hxy0⟩ := hne
      have hg0 : g_r xy0 = ((v, b), π) := (Finset.mem_filter.mp hxy0).2
      by_cases hst0 : stopRun s m η xy0 = r
      · have hpos : 0 < ((treeLaw T).map g_r).pmf ((v, b), π) := by
          have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
          rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g_r xy0)
        have hstep4a := subtreeDeficitX_ge_sum_entropy_drop s m hm t_r v b π hpos
        have hmul := mul_le_mul_of_nonneg_left hstep4a hpos.le
        -- Identify LHS and RHS with `((treeLaw T).map g_r).pmf ((v, b), π) * ...`!
        have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g_r xy)).snd.pmf ((v, b), π) := by
          rw [probDist_map_snd]; exact hpos
        have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
            ((treeLaw T).map g_r).pmf ((v, b), π) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) f =
            ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)), (treeLaw T).pmf xy * f xy := by
          intro f; unfold distExpect; rw [Finset.mul_sum]
          have hterm : ∀ xy, ((treeLaw T).map g_r).pmf ((v, b), π) *
              ((condDist ((treeLaw T).map fun xy' => (xy', g_r xy')) ((v, b), π)).pmf xy * f xy) =
              if g_r xy = ((v, b), π) then (treeLaw T).pmf xy * f xy else 0 := by
            intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy' => (xy', g_r xy')).pmf (xy, ((v, b), π)) =
                if g_r xy = ((v, b), π) then (treeLaw T).pmf xy else 0 := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
              · simp
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; by_cases hEq : g_r xy = ((v, b), π)
            · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
            · simp [hEq]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hLHS_eq : ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)),
            (treeLaw T).pmf xy * (if stopRun s m η xy = r then
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
                (1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) else 0) =
            ((treeLaw T).map g_r).pmf ((v, b), π) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
                (1 - distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) (fun xy =>
                  bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) := by
          have h1 : distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π))
              (fun xy => ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
                (1 - bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 0),
                (1 - distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) (fun xy =>
                  bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) := by
            rw [distExpect_finset_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [distExpect_sub, distExpect_const]
          rw [← h1, hfib_sum]
          apply Finset.sum_congr rfl; intro xy hxy
          have hg : g_r xy = ((v, b), π) := (Finset.mem_filter.mp hxy).2
          have hst : stopRun s m η xy = r := (hmeas_r xy xy0 (hg.trans hg0.symm)).mpr hst0
          generalize hst' : stopRun s m η xy = r'
          rw [hst'] at hst; subst hst; simp [t_r]
        have hRHS_eq : ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)),
            (treeLaw T).pmf xy * (if stopRun s m η xy = r then
              subtreeDeficitX s m ((treeProtocol T).transcript xy.1 xy.2 m)
                (runEnd mask s.schedule (stopRun s m η xy))
                ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy) else 0) =
            ((treeLaw T).map g_r).pmf ((v, b), π) * subtreeDeficitX s m b t_r v π := by
          have h1 : ((treeLaw T).map g_r).pmf ((v, b), π) * subtreeDeficitX s m b t_r v π =
              ((treeLaw T).map g_r).pmf ((v, b), π) *
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π))
                  (fun _ => subtreeDeficitX s m b t_r v π) := by
            rw [distExpect_const]
          rw [h1, hfib_sum]
          apply Finset.sum_congr rfl; intro xy hxy
          have hg : g_r xy = ((v, b), π) := (Finset.mem_filter.mp hxy).2
          have hst : stopRun s m η xy = r := (hmeas_r xy xy0 (hg.trans hg0.symm)).mpr hst0
          have hv : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hg
          have hb : (treeProtocol T).transcript xy.1 xy.2 m = b := congrArg (fun q => q.1.2) hg
          have hπ : transcriptBefore s t_r xy = π := congrArg Prod.snd hg
          generalize hst' : stopRun s m η xy = r'
          rw [hst'] at hst; subst hst; simp [t_r, hv, hb, hπ]
        rw [hLHS_eq, hRHS_eq]; exact hmul
      · refine le_of_eq (Eq.trans (Finset.sum_eq_zero fun xy hxy => ?_) (Finset.sum_eq_zero fun xy hxy => ?_).symm)
        · have hst : stopRun s m η xy ≠ r := fun h => hst0 ((hmeas_r xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
          simp [hst]
        · have hst : stopRun s m η xy ≠ r := fun h => hst0 ((hmeas_r xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
          simp [hst]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  refine le_trans ?_ hRHS_ge
  rw [distExpect_finset_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k hk
  have hmk : m < k := (Finset.mem_filter.mp hk).2.1
  have host := optional_stopping_inversion s hmk hη0 hη1
  have hle : distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) ≤
      distExpect (treeLaw T) (fun xy =>
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
    apply distExpect_mono; intro xy
    by_cases hlt : hitRun s k η xy < hitRun s m η xy
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, sub_nonneg]; exact bitCondEntropy_le_one s k _ _ _
  refine le_trans ?_ hle
  have hsub : distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) =
      distExpect (treeLaw T) (fun xy => if hitRun s k η xy < hitRun s m η xy then (1 : ℝ) else 0) -
      distExpect (treeLaw T) (fun xy =>
        if hitRun s k η xy < hitRun s m η xy then
          bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
        else 0) := by
    rw [← distExpect_sub]; congr 1; funext xy; split_ifs <;> ring
  rw [hsub]; linarith

/-- Symmetric version for Bob's `subtreeDeficitY` at Alice's move `m` (`m.val % 2 = 0`). -/
private theorem stopped_deficitY_ge_inversions {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 0) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (1 - binaryEntropy η) *
      distExpect (treeLaw T) (fun xy =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
          if hitRun s k η xy < hitRun s m η xy then (1 : ℝ) else 0) ≤
    distExpect (treeLaw T) (fun xy =>
      subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m)
        (runEnd mask s.schedule (stopRun s m η xy))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
  set R := (computeRuns mask s.schedule).length
  have hRHS_ge : ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
      distExpect (treeLaw T) (fun xy =>
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) ≤
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m)
          (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
    rw [← distExpect_finset_sum]
    have hpart : ∀ (f : TreeInput T 0 × TreeInput T 1 → ℝ),
        distExpect (treeLaw T) f =
        ∑ r ∈ Finset.range (R + 1), distExpect (treeLaw T) (fun xy => if stopRun s m η xy = r then f xy else 0) := by
      intro f; rw [← distExpect_finset_sum]; congr 1; funext xy
      rw [Finset.sum_ite_eq (Finset.range (R + 1)) (stopRun s m η xy),
        if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (stopRun_le s m η xy)))]
    rw [hpart, hpart]
    apply Finset.sum_le_sum; intro r hr
    have hrR : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    let t_r := runEnd mask s.schedule r
    let g_r := fun xy : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, (treeProtocol T).transcript xy.1 xy.2 m),
       transcriptBefore s t_r xy)
    have hmeas_r : ∀ xy₁ xy₂, g_r xy₁ = g_r xy₂ → (stopRun s m η xy₁ = r ↔ stopRun s m η xy₂ = r) := by
      intro xy₁ xy₂ hEq
      have hv_eq : (treeProtocol T).prefix xy₁.1 xy₁.2 m.val m.isLt.le = (treeProtocol T).prefix xy₂.1 xy₂.2 m.val m.isLt.le :=
        congrArg (fun q => q.1.1) hEq
      have hπ_eq : ∀ j ≤ r, transcriptBefore s (runEnd mask s.schedule j) xy₁ = transcriptBefore s (runEnd mask s.schedule j) xy₂ := by
        intro j hj; funext ⟨d, hd⟩
        exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hj)⟩
      have hchar : ∀ xy, stopRun s m η xy = r ↔
          (∀ j : ℕ, j + 1 < r → binaryEntropy η < bitCondEntropy s m (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy)) ∧
          (r = R ∨ (0 < r ∧ bitCondEntropy s m (runEnd mask s.schedule r)
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s (runEnd mask s.schedule r) xy) ≤ binaryEntropy η)) := by
        intro xy
        cases r with
        | zero =>
          unfold stopRun; constructor
          · intro h; refine ⟨fun _ h' => by omega, Or.inl (by omega)⟩
          · rintro ⟨_, hR | ⟨h0, _⟩⟩; omega; omega
        | succ r' =>
          have hr' : r' < R := by omega
          constructor
          · intro h
            have hall := (lt_stopRun_iff s m η xy hr').mp (by omega)
            refine ⟨fun j hj => hall j (by omega), ?_⟩
            by_cases hR : r' + 1 = R
            · exact Or.inl hR
            · right; refine ⟨Nat.succ_pos _, ?_⟩
              have hnot : ¬ (r' + 1 < stopRun s m η xy) := by omega
              rw [lt_stopRun_iff s m η xy (by omega)] at hnot; push_neg at hnot
              obtain ⟨j, hj, hle⟩ := hnot
              have hjeq : j = r' := by by_contra hne; linarith [hall j (by omega)]
              subst hjeq; exact hle
          · rintro ⟨hall, hR | ⟨_, hle⟩⟩
            · have hlt : r' < stopRun s m η xy := (lt_stopRun_iff s m η xy hr').mpr (fun j hj => hall j (by omega))
              have hle' := stopRun_le s m η xy; omega
            · have hlt : r' < stopRun s m η xy := (lt_stopRun_iff s m η xy hr').mpr (fun j hj => hall j (by omega))
              by_cases hR' : r' + 1 = R
              · have hle' := stopRun_le s m η xy; omega
              · have hnot : ¬ (r' + 1 < stopRun s m η xy) := by
                  rw [lt_stopRun_iff s m η xy (by omega)]; push_neg; exact ⟨r', Nat.lt_succ_self _, hle⟩
                omega
      rw [hchar xy₁, hchar xy₂, hv_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => by rw [← hπ_eq (j + 1) (by omega)]; exact h1 j hj, ?_⟩
        rcases h2 with hR | ⟨h0, hle⟩
        · exact Or.inl hR
        · exact Or.inr ⟨h0, by rw [← hπ_eq r le_rfl]; exact hle⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j hj => by rw [hπ_eq (j + 1) (by omega)]; exact h1 j hj, ?_⟩
        rcases h2 with hR | ⟨h0, hle⟩
        · exact Or.inl hR
        · exact Or.inr ⟨h0, by rw [hπ_eq r le_rfl]; exact hle⟩
    unfold distExpect
    rw [← Finset.sum_fiberwise_of_maps_to (g := g_r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := g_r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_le_sum; intro ⟨⟨v, b⟩, π⟩ _
    by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g_r xy = ((v, b), π)).Nonempty
    · obtain ⟨xy0, hxy0⟩ := hne
      have hg0 : g_r xy0 = ((v, b), π) := (Finset.mem_filter.mp hxy0).2
      by_cases hst0 : stopRun s m η xy0 = r
      · have hpos : 0 < ((treeLaw T).map g_r).pmf ((v, b), π) := by
          have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
          rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g_r xy0)
        have hstep4a := subtreeDeficitY_ge_sum_entropy_drop s m hm t_r v b π hpos
        have hmul := mul_le_mul_of_nonneg_left hstep4a hpos.le
        have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g_r xy)).snd.pmf ((v, b), π) := by
          rw [probDist_map_snd]; exact hpos
        have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
            ((treeLaw T).map g_r).pmf ((v, b), π) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) f =
            ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)), (treeLaw T).pmf xy * f xy := by
          intro f; unfold distExpect; rw [Finset.mul_sum]
          have hterm : ∀ xy, ((treeLaw T).map g_r).pmf ((v, b), π) *
              ((condDist ((treeLaw T).map fun xy' => (xy', g_r xy')) ((v, b), π)).pmf xy * f xy) =
              if g_r xy = ((v, b), π) then (treeLaw T).pmf xy * f xy else 0 := by
            intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy' => (xy', g_r xy')).pmf (xy, ((v, b), π)) =
                if g_r xy = ((v, b), π) then (treeLaw T).pmf xy else 0 := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
              · simp
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; by_cases hEq : g_r xy = ((v, b), π)
            · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
            · simp [hEq]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hLHS_eq : ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)),
            (treeLaw T).pmf xy * (if stopRun s m η xy = r then
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                (1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
                  ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) else 0) =
            ((treeLaw T).map g_r).pmf ((v, b), π) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                (1 - distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) (fun xy =>
                  bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) := by
          have h1 : distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π))
              (fun xy => ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                (1 - bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
                (1 - distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π)) (fun xy =>
                  bitCondEntropy s k t_r ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t_r xy))) := by
            rw [distExpect_finset_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [distExpect_sub, distExpect_const]
          rw [← h1, hfib_sum]
          apply Finset.sum_congr rfl; intro xy hxy
          have hg : g_r xy = ((v, b), π) := (Finset.mem_filter.mp hxy).2
          have hst : stopRun s m η xy = r := (hmeas_r xy xy0 (hg.trans hg0.symm)).mpr hst0
          generalize hst' : stopRun s m η xy = r'
          rw [hst'] at hst; subst hst; simp [t_r]
        have hRHS_eq : ∑ xy ∈ Finset.univ.filter (fun xy => g_r xy = ((v, b), π)),
            (treeLaw T).pmf xy * (if stopRun s m η xy = r then
              subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m)
                (runEnd mask s.schedule (stopRun s m η xy))
                ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy) else 0) =
            ((treeLaw T).map g_r).pmf ((v, b), π) * subtreeDeficitY s m b t_r v π := by
          have h1 : ((treeLaw T).map g_r).pmf ((v, b), π) * subtreeDeficitY s m b t_r v π =
              ((treeLaw T).map g_r).pmf ((v, b), π) *
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g_r xy)) ((v, b), π))
                  (fun _ => subtreeDeficitY s m b t_r v π) := by
            rw [distExpect_const]
          rw [h1, hfib_sum]
          apply Finset.sum_congr rfl; intro xy hxy
          have hg : g_r xy = ((v, b), π) := (Finset.mem_filter.mp hxy).2
          have hst : stopRun s m η xy = r := (hmeas_r xy xy0 (hg.trans hg0.symm)).mpr hst0
          have hv : (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) hg
          have hb : (treeProtocol T).transcript xy.1 xy.2 m = b := congrArg (fun q => q.1.2) hg
          have hπ : transcriptBefore s t_r xy = π := congrArg Prod.snd hg
          generalize hst' : stopRun s m η xy = r'
          rw [hst'] at hst; subst hst; simp [t_r, hv, hb, hπ]
        rw [hLHS_eq, hRHS_eq]; exact hmul
      · refine le_of_eq (Eq.trans (Finset.sum_eq_zero fun xy hxy => ?_) (Finset.sum_eq_zero fun xy hxy => ?_).symm)
        · have hst : stopRun s m η xy ≠ r := fun h => hst0 ((hmeas_r xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
          simp [hst]
        · have hst : stopRun s m η xy ≠ r := fun h => hst0 ((hmeas_r xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
          simp [hst]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  refine le_trans ?_ hRHS_ge
  rw [distExpect_finset_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k hk
  have hmk : m < k := (Finset.mem_filter.mp hk).2.1
  have host := optional_stopping_inversion s hmk hη0 hη1
  have hle : distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) ≤
      distExpect (treeLaw T) (fun xy =>
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)) := by
    apply distExpect_mono; intro xy
    by_cases hlt : hitRun s k η xy < hitRun s m η xy
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, sub_nonneg]; exact bitCondEntropy_le_one s k _ _ _
  refine le_trans ?_ hle
  have hsub : distExpect (treeLaw T) (fun xy =>
      if hitRun s k η xy < hitRun s m η xy then
        1 - bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
          ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
      else 0) =
      distExpect (treeLaw T) (fun xy => if hitRun s k η xy < hitRun s m η xy then (1 : ℝ) else 0) -
      distExpect (treeLaw T) (fun xy =>
        if hitRun s k η xy < hitRun s m η xy then
          bitCondEntropy s k (runEnd mask s.schedule (stopRun s m η xy))
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (stopRun s m η xy)) xy)
        else 0) := by
    rw [← distExpect_sub]; congr 1; funext xy; split_ifs <;> ring
  rw [hsub]; linarith

/-- Helper: `subtreeDeficitX` at `t = 0` is `0`! -/
theorem subtreeDeficitX_zero {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitX s m b 0 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s 0 xy) = 0 := by
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  set π0 := transcriptBefore s 0 xy
  obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m.val m.isLt.le 0 v π0
  have hA : A.Nonempty := ⟨xy.1, ((hrect xy.1 xy.2).mp rfl).1⟩
  have hB : B.Nonempty := ⟨xy.2, ((hrect xy.1 xy.2).mp rfl).2⟩
  let Sub := childSubtreeNodes T 0 m v b
  have hSub_dist := condDist_treeLaw_fst s m.val m.isLt.le 0 v π0 A B hA hB hrect (fun x (u : Sub) => x.labels u.1)
  unfold subtreeDeficitX; dsimp only
  rw [shannonEntropy_congr_fintype _ _ (fun g => congrArg (fun d => d.pmf g) hSub_dist)]
  have hunif : (uniformOn A hA).map (fun x => fun u : Sub => x.labels u.1) =
      (ProbDist.uniform : ProbDist (Sub → Bool)) := by
    -- Every `g : Sub → Bool` has the same number of extensions in `A`!
    -- Specifically, `swapSub g₁ g₂` replaces `x.labels` on `Sub` by `g₂`, preserving `x ∈ A`!
    have htr0 : ∀ xy' : TreeInput T 0 × TreeInput T 1, transcriptBefore s 0 xy' = π0 := fun _ => by
      funext ⟨t, ht⟩; omega
    have hpres : ∀ (x : TreeInput T 0) (g : Sub → Bool), x ∈ A →
        ((treeLabelsEquiv T 0).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else x.labels u) ∈ A := by
      intro x g hx
      let x' := (treeLabelsEquiv T 0).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else x.labels u
      have hpref_x : (treeProtocol T).prefix x xy.2 m.val m.isLt.le = v :=
        congrArg Prod.fst ((hrect x xy.2).mpr ⟨hx, ((hrect xy.1 xy.2).mp rfl).2⟩)
      have hgen : ∀ (k : ℕ) (hk : k ≤ m.val),
          (treeProtocol T).prefix x' xy.2 k (hk.trans m.isLt.le) =
          (treeProtocol T).prefix x xy.2 k (hk.trans m.isLt.le) := by
        intro k; induction k with
        | zero => intro _; funext j; exact Fin.elim0 j
        | succ k ihk =>
          intro hk
          have hprev := ihk (Nat.le_of_succ_le hk)
          funext j
          by_cases hlt : j.val < k
          · have h1 := (treeProtocol T).prefix_castLE x' xy.2 (Nat.le_succ k) (hk.trans m.isLt.le) ⟨j.val, hlt⟩
            have h2 := (treeProtocol T).prefix_castLE x xy.2 (Nat.le_succ k) (hk.trans m.isLt.le) ⟨j.val, hlt⟩
            have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
            rw [hj] at h1 h2; rw [h1, h2, hprev]
          · have hj : j = Fin.last k := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            rw [hj]; simp only [AlternatingProtocol.prefix, Fin.lastCases_last]; rw [hprev]
            by_cases hkev : k % 2 = 0
            · simp only [treeProtocol, hkev, ↓reduceIte, ↓reduceDIte]
              have hkT : k < T := by omega
              let u : TreeNode T 0 := ⟨⟨⟨k, hkT⟩, hkev⟩, (treeProtocol T).prefix x xy.2 k (Nat.le_of_succ_le hk |>.trans m.isLt.le)⟩
              have hnot : u ∉ Sub := by
                simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                intro hgt; dsimp [u] at hgt; omega
              have hfl : (treeLabelsEquiv T 0 x') u = if hu : u ∈ Sub then g ⟨u, hu⟩ else x.labels u :=
                congrFun ((treeLabelsEquiv T 0).apply_symm_apply _) u
              change (treeLabelsEquiv T 0 x') u = x.labels u
              rw [hfl, dif_neg hnot]
            · simp [treeProtocol, hkev]
      exact ((hrect x' xy.2).mp (Prod.ext ((hgen m.val le_rfl).trans hpref_x) (htr0 _))).1
    -- All fibers `{x ∈ A | x|_{Sub} = g}` have equal cardinality!
    have hfib_eq : ∀ g₁ g₂ : Sub → Bool,
        (A.filter fun x => (fun u : Sub => x.labels u.1) = g₁).card =
        (A.filter fun x => (fun u : Sub => x.labels u.1) = g₂).card := by
      intro g₁ g₂
      let repl (g : Sub → Bool) (x : TreeInput T 0) : TreeInput T 0 :=
        (treeLabelsEquiv T 0).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else x.labels u
      have hrepl_lab : ∀ g x u, (repl g x).labels u = if hu : u ∈ Sub then g ⟨u, hu⟩ else x.labels u := by
        intro g x u
        change (treeLabelsEquiv T 0 (repl g x)) u = _
        exact congrFun ((treeLabelsEquiv T 0).apply_symm_apply _) u
      apply Finset.card_bij (fun x _ => repl g₂ x)
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        refine ⟨hpres x g₂ hx.1, ?_⟩
        funext u; rw [hrepl_lab, dif_pos u.2]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : (fun u : Sub => x₁.labels u.1) = g₁ := (Finset.mem_filter.mp hx₁).2
        have h2 : (fun u : Sub => x₂.labels u.1) = g₁ := (Finset.mem_filter.mp hx₂).2
        apply (treeLabelsEquiv T 0).injective
        funext u; by_cases hu : u ∈ Sub
        · exact (congrFun h1 ⟨u, hu⟩).trans (congrFun h2 ⟨u, hu⟩).symm
        · have h3 := congrFun (congrArg (treeLabelsEquiv T 0) heq) u
          change (repl g₂ x₁).labels u = (repl g₂ x₂).labels u at h3
          rw [hrepl_lab, hrepl_lab, dif_neg hu, dif_neg hu] at h3
          exact h3
      · intro x hx; rw [Finset.mem_filter] at hx
        refine ⟨repl g₁ x, Finset.mem_filter.mpr ⟨hpres x g₁ hx.1, by funext u; rw [hrepl_lab, dif_pos u.2]⟩, ?_⟩
        apply (treeLabelsEquiv T 0).injective; funext u
        change (repl g₂ (repl g₁ x)).labels u = x.labels u
        rw [hrepl_lab]
        by_cases hu : u ∈ Sub
        · rw [dif_pos hu, ← congrFun hx.2 ⟨u, hu⟩]
        · rw [dif_neg hu, hrepl_lab, dif_neg hu]
    have hsum_fib : ∀ g : Sub → Bool,
        Fintype.card (Sub → Bool) * (A.filter fun x => (fun u : Sub => x.labels u.1) = g).card = A.card := by
      intro g
      have htot := Finset.card_eq_sum_card_fiberwise (s := A) (t := (Finset.univ : Finset (Sub → Bool)))
        (f := fun x => fun u : Sub => x.labels u.1) (fun _ _ => Finset.mem_univ _)
      have hcongr : ∑ g' : Sub → Bool, (A.filter fun x => (fun u : Sub => x.labels u.1) = g').card =
          ∑ _g' : Sub → Bool, (A.filter fun x => (fun u : Sub => x.labels u.1) = g).card :=
        Finset.sum_congr rfl fun g' _ => hfib_eq g' g
      rw [htot, hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    apply probDist_eq_of_pmf'; intro g
    simp only [ProbDist.map, uniformOn, ProbDist.uniform]
    have hsum : (∑ x : TreeInput T 0, if (fun u : Sub => x.labels u.1) = g then
        (if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) else 0) =
        ((A.filter fun x => (fun u : Sub => x.labels u.1) = g).card : ℝ) / (A.card : ℝ) := by
      have h1 : ∀ x : TreeInput T 0,
          (if (fun u : Sub => x.labels u.1) = g then (if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0) else 0) =
          if x ∈ A.filter (fun x => (fun u : Sub => x.labels u.1) = g) then (1 : ℝ) / (A.card : ℝ) else 0 := by
        intro x; simp only [Finset.mem_filter]; by_cases h1 : (fun u : Sub => x.labels u.1) = g <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    trans ((A.filter fun x => (fun u : Sub => x.labels u.1) = g).card : ℝ) / (A.card : ℝ)
    · convert hsum
    have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    have hFpos : (Fintype.card (Sub → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hcast : (Fintype.card (Sub → Bool) : ℝ) * ((A.filter fun x => (fun u : Sub => x.labels u.1) = g).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsum_fib g
    field_simp [hApos, hFpos]; linarith
  rw [hunif]
  have hU : shannonEntropy (ProbDist.uniform : ProbDist (Sub → Bool)) = (Sub.card : ℝ) := by
    simpa [Fintype.card_coe] using @shannonEntropy_uniform_bits Sub _ _
  linarith

/-- Symmetric helper: `subtreeDeficitY` at `t = 0` is `0`! -/
theorem subtreeDeficitY_zero {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitY s m b 0 ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s 0 xy) = 0 := by
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  set π0 := transcriptBefore s 0 xy
  obtain ⟨A, B, hrect⟩ := treeLaw_prefix_rect s m.val m.isLt.le 0 v π0
  have hA : A.Nonempty := ⟨xy.1, ((hrect xy.1 xy.2).mp rfl).1⟩
  have hB : B.Nonempty := ⟨xy.2, ((hrect xy.1 xy.2).mp rfl).2⟩
  let Sub := childSubtreeNodes T 1 m v b
  have hSub_dist := condDist_treeLaw_snd s m.val m.isLt.le 0 v π0 A B hA hB hrect (fun y (u : Sub) => y.labels u.1)
  unfold subtreeDeficitY; dsimp only
  rw [shannonEntropy_congr_fintype _ _ (fun g => congrArg (fun d => d.pmf g) hSub_dist)]
  have hunif : (uniformOn B hB).map (fun y => fun u : Sub => y.labels u.1) =
      (ProbDist.uniform : ProbDist (Sub → Bool)) := by
    have htr0 : ∀ xy' : TreeInput T 0 × TreeInput T 1, transcriptBefore s 0 xy' = π0 := fun _ => by
      funext ⟨t, ht⟩; omega
    have hpres : ∀ (y : TreeInput T 1) (g : Sub → Bool), y ∈ B →
        ((treeLabelsEquiv T 1).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else y.labels u) ∈ B := by
      intro y g hy
      let y' := (treeLabelsEquiv T 1).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else y.labels u
      have hpref_y : (treeProtocol T).prefix xy.1 y m.val m.isLt.le = v :=
        congrArg Prod.fst ((hrect xy.1 y).mpr ⟨((hrect xy.1 xy.2).mp rfl).1, hy⟩)
      have hgen : ∀ (k : ℕ) (hk : k ≤ m.val),
          (treeProtocol T).prefix xy.1 y' k (hk.trans m.isLt.le) =
          (treeProtocol T).prefix xy.1 y k (hk.trans m.isLt.le) := by
        intro k; induction k with
        | zero => intro _; funext j; exact Fin.elim0 j
        | succ k ihk =>
          intro hk
          have hprev := ihk (Nat.le_of_succ_le hk)
          funext j
          by_cases hlt : j.val < k
          · have h1 := (treeProtocol T).prefix_castLE xy.1 y' (Nat.le_succ k) (hk.trans m.isLt.le) ⟨j.val, hlt⟩
            have h2 := (treeProtocol T).prefix_castLE xy.1 y (Nat.le_succ k) (hk.trans m.isLt.le) ⟨j.val, hlt⟩
            have hj : (⟨j.val, hlt⟩ : Fin k).castLE (Nat.le_succ k) = j := Fin.ext rfl
            rw [hj] at h1 h2; rw [h1, h2, hprev]
          · have hj : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            rw [hj]
            have hc1 := (treeProtocol T).prefix_castLE xy.1 y' (hk.trans m.isLt.le) le_rfl (Fin.last k)
            have hc2 := (treeProtocol T).prefix_castLE xy.1 y (hk.trans m.isLt.le) le_rfl (Fin.last k)
            rw [← hc1, ← hc2]
            change (treeProtocol T).transcript xy.1 y' ⟨k, by omega⟩ = (treeProtocol T).transcript xy.1 y ⟨k, by omega⟩
            by_cases hkev : k % 2 = 0
            · rw [treeProtocol_transcript_alice xy.1 y' ⟨k, by omega⟩ hkev,
                treeProtocol_transcript_alice xy.1 y ⟨k, by omega⟩ hkev, hprev]
            · have hkodd : k % 2 = 1 := by omega
              rw [treeProtocol_transcript_bob xy.1 y' ⟨k, by omega⟩ hkodd,
                treeProtocol_transcript_bob xy.1 y ⟨k, by omega⟩ hkodd, hprev]
              let u : TreeNode T 1 := ⟨⟨⟨k, by omega⟩, hkodd⟩, (treeProtocol T).prefix xy.1 y k (Nat.le_of_succ_le hk |>.trans m.isLt.le)⟩
              have hnot : u ∉ Sub := by
                simp only [Sub, childSubtreeNodes, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                intro hgt; dsimp [u] at hgt; omega
              change (treeLabelsEquiv T 1 y') u = y.labels u
              simp [y', hnot]
      exact ((hrect xy.1 y').mp (Prod.ext ((hgen m.val le_rfl).trans hpref_y) (htr0 _))).2
    have hfib_eq : ∀ g₁ g₂ : Sub → Bool,
        (B.filter fun y => (fun u : Sub => y.labels u.1) = g₁).card =
        (B.filter fun y => (fun u : Sub => y.labels u.1) = g₂).card := by
      intro g₁ g₂
      let repl (g : Sub → Bool) (y : TreeInput T 1) : TreeInput T 1 :=
        (treeLabelsEquiv T 1).symm fun u => if hu : u ∈ Sub then g ⟨u, hu⟩ else y.labels u
      have hrepl_lab : ∀ g y u, (repl g y).labels u = if hu : u ∈ Sub then g ⟨u, hu⟩ else y.labels u := by
        intro g y u
        change (treeLabelsEquiv T 1 (repl g y)) u = _
        exact congrFun ((treeLabelsEquiv T 1).apply_symm_apply _) u
      apply Finset.card_bij (fun y _ => repl g₂ y)
      · intro y hy; rw [Finset.mem_filter] at hy ⊢
        refine ⟨hpres y g₂ hy.1, ?_⟩
        funext u; rw [hrepl_lab, dif_pos u.2]
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : (fun u : Sub => y₁.labels u.1) = g₁ := (Finset.mem_filter.mp hy₁).2
        have h2 : (fun u : Sub => y₂.labels u.1) = g₁ := (Finset.mem_filter.mp hy₂).2
        apply (treeLabelsEquiv T 1).injective; funext u
        by_cases hu : u ∈ Sub
        · exact (congrFun h1 ⟨u, hu⟩).trans (congrFun h2 ⟨u, hu⟩).symm
        · have h3 := congrFun (congrArg (treeLabelsEquiv T 1) heq) u
          change (repl g₂ y₁).labels u = (repl g₂ y₂).labels u at h3
          rw [hrepl_lab, hrepl_lab, dif_neg hu, dif_neg hu] at h3
          exact h3
      · intro y hy; rw [Finset.mem_filter] at hy
        refine ⟨repl g₁ y, Finset.mem_filter.mpr ⟨hpres y g₁ hy.1, by funext u; rw [hrepl_lab, dif_pos u.2]⟩, ?_⟩
        apply (treeLabelsEquiv T 1).injective; funext u
        change (repl g₂ (repl g₁ y)).labels u = y.labels u
        rw [hrepl_lab, hrepl_lab]
        by_cases hu : u ∈ Sub
        · rw [dif_pos hu]; exact (congrFun hy.2 ⟨u, hu⟩).symm
        · rw [dif_neg hu, dif_neg hu]
    have hsum_fib : ∀ g : Sub → Bool,
        Fintype.card (Sub → Bool) * (B.filter fun y => (fun u : Sub => y.labels u.1) = g).card = B.card := by
      intro g
      have htot := Finset.card_eq_sum_card_fiberwise (s := B) (t := (Finset.univ : Finset (Sub → Bool)))
        (f := fun y => fun u : Sub => y.labels u.1) (fun _ _ => Finset.mem_univ _)
      have hcongr : ∑ g' : Sub → Bool, (B.filter fun y => (fun u : Sub => y.labels u.1) = g').card =
          ∑ _g' : Sub → Bool, (B.filter fun y => (fun u : Sub => y.labels u.1) = g).card :=
        Finset.sum_congr rfl fun g' _ => hfib_eq g' g
      rw [htot, hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    apply probDist_eq_of_pmf'; intro g
    simp only [ProbDist.map, uniformOn, ProbDist.uniform]
    have hsum : (∑ y : TreeInput T 1, if (fun u : Sub => y.labels u.1) = g then
        (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) =
        ((B.filter fun y => (fun u : Sub => y.labels u.1) = g).card : ℝ) / (B.card : ℝ) := by
      have h1 : ∀ y : TreeInput T 1,
          (if (fun u : Sub => y.labels u.1) = g then (if y ∈ B then (1 : ℝ) / (B.card : ℝ) else 0) else 0) =
          if y ∈ B.filter (fun y => (fun u : Sub => y.labels u.1) = g) then (1 : ℝ) / (B.card : ℝ) else 0 := by
        intro y; simp only [Finset.mem_filter]; by_cases h1 : (fun u : Sub => y.labels u.1) = g <;> by_cases h2 : y ∈ B <;> simp [h1, h2]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    trans ((B.filter fun y => (fun u : Sub => y.labels u.1) = g).card : ℝ) / (B.card : ℝ)
    · convert hsum
    have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    have hFpos : (Fintype.card (Sub → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hcast : (Fintype.card (Sub → Bool) : ℝ) * ((B.filter fun y => (fun u : Sub => y.labels u.1) = g).card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast hsum_fib g
    field_simp [hBpos, hFpos]; linarith
  rw [hunif]
  have hU : shannonEntropy (ProbDist.uniform : ProbDist (Sub → Bool)) = (Sub.card : ℝ) := by
    simpa [Fintype.card_coe] using @shannonEntropy_uniform_bits Sub _ _
  linarith

/-- Helper: `subtreeDeficitX` at `runEnd R` equals `subtreeDeficitX` at `N` (no delivered slots `≥ runEnd R`). -/
private theorem subtreeDeficitX_runEnd_last {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitX s m b (runEnd mask s.schedule (computeRuns mask s.schedule).length)
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule (computeRuns mask s.schedule).length) xy) =
    subtreeDeficitX s m b N ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s N xy) := by
  exact (subtreeDeficitX_invariant_bob_segment s m b (runEnd_le_N mask s.schedule _)
    (fun t hlo _ => absurd (delivered_lt_runEnd_last mask s.schedule t) (by omega)) xy).symm

private theorem subtreeDeficitY_runEnd_last {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (xy : TreeInput T 0 × TreeInput T 1) :
    subtreeDeficitY s m b (runEnd mask s.schedule (computeRuns mask s.schedule).length)
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (transcriptBefore s (runEnd mask s.schedule (computeRuns mask s.schedule).length) xy) =
    subtreeDeficitY s m b N ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s N xy) := by
  exact (subtreeDeficitY_invariant_alice_segment s m b (runEnd_le_N mask s.schedule _)
    (fun t hlo _ => absurd (delivered_lt_runEnd_last mask s.schedule t) (by omega)) xy).symm

/-- Elementary layer-cake inequality on `[η₀, 1/2]`: for any `x ∈ [0, 1/2]` and `η₀ ∈ (0, 1/2)`,
`∫ η in η₀..(1/2), (if η < x then 1 / (1 - η)^2 else 0) ≤ x / (1 - x)`. -/
private theorem layer_cake_integral_le {η₀ x : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∫ η in η₀..(1 / 2 : ℝ), (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) ≤ x / (1 - x) := by
  have hderiv : ∀ t ∈ uIcc η₀ (1 / 2 : ℝ),
      HasDerivAt (fun u : ℝ => (1 : ℝ) / (1 - u)) ((1 : ℝ) / (1 - t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hη₁.le] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      convert h using 1
      · funext u; rfl
      · norm_num
    have hinv := hsub.inv h1t
    convert hinv using 1
    · funext u; simp [one_div]
    · field_simp [h1t]
  by_cases hle : x ≤ η₀
  · have hzero : ∫ η in η₀..(1 / 2 : ℝ), (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) = 0 := by
      calc ∫ η in η₀..(1 / 2 : ℝ), (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0)
          = ∫ _ in η₀..(1 / 2 : ℝ), (0 : ℝ) := by
            apply integral_congr; intro η hη
            rw [uIcc_of_le hη₁.le] at hη
            dsimp only; rw [if_neg (by linarith [hη.1])]
        _ = 0 := integral_zero
    rw [hzero]; exact div_nonneg hx0 (by linarith)
  · push_neg at hle
    have hcont : ContinuousOn (fun η : ℝ => (1 : ℝ) / (1 - η) ^ 2) (uIcc η₀ (1 / 2 : ℝ)) := by
      rw [uIcc_of_le hη₁.le]
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht => pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2])))
    have hint1 : IntervalIntegrable (fun η : ℝ => if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) volume η₀ x := by
      have h1 := (hcont.mono (by rw [uIcc_of_le hle.le, uIcc_of_le hη₁.le]; exact Set.Icc_subset_Icc_right hx1)).intervalIntegrable (μ := volume)
      refine h1.congr_ae ?_
      change ∀ᵐ η ∂(volume.restrict (uIoc η₀ x)), _ = _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      have hne_ae : ∀ᵐ η : ℝ ∂volume, η ≠ x := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton x
      filter_upwards [hne_ae] with η hne hmem
      rw [uIoc_of_le hle.le] at hmem
      rw [if_pos (lt_of_le_of_ne hmem.2 hne)]
    have hint2 : IntervalIntegrable (fun η : ℝ => if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) volume x (1 / 2 : ℝ) := by
      have h2 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x (1 / 2 : ℝ) := intervalIntegrable_const
      refine h2.congr_ae ?_
      change ∀ᵐ η ∂(volume.restrict (uIoc x (1 / 2 : ℝ))), _ = _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with η hmem
      rw [uIoc_of_le hx1] at hmem
      rw [if_neg (by linarith [hmem.1])]
    rw [← integral_add_adjacent_intervals hint1 hint2]
    have hpart2 : ∫ η in x..(1 / 2 : ℝ), (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) = 0 := by
      calc ∫ η in x..(1 / 2 : ℝ), (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0)
          = ∫ _ in x..(1 / 2 : ℝ), (0 : ℝ) := by
            apply integral_congr; intro η hη
            rw [uIcc_of_le hx1] at hη
            dsimp only; rw [if_neg (by linarith [hη.1])]
        _ = 0 := integral_zero
    have hpart1 : ∫ η in η₀..x, (if η < x then (1 : ℝ) / (1 - η) ^ 2 else 0) =
        ∫ η in η₀..x, (1 : ℝ) / (1 - η) ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      have hne_ae : ∀ᵐ η : ℝ ∂volume, η ≠ x := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton x
      filter_upwards [hne_ae] with η hne hmem
      rw [uIoc_of_le hle.le] at hmem
      rw [if_pos (lt_of_le_of_ne hmem.2 hne)]
    rw [hpart2, add_zero, hpart1]
    have hftc := integral_eq_sub_of_hasDerivAt (a := η₀) (b := x)
      (fun t ht => hderiv t (by rw [uIcc_of_le hle.le] at ht; rw [uIcc_of_le hη₁.le]; exact ⟨ht.1, ht.2.trans hx1⟩))
      ((hcont.mono (by rw [uIcc_of_le hle.le, uIcc_of_le hη₁.le]; exact Set.Icc_subset_Icc_right hx1)).intervalIntegrable)
    rw [hftc]
    have h1η : 1 ≤ 1 / (1 - η₀) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hrew : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [show 1 - x ≠ 0 by linarith]; ring
    linarith

/-- Single-threshold version of `layer_cake_integral_le` (for Lemma 4):
for `η₁ ∈ (0, 1/2)` and `x ∈ [0, 1/2]`, `(if η₁ < x then η₁ / (1 - η₁) else 0) ≤ x / (1 - x)`. -/
private theorem single_threshold_le {η₁ x : ℝ} (hη₀ : 0 < η₁) (hη₁ : η₁ < 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (if η₁ < x then η₁ / (1 - η₁) else 0) ≤ x / (1 - x) := by
  split_ifs with hlt
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact div_nonneg hx0 (by linarith)

/-- Core single-threshold bound on `offPathWasteA + offPathWasteB` for ANY fixed `η ∈ (0, 1/2)`:
`(η / (1 - η)) * ((1 - h_2(η)) / 2) * (T - R - e_H / h_2(η)) ≤ offPathWasteA s + offPathWasteB s`! -/
theorem noiseless_single_threshold_waste {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let R := (computeRuns mask s.schedule).length
    (η / (1 - η)) * ((1 - binaryEntropy η) / 2) *
      ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) ≤
    offPathWasteA s + offPathWasteB s := by
  intro R
  -- Step A: For each `m` odd, `(η / (1 - η)) * E[D_{B_m}^X(stopRun m η)] ≤ E[D_{1-B_m}^X(N)]`!
  have hA_m : ∀ m : {m : Fin T // m.val % 2 = 1},
      (η / (1 - η)) * distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
          (runEnd mask s.schedule (stopRun s m.1 η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy)) ≤
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) := by
    intro m
    -- Telescope both sides over runs `j = 0, ..., R - 1`!
    have htel_RHS : distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) =
        ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
          subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
      rw [← distExpect_finset_sum]; congr 1; funext xy
      rw [← subtreeDeficitX_runEnd_last s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy]
      have h0 : subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitX_zero s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy
      have hsum := Finset.sum_range_sub (fun j =>
        subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy)) R
      linarith
    have htel_LHS : distExpect (treeLaw T) (fun xy =>
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
          (runEnd mask s.schedule (stopRun s m.1 η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy)) =
        ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
          if j < stopRun s m.1 η xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)
          else 0) := by
      rw [← distExpect_finset_sum]; congr 1; funext xy
      have h0 : subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitX_zero s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) xy
      have hle := stopRun_le s m.1 η xy
      have hsum : ∑ j ∈ Finset.range R,
          (if j < stopRun s m.1 η xy then
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)
          else 0) =
          ∑ j ∈ Finset.range (stopRun s m.1 η xy),
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsum, Finset.sum_range_sub (fun j =>
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy))]; linarith
    rw [htel_LHS, htel_RHS, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hjR : j < R := Finset.mem_range.mp hj
    by_cases hsp : runSpeaker mask s.schedule j = false
    · -- Alice speaks on run `j`: group by `(V_{m-1}, Π_{<runEnd j})` and apply `subtreeDeficitX_step_ratio`!
      let t1 := runEnd mask s.schedule j
      let t2 := runEnd mask s.schedule (j + 1)
      let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t1 xy)
      have hmeas_j : ∀ xy₁ xy₂, g1 xy₁ = g1 xy₂ → (j < stopRun s m.1 η xy₁ ↔ j < stopRun s m.1 η xy₂) := by
        intro xy₁ xy₂ hEq
        rw [lt_stopRun_iff s m.1 η xy₁ hjR, lt_stopRun_iff s m.1 η xy₂ hjR]
        have hv : (treeProtocol T).prefix xy₁.1 xy₁.2 m.1.val m.1.isLt.le = (treeProtocol T).prefix xy₂.1 xy₂.2 m.1.val m.1.isLt.le :=
          congrArg Prod.fst hEq
        have hπ : ∀ r < j, transcriptBefore s (runEnd mask s.schedule (r + 1)) xy₁ =
            transcriptBefore s (runEnd mask s.schedule (r + 1)) xy₂ := by
          intro r hr; funext ⟨d, hd⟩
          exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hr)⟩
        constructor <;> intro hall r hr
        · rw [← hv, ← hπ r hr]; exact hall r hr
        · rw [hv, hπ r hr]; exact hall r hr
      unfold distExpect
      rw [Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
          ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_le_sum; intro ⟨v, π1⟩ _
      by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g1 xy = (v, π1)).Nonempty
      · obtain ⟨xy0, hxy0⟩ := hne
        have hg0 : g1 xy0 = (v, π1) := (Finset.mem_filter.mp hxy0).2
        have hpos : 0 < ((treeLaw T).map g1).pmf (v, π1) := by
          have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
          rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g1 xy0)
        have hratio := subtreeDeficitX_step_ratio s m.1 m.2 (runEnd_mono mask s.schedule (Nat.le_succ j))
          (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hsp) v π1 hpos
        have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf (v, π1) := by
          rw [probDist_map_snd]; exact hpos
        have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
            ((treeLaw T).map g1).pmf (v, π1) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) f =
            ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)), (treeLaw T).pmf xy * f xy := by
          intro f; unfold distExpect; rw [Finset.mul_sum]
          have hterm : ∀ xy, ((treeLaw T).map g1).pmf (v, π1) *
              ((condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) (v, π1)).pmf xy * f xy) =
              if g1 xy = (v, π1) then (treeLaw T).pmf xy * f xy else 0 := by
            intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, (v, π1)) =
                if g1 xy = (v, π1) then (treeLaw T).pmf xy else 0 := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
              · simp
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; by_cases hEq : g1 xy = (v, π1)
            · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
            · simp [hEq]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hRHS_f : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
            (treeLaw T).pmf xy *
              (subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
               subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) =
            ((treeLaw T).map g1).pmf (v, π1) *
              distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2 v (transcriptBefore s t2 xy) -
                subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1 v π1) := by
          rw [hfib_sum]; apply Finset.sum_congr rfl; intro xy hxy
          have hg := (Finset.mem_filter.mp hxy).2
          have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
          have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
          rw [hv, hπ]
        rw [hRHS_f]
        -- Also note `0 ≤ distExpect P (D_{B_m}(t2) - D_{B_m}(t1))` (follows from `0 ≤ Q/(1-Q)`? Better: proved below via `hRatio`!)
        by_cases hlt0 : j < stopRun s m.1 η xy0
        · have hLHS_f : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
              (η / (1 - η)) * ((treeLaw T).pmf xy *
                (if j < stopRun s m.1 η xy then
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)
                else 0)) =
              ((treeLaw T).map g1).pmf (v, π1) * ((η / (1 - η)) *
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) := by
            rw [← mul_assoc, mul_comm (((treeLaw T).map g1).pmf (v, π1)), mul_assoc, hfib_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro xy hxy
            have hg := (Finset.mem_filter.mp hxy).2
            have hlt : j < stopRun s m.1 η xy := (hmeas_j xy xy0 (hg.trans hg0.symm)).mpr hlt0
            have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
            have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
            rw [if_pos hlt, hv, hπ]
          rw [hLHS_f]
          apply mul_le_mul_of_nonneg_left _ hpos.le
          have hQ_gt : η < min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) := by
            have := eta_lt_min_prob_of_lt_stopRun s m.1 hη0 hη1 xy0 hjR hlt0
            have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg0
            have hπ0 : transcriptBefore s t1 xy0 = π1 := congrArg Prod.snd hg0
            rwa [hv0, hπ0] at this
          have hQ_le : min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) ≤ 1 / 2 := by
            set q := bitCondProb s m.1 t1 v π1
            rcases le_total q (1 - q) with h | h <;> simp [min_eq_left, min_eq_right, h] <;> linarith
          have hrat_le : η / (1 - η) ≤
              min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) /
              (1 - min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1)) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have hdiff_nn : 0 ≤ distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
              subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1) := hratio.1
          exact (mul_le_mul_of_nonneg_right hrat_le hdiff_nn).trans hratio.2.2
        · have h0L : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
              (η / (1 - η)) * ((treeLaw T).pmf xy *
                (if j < stopRun s m.1 η xy then
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                  subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)
                else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro xy hxy
            have hnot : ¬ (j < stopRun s m.1 η xy) := fun h => hlt0 ((hmeas_j xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
            simp [hnot]
          rw [h0L]
          exact mul_nonneg hpos.le hratio.2.1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · -- Bob speaks on run `j`: `subtreeDeficitX` is IDENTICALLY INVARIANT, so both sides are `0`!
      have hbob : runSpeaker mask s.schedule j = true := by cases h : runSpeaker mask s.schedule j <;> simp_all
      have hinv : ∀ xy b,
          subtreeDeficitX s m.1 b (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) =
          subtreeDeficitX s m.1 b (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy) := fun xy b =>
        subtreeDeficitX_invariant_bob_segment s m.1 b (runEnd_mono mask s.schedule (Nat.le_succ j))
          (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hbob) xy
      have h0L : distExpect (treeLaw T) (fun xy => if j < stopRun s m.1 η xy then
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy) else 0) = 0 := by
        simp_rw [hinv, sub_self, ite_self]; exact distExpect_const _ 0
      have h0R : distExpect (treeLaw T) (fun xy =>
          subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) = 0 := by
        simp_rw [hinv, sub_self]; exact distExpect_const _ 0
      rw [h0L, h0R, mul_zero]
  -- Symmetric Step B for `m` even (`offPathWasteB`)!
  have hB_m : ∀ m : {m : Fin T // m.val % 2 = 0},
      (η / (1 - η)) * distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
          (runEnd mask s.schedule (stopRun s m.1 η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy)) ≤
      distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) := by
    intro m
    have htel_RHS : distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) =
        ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
          subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
      rw [← distExpect_finset_sum]; congr 1; funext xy
      rw [← subtreeDeficitY_runEnd_last s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy]
      have h0 : subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitY_zero s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy
      have hsum := Finset.sum_range_sub (fun j =>
        subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy)) R
      linarith
    have htel_LHS : distExpect (treeLaw T) (fun xy =>
        subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
          (runEnd mask s.schedule (stopRun s m.1 η xy))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy)) =
        ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
          if j < stopRun s m.1 η xy then
            subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
            subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)
          else 0) := by
      rw [← distExpect_finset_sum]; congr 1; funext xy
      have h0 : subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitY_zero s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) xy
      have hle := stopRun_le s m.1 η xy
      have hsum : ∑ j ∈ Finset.range R,
          (if j < stopRun s m.1 η xy then
            subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
            subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)
          else 0) =
          ∑ j ∈ Finset.range (stopRun s m.1 η xy),
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
        rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsum, Finset.sum_range_sub (fun j =>
        subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy))]; linarith
    rw [htel_LHS, htel_RHS, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hjR : j < R := Finset.mem_range.mp hj
    by_cases hsp : runSpeaker mask s.schedule j = true
    · let t1 := runEnd mask s.schedule j
      let t2 := runEnd mask s.schedule (j + 1)
      let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t1 xy)
      have hmeas_j : ∀ xy₁ xy₂, g1 xy₁ = g1 xy₂ → (j < stopRun s m.1 η xy₁ ↔ j < stopRun s m.1 η xy₂) := by
        intro xy₁ xy₂ hEq
        rw [lt_stopRun_iff s m.1 η xy₁ hjR, lt_stopRun_iff s m.1 η xy₂ hjR]
        have hv : (treeProtocol T).prefix xy₁.1 xy₁.2 m.1.val m.1.isLt.le = (treeProtocol T).prefix xy₂.1 xy₂.2 m.1.val m.1.isLt.le :=
          congrArg Prod.fst hEq
        have hπ : ∀ r < j, transcriptBefore s (runEnd mask s.schedule (r + 1)) xy₁ =
            transcriptBefore s (runEnd mask s.schedule (r + 1)) xy₂ := by
          intro r hr; funext ⟨d, hd⟩
          exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hr)⟩
        constructor <;> intro hall r hr
        · rw [← hv, ← hπ r hr]; exact hall r hr
        · rw [hv, hπ r hr]; exact hall r hr
      unfold distExpect
      rw [Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
          ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_le_sum; intro ⟨v, π1⟩ _
      by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g1 xy = (v, π1)).Nonempty
      · obtain ⟨xy0, hxy0⟩ := hne
        have hg0 : g1 xy0 = (v, π1) := (Finset.mem_filter.mp hxy0).2
        have hpos : 0 < ((treeLaw T).map g1).pmf (v, π1) := by
          have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
          rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g1 xy0)
        have hratio := subtreeDeficitY_step_ratio s m.1 m.2 (runEnd_mono mask s.schedule (Nat.le_succ j))
          (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hsp) v π1 hpos
        have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf (v, π1) := by
          rw [probDist_map_snd]; exact hpos
        have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
            ((treeLaw T).map g1).pmf (v, π1) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) f =
            ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)), (treeLaw T).pmf xy * f xy := by
          intro f; unfold distExpect; rw [Finset.mul_sum]
          have hterm : ∀ xy, ((treeLaw T).map g1).pmf (v, π1) *
              ((condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) (v, π1)).pmf xy * f xy) =
              if g1 xy = (v, π1) then (treeLaw T).pmf xy * f xy else 0 := by
            intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
            have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, (v, π1)) =
                if g1 xy = (v, π1) then (treeLaw T).pmf xy else 0 := by
              simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
              · simp
              · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
              · simp
            rw [hJ]; by_cases hEq : g1 xy = (v, π1)
            · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
            · simp [hEq]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hRHS_f : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
            (treeLaw T).pmf xy *
              (subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
               subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) =
            ((treeLaw T).map g1).pmf (v, π1) *
              distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2 v (transcriptBefore s t2 xy) -
                subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1 v π1) := by
          rw [hfib_sum]; apply Finset.sum_congr rfl; intro xy hxy
          have hg := (Finset.mem_filter.mp hxy).2
          have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
          have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
          rw [hv, hπ]
        rw [hRHS_f]
        by_cases hlt0 : j < stopRun s m.1 η xy0
        · have hLHS_f : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
              (η / (1 - η)) * ((treeLaw T).pmf xy *
                (if j < stopRun s m.1 η xy then
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)
                else 0)) =
              ((treeLaw T).map g1).pmf (v, π1) * ((η / (1 - η)) *
                distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) := by
            rw [← mul_assoc, mul_comm (((treeLaw T).map g1).pmf (v, π1)), mul_assoc, hfib_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro xy hxy
            have hg := (Finset.mem_filter.mp hxy).2
            have hlt : j < stopRun s m.1 η xy := (hmeas_j xy xy0 (hg.trans hg0.symm)).mpr hlt0
            have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
            have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
            rw [if_pos hlt, hv, hπ]
          rw [hLHS_f]
          apply mul_le_mul_of_nonneg_left _ hpos.le
          have hQ_gt : η < min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) := by
            have := eta_lt_min_prob_of_lt_stopRun s m.1 hη0 hη1 xy0 hjR hlt0
            have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg0
            have hπ0 : transcriptBefore s t1 xy0 = π1 := congrArg Prod.snd hg0
            rwa [hv0, hπ0] at this
          have hQ_le : min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) ≤ 1 / 2 := by
            set q := bitCondProb s m.1 t1 v π1
            rcases le_total q (1 - q) with h | h <;> simp [min_eq_left, min_eq_right, h] <;> linarith
          have hrat_le : η / (1 - η) ≤
              min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) /
              (1 - min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1)) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          exact (mul_le_mul_of_nonneg_right hrat_le hratio.1).trans hratio.2.2
        · have h0L : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
              (η / (1 - η)) * ((treeLaw T).pmf xy *
                (if j < stopRun s m.1 η xy then
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                  subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)
                else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro xy hxy
            have hnot : ¬ (j < stopRun s m.1 η xy) := fun h => hlt0 ((hmeas_j xy xy0 ((Finset.mem_filter.mp hxy).2.trans hg0.symm)).mp h)
            simp [hnot]
          rw [h0L]
          exact mul_nonneg hpos.le hratio.2.1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · have halice : runSpeaker mask s.schedule j = false := by cases h : runSpeaker mask s.schedule j <;> simp_all
      have hinv : ∀ xy b,
          subtreeDeficitY s m.1 b (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) =
          subtreeDeficitY s m.1 b (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy) := fun xy b =>
        subtreeDeficitY_invariant_alice_segment s m.1 b (runEnd_mono mask s.schedule (Nat.le_succ j))
          (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans halice) xy
      have h0L : distExpect (treeLaw T) (fun xy => if j < stopRun s m.1 η xy then
          subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy) else 0) = 0 := by
        simp_rw [hinv, sub_self, ite_self]; exact distExpect_const _ 0
      have h0R : distExpect (treeLaw T) (fun xy =>
          subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
          subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) = 0 := by
        simp_rw [hinv, sub_self]; exact distExpect_const _ 0
      rw [h0L, h0R, mul_zero]
  -- Step C: Combine `hA_m`, `hB_m`, `stopped_deficitX_ge_inversions`, `stopped_deficitY_ge_inversions`,
  -- `inversion_count`, and Markov on `missing`!
  have hinv_lower : ∀ xy : TreeInput T 0 × TreeInput T 1,
      ((T : ℝ) - (R : ℝ) -
        ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s N xy) / binaryEntropy η) / 2 ≤
      (∑ m : {m : Fin T // m.val % 2 = 1},
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
          if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) +
      (∑ m : {m : Fin T // m.val % 2 = 0},
        ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
          if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) := by
    intro xy
    obtain ⟨missing, hmiss, inversions, hinv, hcard⟩ :=
      inversion_count (fun i : Fin T => hitRun s i η xy) (fun i => hitRun_le s i η xy)
        (fun i j heq hlt => hitRun_parity s hη0 hη1 xy i j heq hlt)
    -- Every `i ∈ missing` has `hitRun s i η xy = R`, so `H_i(N) = H_i(runEnd R) > binaryEntropy η`!
    have hbin_pos : 0 < binaryEntropy η := by
      have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hη0.le, hη1.le⟩ hη0
      rwa [binaryEntropy_zero] at this
    have hmiss_le : (missing.card : ℝ) ≤
        ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore s N xy) / binaryEntropy η := by
      have h1 : (missing.card : ℝ) = ∑ k : Fin T, if k ∈ missing then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      apply Finset.sum_le_sum; intro k _
      by_cases hk : k ∈ missing
      · rw [if_pos hk, one_le_div hbin_pos]
        have hEqR : hitRun s k η xy = R := (hmiss k).mp hk
        have hgt : binaryEntropy η < bitCondEntropy s k (runEnd mask s.schedule R)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule R) xy) := by
          cases hR0 : R with
          | zero =>
            rw [runEnd_zero, bitCondEntropy_zero, ← binaryEntropy_half]
            exact binaryEntropy_strictMonoOn ⟨hη0.le, hη1.le⟩ ⟨by norm_num, le_rfl⟩ hη1
          | succ r =>
            have hlt : r < hitRun s k η xy := by omega
            have := ((lt_hitRun_iff s k η xy (by omega)).mp hlt).2 r le_rfl
            simpa [hR0] using this
        have hlast : bitCondEntropy s k (runEnd mask s.schedule R)
            ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule R) xy) =
            bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s N xy) :=
          (bitCondEntropy_invariant_opposite_segment s k (runEnd_le_N mask s.schedule R)
            (fun t hlo _ => by dsimp only [R] at hlo; exact absurd (delivered_lt_runEnd_last mask s.schedule t) (by omega)) xy).symm
        linarith
      · rw [if_neg hk]; exact div_nonneg (bitCondEntropy_nonneg _ _ _ _ _) hbin_pos.le
    -- Identify `inversions.card` with the double sum!
    have hinv_eq : (inversions.card : ℝ) =
        (∑ m : {m : Fin T // m.val % 2 = 1},
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) +
        (∑ m : {m : Fin T // m.val % 2 = 0},
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) := by
      have hcard_sum : (inversions.card : ℝ) = ∑ p : Fin T × Fin T, if p ∈ inversions then (1 : ℝ) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_sum, Fintype.sum_prod_type]
      have hsplit_m : ∑ m : Fin T, ∑ k : Fin T, (if (m, k) ∈ inversions then (1 : ℝ) else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin T => m.val % 2 = 1),
            ∑ k : Fin T, if (m, k) ∈ inversions then (1 : ℝ) else 0) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin T => ¬ m.val % 2 = 1),
            ∑ k : Fin T, if (m, k) ∈ inversions then (1 : ℝ) else 0) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit_m]
      have h1 : (∑ m ∈ Finset.univ.filter (fun m : Fin T => m.val % 2 = 1),
            ∑ k : Fin T, if (m, k) ∈ inversions then (1 : ℝ) else 0) =
          ∑ m : {m : Fin T // m.val % 2 = 1},
            ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
              if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun m : Fin T => m.val % 2 = 1)]
        refine Finset.sum_bij (fun m _ => (⟨m.1, (Finset.mem_filter.mp m.2).2⟩ : {m : Fin T // m.val % 2 = 1}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : {m : Fin T // m.val % 2 = 1} => q.1) h))
          (fun m _ => ⟨⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩, Finset.mem_univ _, rfl⟩) (fun m _ => ?_)
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        simp only [hinv m.1 k, IsInversion]
        have hm1 : m.1.val % 2 = 1 := (Finset.mem_filter.mp m.2).2
        have hm_le := hitRun_le s m.1 η xy
        by_cases hcond : m.1.val < k.val ∧ k.val % 2 = 0
        · have hiff : (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) ↔
              hitRun s k η xy < hitRun s m.1 η xy := by
            constructor
            · rintro ⟨_, _, _, h⟩; exact h
            · intro h; exact ⟨hcond.1, by omega, lt_of_lt_of_le h hm_le, h⟩
          rw [if_pos hcond]
          by_cases hlt : hitRun s k η xy < hitRun s m.1 η xy
          · rw [if_pos hlt, if_pos (hiff.mpr hlt)]
          · rw [if_neg hlt, if_neg (mt hiff.mp hlt)]
        · have hnot : ¬ (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) := by
            rintro ⟨h1, h2, _, _⟩; apply hcond; exact ⟨h1, by omega⟩
          rw [if_neg hcond, if_neg hnot]
      have h2 : (∑ m ∈ Finset.univ.filter (fun m : Fin T => ¬ m.val % 2 = 1),
            ∑ k : Fin T, if (m, k) ∈ inversions then (1 : ℝ) else 0) =
          ∑ m : {m : Fin T // m.val % 2 = 0},
            ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
              if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun m : Fin T => ¬ m.val % 2 = 1)]
        refine Finset.sum_bij (fun m _ => (⟨m.1, by have := (Finset.mem_filter.mp m.2).2; omega⟩ : {m : Fin T // m.val % 2 = 0}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : {m : Fin T // m.val % 2 = 0} => q.1) h))
          (fun m _ => ⟨⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := m.2; omega⟩⟩, Finset.mem_univ _, rfl⟩) (fun m _ => ?_)
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        simp only [hinv m.1 k, IsInversion]
        have hm0 : m.1.val % 2 = 0 := by have := (Finset.mem_filter.mp m.2).2; omega
        have hm_le := hitRun_le s m.1 η xy
        by_cases hcond : m.1.val < k.val ∧ k.val % 2 = 1
        · have hiff : (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) ↔
              hitRun s k η xy < hitRun s m.1 η xy := by
            constructor
            · rintro ⟨_, _, _, h⟩; exact h
            · intro h; exact ⟨hcond.1, by omega, lt_of_lt_of_le h hm_le, h⟩
          rw [if_pos hcond]
          by_cases hlt : hitRun s k η xy < hitRun s m.1 η xy
          · rw [if_pos hlt, if_pos (hiff.mpr hlt)]
          · rw [if_neg hlt, if_neg (mt hiff.mp hlt)]
        · have hnot : ¬ (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) := by
            rintro ⟨h1, h2, _, _⟩; apply hcond; exact ⟨h1, by omega⟩
          rw [if_neg hcond, if_neg hnot]
      rw [h1, h2]
    have hcardR : (T : ℝ) ≤ (missing.card : ℝ) + (R : ℝ) + 2 * (inversions.card : ℝ) := by exact_mod_cast hcard
    linarith
  -- Take expectation of `hinv_lower` and combine!
  have hexp_inv : ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) / 2 ≤
      (∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect (treeLaw T) (fun xy =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0)) +
      (∑ m : {m : Fin T // m.val % 2 = 0},
        distExpect (treeLaw T) (fun xy =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0)) := by
    have h1 := distExpect_mono (treeLaw T) hinv_lower
    rw [distExpect_add, distExpect_finset_sum, distExpect_finset_sum] at h1
    refine le_trans ?_ h1
    have hLHS_eq : distExpect (treeLaw T) (fun xy =>
        ((T : ℝ) - (R : ℝ) -
          ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s N xy) / binaryEntropy η) / 2) =
        ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [distExpect_mul_const, distExpect_sub, distExpect_const, distExpect_finset_sum]
      simp_rw [distExpect_mul_const]
      rw [← Finset.sum_mul, bitCondEntropy_sum_end]
    rw [hLHS_eq]
  have h1h_nn : 0 ≤ 1 - binaryEntropy η := by
    linarith [binaryEntropy_le_one hη0.le (by linarith : η ≤ 1)]
  have hη_nn : 0 ≤ η / (1 - η) := div_nonneg hη0.le (by linarith)
  have hsum_A : (η / (1 - η)) * ((1 - binaryEntropy η) *
      ∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect (treeLaw T) (fun xy =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0)) ≤ offPathWasteA s := by
    unfold offPathWasteA
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro m _
    exact (mul_le_mul_of_nonneg_left (stopped_deficitX_ge_inversions s m.1 m.2 hη0 hη1) hη_nn).trans (hA_m m)
  have hsum_B : (η / (1 - η)) * ((1 - binaryEntropy η) *
      ∑ m : {m : Fin T // m.val % 2 = 0},
        distExpect (treeLaw T) (fun xy =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0)) ≤ offPathWasteB s := by
    unfold offPathWasteB
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro m _
    exact (mul_le_mul_of_nonneg_left (stopped_deficitY_ge_inversions s m.1 m.2 hη0 hη1) hη_nn).trans (hB_m m)
  have hcomb : (η / (1 - η)) * (1 - binaryEntropy η) *
      (((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) / 2) ≤ offPathWasteA s + offPathWasteB s := by
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (mul_nonneg hη_nn h1h_nn)
    linarith
  linarith

/-- **Single-threshold noiseless trade-off (used in Lemma 4 `lem:rigidity`):**
For any `η₁ ∈ (0, 1/2)`, setting `κ₁ := η₁ * (1 - h_2(η₁)) / (2 * (1 - η₁))`,
`(1 + κ₁) * T ≤ M + κ₁ * R + (1 + κ₁ / h_2(η₁)) * e_H`. -/
theorem noiseless_single_threshold_tradeoff {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {η₁ : ℝ} (hη0 : 0 < η₁) (hη1 : η₁ < 1 / 2) :
    let κ₁ := (η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)
    let R := (computeRuns mask s.schedule).length
    (1 + κ₁) * (T : ℝ) ≤
      (Fintype.card (Delivered mask) : ℝ) + κ₁ * (R : ℝ) +
        (1 + κ₁ / binaryEntropy η₁) * pathEntropyErr s := by
  intro κ₁ R
  have h1 := noiseless_on_off_decomposition s
  have h2 := noiseless_single_threshold_waste s hη0 hη1
  dsimp only [κ₁, R] at *
  have hrew : ((η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η₁) =
      ((η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)) * (T : ℝ) -
      ((η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)) * (R : ℝ) -
      (((η₁ / (1 - η₁)) * ((1 - binaryEntropy η₁) / 2)) / binaryEntropy η₁) * pathEntropyErr s := by ring
  linarith

/-- **Theorem 1 (`thm:noiseless`): Noiseless run-length trade-off for `π_tree`.**
For every deterministic noiseless strategy `s` on `π_tree` with delivered-slot mask `mask`
(`M = |Delivered mask|`, `R = (computeRuns mask s.schedule).length`) and every `η₀ ∈ (0, 1/2)`:
`(1 + kappaFn η₀) * T ≤ M + kappaFn η₀ * R + (1 + constCFn η₀) * pathEntropyErr s`. -/
theorem noiseless_run_length_tradeoff {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    {η₀ : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < 1 / 2) :
    let R := (computeRuns mask s.schedule).length
    (1 + kappaFn η₀) * (T : ℝ) ≤
      (Fintype.card (Delivered mask) : ℝ) + kappaFn η₀ * (R : ℝ) +
        (1 + constCFn η₀) * pathEntropyErr s := by
  intro R
  -- Layer-cake integration of `stopped_deficitX_ge_inversions` + `stopped_deficitY_ge_inversions` over `η ∈ [η₀, 1/2]`!
  -- First, for each `m` odd, `∫ η in η₀..(1/2), E[D_{B_m}^X(stopRun m η)] / (1 - η)^2 ≤ E[D_{1-B_m}^X(N)]`!
  -- Wait: `E[D_{B_m}^X(stopRun m η)]` is a finite sum over `(j, v, π1)` of `(if η < Q^*(j, v, π1) then w else 0)`!
  -- Let's define `Qstar m j xy := min_{r ≤ j} min(q_m(r), 1 - q_m(r))`!
  let Qmin (m : Fin T) (r : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
    min (bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule r) xy))
        (1 - bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule r) xy))
  let Qstar (m : Fin T) (j : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
    (Finset.range (j + 1)).inf' (⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩) (fun r => Qmin m r xy)
  have hQmin_bounds : ∀ m r xy, 0 ≤ Qmin m r xy ∧ Qmin m r xy ≤ 1 / 2 := by
    intro m r xy
    set q := bitCondProb s m (runEnd mask s.schedule r) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (transcriptBefore s (runEnd mask s.schedule r) xy)
    have hq0 : 0 ≤ q := ProbDist.nonneg _ _
    have hq1 : q ≤ 1 := by
      have hsum := (condDist ((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 m,
         ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy')))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy)).sum_one
      rw [Fintype.sum_bool] at hsum
      have hnn := ProbDist.nonneg (condDist ((treeLaw T).map fun xy' =>
        ((treeProtocol T).transcript xy'.1 xy'.2 m,
         ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy')))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s (runEnd mask s.schedule r) xy)) false
      change q + _ = 1 at hsum
      linarith
    refine ⟨le_min hq0 (by linarith), ?_⟩
    change min q (1 - q) ≤ 1 / 2
    rcases le_total q (1 - q) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hQstar_iff : ∀ m (j : ℕ) (hj : j < R) xy {η : ℝ}, 0 < η → η < 1 / 2 →
      (j < stopRun s m η xy ↔ η < Qstar m j xy) := by
    intro m j hj xy η hη0' hη1'
    rw [lt_stopRun_iff s m η xy hj]
    constructor
    · intro hall
      exact (Finset.lt_inf'_iff (s := Finset.range (j + 1)) (H := ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩)
        (f := fun r => Qmin m r xy)).mpr fun r hr => by
        have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        have hlt_r : r < stopRun s m η xy :=
          (lt_stopRun_iff s m η xy (lt_of_le_of_lt hrj hj)).mpr (fun i hi => hall i (lt_of_lt_of_le hi hrj))
        exact eta_lt_min_prob_of_lt_stopRun s m hη0' hη1' xy (lt_of_le_of_lt hrj hj) hlt_r
    · intro hlt_inf r hr
      have hall := (Finset.lt_inf'_iff (s := Finset.range (j + 1)) (H := ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩)
        (f := fun r => Qmin m r xy)).mp hlt_inf
      have hlt : η < Qmin m (r + 1) xy := hall (r + 1) (Finset.mem_range.mpr (by omega))
      have hQb := hQmin_bounds m (r + 1) xy
      have hHQ : binaryEntropy (Qmin m (r + 1) xy) =
          bitCondEntropy s m (runEnd mask s.schedule (r + 1)) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy) := by
        rw [bitCondEntropy_eq_binaryEntropy]
        set q := bitCondProb s m (runEnd mask s.schedule (r + 1)) ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (r + 1)) xy)
        change binaryEntropy (min q (1 - q)) = binaryEntropy q
        rcases le_total q (1 - q) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, binaryEntropy_symm]
      rw [← hHQ]
      exact binaryEntropy_strictMonoOn ⟨hη0'.le, hη1'.le⟩ hQb hlt
  have hQstar_bounds : ∀ m j xy, 0 ≤ Qstar m j xy ∧ Qstar m j xy ≤ Qmin m j xy := by
    intro m j xy
    refine ⟨Finset.le_inf' _ _ (fun r _ => (hQmin_bounds m r xy).1),
      Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self j))⟩
  -- Helper: `IntervalIntegrable` of `fun η => if η < a then c / (1 - η)^2 else 0` on `[η₀, 1/2]`!
  have hint_ind : ∀ (a c : ℝ),
      IntervalIntegrable (fun η : ℝ => if η < a then c / (1 - η) ^ 2 else 0) volume η₀ (1 / 2 : ℝ) := by
    intro a c
    have hcont : ContinuousOn (fun η : ℝ => c / (1 - η) ^ 2) (uIcc η₀ (1 / 2 : ℝ)) := by
      rw [uIcc_of_le hη1.le]
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht => pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2])))
    by_cases h1 : a ≤ η₀
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ η ∂(volume.restrict (uIoc η₀ (1 / 2 : ℝ))), _ = _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with η hmem
      rw [uIoc_of_le hη1.le] at hmem; rw [if_neg (by linarith [hmem.1])]
    · by_cases h2 : 1 / 2 ≤ a
      · refine hcont.intervalIntegrable.congr_ae ?_
        change ∀ᵐ η ∂(volume.restrict (uIoc η₀ (1 / 2 : ℝ))), _ = _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        have hne_ae : ∀ᵐ η : ℝ ∂volume, η ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton (1 / 2 : ℝ)
        filter_upwards [hne_ae] with η hne hmem
        rw [uIoc_of_le hη1.le] at hmem; rw [if_pos (lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hne) h2)]
      · push_neg at h1 h2
        have hi1 : IntervalIntegrable (fun η : ℝ => if η < a then c / (1 - η) ^ 2 else 0) volume η₀ a := by
          refine ((hcont.mono (by rw [uIcc_of_le h1.le, uIcc_of_le hη1.le]; exact Set.Icc_subset_Icc_right h2.le)).intervalIntegrable).congr_ae ?_
          change ∀ᵐ η ∂(volume.restrict (uIoc η₀ a)), _ = _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
          have hne_ae : ∀ᵐ η : ℝ ∂volume, η ≠ a := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton a
          filter_upwards [hne_ae] with η hne hmem
          rw [uIoc_of_le h1.le] at hmem; rw [if_pos (lt_of_le_of_ne hmem.2 hne)]
        have hi2 : IntervalIntegrable (fun η : ℝ => if η < a then c / (1 - η) ^ 2 else 0) volume a (1 / 2 : ℝ) := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          change ∀ᵐ η ∂(volume.restrict (uIoc a (1 / 2 : ℝ))), _ = _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
          filter_upwards with η hmem
          rw [uIoc_of_le h2.le] at hmem; rw [if_neg (by linarith [hmem.1])]
        exact hi1.trans hi2
  -- Now prove the exact layer-cake lower bound:
  -- `∫ η in η₀..(1/2), (1 / (1 - η)^2) * ((1 - binaryEntropy η) / 2) * (T - R - e_H / binaryEntropy η) ≤ offPathWasteA + offPathWasteB`!
  -- First, for EVERY `η ∈ (η₀, 1/2)`:
  -- `((1 - h_2(η)) / 2) * (T - R - e_H / h_2(η)) ≤ ∑_{m odd} E[D_{B_m}^X(stopRun m η)] + ∑_{m even} E[D_{B_m}^Y(stopRun m η)]`!
  have hpoint_η : ∀ η : ℝ, η₀ < η → η < 1 / 2 →
      ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) *
        ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) ≤
      (∑ m : {m : Fin T // m.val % 2 = 1},
        ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) +
      (∑ m : {m : Fin T // m.val % 2 = 0},
        ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) := by
    intro η hη_lo hη_hi
    have hη_pos : 0 < η := lt_trans hη0 hη_lo
    have h1η_pos : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
    -- Rewrite RHS by pulling `/ (1 - η)^2` out and telescoping back to `stopRun`!
    have hRHS_A : (∑ m : {m : Fin T // m.val % 2 = 1},
        ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) =
        (∑ m : {m : Fin T // m.val % 2 = 1},
          distExpect (treeLaw T) (fun xy =>
            subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
              (runEnd mask s.schedule (stopRun s m.1 η xy))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy))) / (1 - η) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro m _
      rw [← distExpect_finset_sum]
      simp_rw [div_eq_mul_inv]
      rw [← distExpect_mul_const]; congr 1; funext xy
      have h0 : subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitX_zero s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) xy
      have hle := stopRun_le s m.1 η xy
      have hsum : ∑ j ∈ Finset.range R,
          (if η < Qstar m.1 j xy then
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) =
          (∑ j ∈ Finset.range (stopRun s m.1 η xy),
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy))) * ((1 - η) ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        have hcongr : ∀ j ∈ Finset.range R,
            (if η < Qstar m.1 j xy then
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) =
            (if j < stopRun s m.1 η xy then
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) := by
          intro j hj; exact if_congr (hQstar_iff m.1 j (Finset.mem_range.mp hj) xy hη_pos hη_hi).symm rfl rfl
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsum, Finset.sum_range_sub (fun j =>
        subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy))]; rw [h0, sub_zero]
    have hRHS_B : (∑ m : {m : Fin T // m.val % 2 = 0},
        ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) =
        (∑ m : {m : Fin T // m.val % 2 = 0},
          distExpect (treeLaw T) (fun xy =>
            subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1)
              (runEnd mask s.schedule (stopRun s m.1 η xy))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (stopRun s m.1 η xy)) xy))) / (1 - η) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro m _
      rw [← distExpect_finset_sum]
      simp_rw [div_eq_mul_inv]
      rw [← distExpect_mul_const]; congr 1; funext xy
      have h0 : subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule 0)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
        generalize hr : runEnd mask s.schedule 0 = t0
        rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitY_zero s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) xy
      have hle := stopRun_le s m.1 η xy
      have hsum : ∑ j ∈ Finset.range R,
          (if η < Qstar m.1 j xy then
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) =
          (∑ j ∈ Finset.range (stopRun s m.1 η xy),
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy))) * ((1 - η) ^ 2)⁻¹ := by
        rw [Finset.sum_mul]
        have hcongr : ∀ j ∈ Finset.range R,
            (if η < Qstar m.1 j xy then
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) =
            (if j < stopRun s m.1 η xy then
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) * ((1 - η) ^ 2)⁻¹ else 0) := by
          intro j hj; exact if_congr (hQstar_iff m.1 j (Finset.mem_range.mp hj) xy hη_pos hη_hi).symm rfl rfl
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hsum, Finset.sum_range_sub (fun j =>
        subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy))]; rw [h0, sub_zero]
    rw [hRHS_A, hRHS_B, ← add_div]
    -- Apply `stopped_deficitX_ge_inversions` + `stopped_deficitY_ge_inversions` + `inversion_count`!
    rw [show (1 - binaryEntropy η) / (2 * (1 - η) ^ 2) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) =
        ((1 - binaryEntropy η) * (((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) / 2)) / (1 - η) ^ 2 by
          field_simp [h1η_pos.ne']]
    apply div_le_div_of_nonneg_right _ h1η_pos.le
    have h1h_nn : 0 ≤ 1 - binaryEntropy η := by linarith [binaryEntropy_le_one hη_pos.le (by linarith : η ≤ 1)]
    have hinv_lower : ∀ xy : TreeInput T 0 × TreeInput T 1,
        ((T : ℝ) - (R : ℝ) -
          ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s N xy) / binaryEntropy η) / 2 ≤
        (∑ m : {m : Fin T // m.val % 2 = 1},
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) +
        (∑ m : {m : Fin T // m.val % 2 = 0},
          ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
            if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) := by
      intro xy
      obtain ⟨missing, hmiss, inversions, hinv, hcard⟩ :=
        inversion_count (fun i : Fin T => hitRun s i η xy) (fun i => hitRun_le s i η xy)
          (fun i j heq hlt => hitRun_parity s hη_pos hη_hi xy i j heq hlt)
      have hbin_pos : 0 < binaryEntropy η := by
        have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hη_pos.le, hη_hi.le⟩ hη_pos
        rwa [binaryEntropy_zero] at this
      have hmiss_le : (missing.card : ℝ) ≤
          ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s N xy) / binaryEntropy η := by
        have h1 : (missing.card : ℝ) = ∑ k : Fin T, if k ∈ missing then (1 : ℝ) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1]; apply Finset.sum_le_sum; intro k _
        by_cases hk : k ∈ missing
        · rw [if_pos hk, one_le_div hbin_pos]
          have hEqR : hitRun s k η xy = R := (hmiss k).mp hk
          have hgt : binaryEntropy η < bitCondEntropy s k (runEnd mask s.schedule R)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule R) xy) := by
            cases hR0 : R with
            | zero =>
              rw [runEnd_zero, bitCondEntropy_zero, ← binaryEntropy_half]
              exact binaryEntropy_strictMonoOn ⟨hη_pos.le, hη_hi.le⟩ ⟨by norm_num, le_rfl⟩ hη_hi
            | succ r =>
              have := ((lt_hitRun_iff s k η xy (by omega)).mp (by omega : r < hitRun s k η xy)).2 r le_rfl
              simpa [hR0] using this
          have hlast : bitCondEntropy s k (runEnd mask s.schedule R)
              ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule R) xy) =
              bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
              (transcriptBefore s N xy) :=
            (bitCondEntropy_invariant_opposite_segment s k (runEnd_le_N mask s.schedule R)
              (fun t hlo _ => by dsimp only [R] at hlo; exact absurd (delivered_lt_runEnd_last mask s.schedule t) (by omega)) xy).symm
          linarith
        · rw [if_neg hk]; exact div_nonneg (bitCondEntropy_nonneg _ _ _ _ _) hbin_pos.le
      have hinv_eq : (inversions.card : ℝ) =
          (∑ m : {m : Fin T // m.val % 2 = 1},
            ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 0),
              if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) +
          (∑ m : {m : Fin T // m.val % 2 = 0},
            ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.1.val < k.val ∧ k.val % 2 = 1),
              if hitRun s k η xy < hitRun s m.1 η xy then (1 : ℝ) else 0) := by
        have hcard_sum : (inversions.card : ℝ) = ∑ p : Fin T × Fin T, if p ∈ inversions then (1 : ℝ) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_sum, Fintype.sum_prod_type]
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin T))) (fun m : Fin T => m.val % 2 = 1)]
        congr 1
        · rw [← Finset.sum_coe_sort (Finset.univ.filter fun m : Fin T => m.val % 2 = 1)]
          refine Finset.sum_bij (fun m _ => (⟨m.1, (Finset.mem_filter.mp m.2).2⟩ : {m : Fin T // m.val % 2 = 1}))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : {m : Fin T // m.val % 2 = 1} => q.1) h))
            (fun m _ => ⟨⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩, Finset.mem_univ _, rfl⟩) (fun m _ => ?_)
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _
          simp only [hinv m.1 k, IsInversion]; have hm1 : m.1.val % 2 = 1 := (Finset.mem_filter.mp m.2).2
          have hm_le := hitRun_le s m.1 η xy
          by_cases hcond : m.1.val < k.val ∧ k.val % 2 = 0
          · have hiff : (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) ↔
                hitRun s k η xy < hitRun s m.1 η xy := ⟨fun h => h.2.2.2, fun h => ⟨hcond.1, by omega, lt_of_lt_of_le h hm_le, h⟩⟩
            rw [if_pos hcond]; exact if_congr hiff rfl rfl
          · have hnot : ¬ (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) := by
              rintro ⟨h1, h2, _, _⟩; exact hcond ⟨h1, by omega⟩
            rw [if_neg hcond, if_neg hnot]
        · rw [← Finset.sum_coe_sort (Finset.univ.filter fun m : Fin T => ¬ m.val % 2 = 1)]
          refine Finset.sum_bij (fun m _ => (⟨m.1, by have := (Finset.mem_filter.mp m.2).2; omega⟩ : {m : Fin T // m.val % 2 = 0}))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (fun q : {m : Fin T // m.val % 2 = 0} => q.1) h))
            (fun m _ => ⟨⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := m.2; omega⟩⟩, Finset.mem_univ _, rfl⟩) (fun m _ => ?_)
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _
          simp only [hinv m.1 k, IsInversion]; have hm0 : m.1.val % 2 = 0 := by have := (Finset.mem_filter.mp m.2).2; omega
          have hm_le := hitRun_le s m.1 η xy
          by_cases hcond : m.1.val < k.val ∧ k.val % 2 = 1
          · have hiff : (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) ↔
                hitRun s k η xy < hitRun s m.1 η xy := ⟨fun h => h.2.2.2, fun h => ⟨hcond.1, by omega, lt_of_lt_of_le h hm_le, h⟩⟩
            rw [if_pos hcond]; exact if_congr hiff rfl rfl
          · have hnot : ¬ (m.1 < k ∧ m.1.val % 2 ≠ k.val % 2 ∧ hitRun s k η xy < R ∧ hitRun s k η xy < hitRun s m.1 η xy) := by
              rintro ⟨h1, h2, _, _⟩; exact hcond ⟨h1, by omega⟩
            rw [if_neg hcond, if_neg hnot]
      have hcardR : (T : ℝ) ≤ (missing.card : ℝ) + (R : ℝ) + 2 * (inversions.card : ℝ) := by exact_mod_cast hcard
      linarith
    have h1 := distExpect_mono (treeLaw T) hinv_lower
    rw [distExpect_add, distExpect_finset_sum, distExpect_finset_sum] at h1
    have hLHS_eq : distExpect (treeLaw T) (fun xy =>
        ((T : ℝ) - (R : ℝ) -
          ∑ k : Fin T, bitCondEntropy s k N ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
            (transcriptBefore s N xy) / binaryEntropy η) / 2) =
        ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [distExpect_mul_const, distExpect_sub, distExpect_const, distExpect_finset_sum]
      simp_rw [distExpect_mul_const]; rw [← Finset.sum_mul, bitCondEntropy_sum_end]
    rw [hLHS_eq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 h1h_nn
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
    refine hmul.trans (add_le_add ?_ ?_)
    · exact Finset.sum_le_sum fun m _ => stopped_deficitX_ge_inversions s m.1 m.2 hη_pos hη_hi
    · exact Finset.sum_le_sum fun m _ => stopped_deficitY_ge_inversions s m.1 m.2 hη_pos hη_hi
  -- Integrate `hpoint_η` over `η ∈ [η₀, 1/2]`!
  have hcont_L1 : ContinuousOn (fun η : ℝ => (1 - binaryEntropy η) / (1 - η) ^ 2) (uIcc η₀ (1 / 2 : ℝ)) := by
    rw [uIcc_of_le hη1.le]
    exact (continuousOn_const.sub (continuousOn_binaryEntropy.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).div
      ((continuousOn_const.sub continuousOn_id).pow 2) (fun t ht => pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2])))
  have hcont_L2 : ContinuousOn (fun η : ℝ => (1 - binaryEntropy η) / ((1 - η) ^ 2 * binaryEntropy η)) (uIcc η₀ (1 / 2 : ℝ)) := by
    rw [uIcc_of_le hη1.le]
    exact (continuousOn_const.sub (continuousOn_binaryEntropy.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).div
      (((continuousOn_const.sub continuousOn_id).pow 2).mul (continuousOn_binaryEntropy.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      (fun t ht => mul_ne_zero (pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2]))) (by
        have hpos : 0 < binaryEntropy t := by
          have := binaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨lt_of_lt_of_le hη0 ht.1 |>.le, ht.2⟩ (lt_of_lt_of_le hη0 ht.1)
          rwa [binaryEntropy_zero] at this
        exact hpos.ne'))
  have hint_LHS : IntervalIntegrable (fun η : ℝ =>
      ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η))
      volume η₀ (1 / 2 : ℝ) := by
    have hEq : (fun η : ℝ => ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η)) =
        fun η => (((T : ℝ) - (R : ℝ)) / 2) * ((1 - binaryEntropy η) / (1 - η) ^ 2) -
                 (pathEntropyErr s / 2) * ((1 - binaryEntropy η) / ((1 - η) ^ 2 * binaryEntropy η)) := by
      funext η
      by_cases h1 : 1 - η = 0 <;> by_cases h2 : binaryEntropy η = 0
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]; ring
      · field_simp [h1, h2]
    rw [hEq]
    exact (hcont_L1.intervalIntegrable.const_mul _).sub (hcont_L2.intervalIntegrable.const_mul _)
  have hint_RHS_A : IntervalIntegrable (fun η : ℝ =>
      ∑ m : {m : Fin T // m.val % 2 = 1}, ∑ j ∈ Finset.range R,
        distExpect (treeLaw T) (fun xy =>
          if η < Qstar m.1 j xy then
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
          else 0)) volume η₀ (1 / 2 : ℝ) := by
    apply intervalIntegrable_finset_sum; intro m _
    apply intervalIntegrable_finset_sum; intro j _
    unfold distExpect
    apply intervalIntegrable_finset_sum; intro xy _
    have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
        (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
         subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
        fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
          (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
           subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
      funext η; split_ifs <;> ring
    rw [hrew]; exact hint_ind _ _
  have hint_RHS_B : IntervalIntegrable (fun η : ℝ =>
      ∑ m : {m : Fin T // m.val % 2 = 0}, ∑ j ∈ Finset.range R,
        distExpect (treeLaw T) (fun xy =>
          if η < Qstar m.1 j xy then
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
          else 0)) volume η₀ (1 / 2 : ℝ) := by
    apply intervalIntegrable_finset_sum; intro m _
    apply intervalIntegrable_finset_sum; intro j _
    unfold distExpect
    apply intervalIntegrable_finset_sum; intro xy _
    have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
        (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
         subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
          ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
        fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
          (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
           subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
      funext η; split_ifs <;> ring
    rw [hrew]; exact hint_ind _ _
  have hint_ineq : ∫ η in η₀..(1 / 2 : ℝ),
      ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) ≤
      (∫ η in η₀..(1 / 2 : ℝ),
        ∑ m : {m : Fin T // m.val % 2 = 1}, ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) +
      (∫ η in η₀..(1 / 2 : ℝ),
        ∑ m : {m : Fin T // m.val % 2 = 0}, ∑ j ∈ Finset.range R,
          distExpect (treeLaw T) (fun xy =>
            if η < Qstar m.1 j xy then
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
            else 0)) := by
    rw [← integral_add hint_RHS_A hint_RHS_B]
    apply integral_mono_ae_restrict hη1.le hint_LHS (hint_RHS_A.add hint_RHS_B)
    change ∀ᵐ η ∂(volume.restrict (Set.Icc η₀ (1 / 2 : ℝ))), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne_l : ∀ᵐ η : ℝ ∂volume, η ≠ η₀ := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton η₀
    have hne_r : ∀ᵐ η : ℝ ∂volume, η ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton (1 / 2 : ℝ)
    filter_upwards [hne_l, hne_r] with η hnel hner hmem
    exact hpoint_η η (lt_of_le_of_ne hmem.1 (Ne.symm hnel)) (lt_of_le_of_ne hmem.2 hner)
  -- Evaluate LHS integral as `kappaFn η₀ * (T - R) - constCFn η₀ * pathEntropyErr s`!
  have hLHS_int : ∫ η in η₀..(1 / 2 : ℝ),
      ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η) =
      kappaFn η₀ * ((T : ℝ) - (R : ℝ)) - constCFn η₀ * pathEntropyErr s := by
    have hEq : (fun η : ℝ => ((1 - binaryEntropy η) / (2 * (1 - η) ^ 2)) * ((T : ℝ) - (R : ℝ) - pathEntropyErr s / binaryEntropy η)) =
        fun η => (((T : ℝ) - (R : ℝ)) / 2) * ((1 - binaryEntropy η) / (1 - η) ^ 2) -
                 (pathEntropyErr s / 2) * ((1 - binaryEntropy η) / ((1 - η) ^ 2 * binaryEntropy η)) := by
      funext η
      by_cases h1 : 1 - η = 0 <;> by_cases h2 : binaryEntropy η = 0
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]; ring
      · field_simp [h1, h2]
    rw [hEq, integral_sub (hcont_L1.intervalIntegrable.const_mul _) (hcont_L2.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold kappaFn constCFn; ring
  -- Bound the two RHS integrals by `offPathWasteA s` and `offPathWasteB s` via `layer_cake_integral_le` + `subtreeDeficitX/Y_step_ratio`!
  have hRHS_A_le : (∫ η in η₀..(1 / 2 : ℝ),
      ∑ m : {m : Fin T // m.val % 2 = 1}, ∑ j ∈ Finset.range R,
        distExpect (treeLaw T) (fun xy =>
          if η < Qstar m.1 j xy then
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
          else 0)) ≤ offPathWasteA s := by
    rw [intervalIntegral_sum]
    · unfold offPathWasteA; apply Finset.sum_le_sum; intro m _
      rw [intervalIntegral_sum]
      · -- Telescope `offPathWasteA` term over `j ∈ Finset.range R`
        have htel_RHS : distExpect (treeLaw T) (fun xy =>
            subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) =
            ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
              subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
          rw [← distExpect_finset_sum]; congr 1; funext xy
          rw [← subtreeDeficitX_runEnd_last s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy]
          have h0 : subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule 0)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
            generalize hr : runEnd mask s.schedule 0 = t0
            rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitX_zero s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy
          have hsum := Finset.sum_range_sub (fun j =>
            subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) R
          linarith
        rw [htel_RHS]; apply Finset.sum_le_sum; intro j hj
        have hjR : j < R := Finset.mem_range.mp hj
        by_cases hsp : runSpeaker mask s.schedule j = false
        · let t1 := runEnd mask s.schedule j
          let t2 := runEnd mask s.schedule (j + 1)
          let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t1 xy)
          have hQstar_meas : ∀ xy₁ xy₂, g1 xy₁ = g1 xy₂ → Qstar m.1 j xy₁ = Qstar m.1 j xy₂ := by
            intro xy₁ xy₂ hEq
            have hv : (treeProtocol T).prefix xy₁.1 xy₁.2 m.1.val m.1.isLt.le =
                (treeProtocol T).prefix xy₂.1 xy₂.2 m.1.val m.1.isLt.le := congrArg Prod.fst hEq
            have hπ : ∀ r ≤ j, transcriptBefore s (runEnd mask s.schedule r) xy₁ =
                transcriptBefore s (runEnd mask s.schedule r) xy₂ := by
              intro r hr; funext ⟨d, hd⟩
              exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hr)⟩
            dsimp only [Qstar]
            exact Finset.inf'_congr (⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩) rfl fun r hr => by
              have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
              simp only [Qmin, hv, hπ r hrj]
          -- Pull `∫` inside `distExpect`, group by `g1`, and apply `layer_cake_integral_le` + `subtreeDeficitX_step_ratio`!
          unfold distExpect
          rw [intervalIntegral_sum]
          · rw [← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
                ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.sum_le_sum; intro ⟨v, π1⟩ _
            by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g1 xy = (v, π1)).Nonempty
            · obtain ⟨xy0, hxy0⟩ := hne
              have hg0 : g1 xy0 = (v, π1) := (Finset.mem_filter.mp hxy0).2
              have hpos : 0 < ((treeLaw T).map g1).pmf (v, π1) := by
                have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
                rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g1 xy0)
              have hratio := subtreeDeficitX_step_ratio s m.1 m.2 (runEnd_mono mask s.schedule (Nat.le_succ j))
                (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hsp) v π1 hpos
              have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf (v, π1) := by
                rw [probDist_map_snd]; exact hpos
              have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
                  ((treeLaw T).map g1).pmf (v, π1) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) f =
                  ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)), (treeLaw T).pmf xy * f xy := by
                intro f; unfold distExpect; rw [Finset.mul_sum]
                have hterm : ∀ xy, ((treeLaw T).map g1).pmf (v, π1) *
                    ((condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) (v, π1)).pmf xy * f xy) =
                    if g1 xy = (v, π1) then (treeLaw T).pmf xy * f xy else 0 := by
                  intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
                  have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, (v, π1)) =
                      if g1 xy = (v, π1) then (treeLaw T).pmf xy else 0 := by
                    simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
                    · simp
                    · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
                    · simp
                  rw [hJ]; by_cases hEq : g1 xy = (v, π1)
                  · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
                  · simp [hEq]
                simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
              -- Pull `∫ η, if η < Qstar xy0 then 1/(1-η)^2 else 0` out of the fiber sum!
              set I0 := ∫ η in η₀..(1 / 2 : ℝ), (if η < Qstar m.1 j xy0 then (1 : ℝ) / (1 - η) ^ 2 else 0)
              have hLHS_fib : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
                  ∫ η in η₀..(1 / 2 : ℝ), (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
                    (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                     subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) / (1 - η) ^ 2 else 0) =
                  ((treeLaw T).map g1).pmf (v, π1) * (I0 *
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                      subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                      subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) := by
                rw [← mul_assoc, mul_comm (((treeLaw T).map g1).pmf (v, π1)), mul_assoc, hfib_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro xy hxy
                have hg := (Finset.mem_filter.mp hxy).2
                have hQeq := hQstar_meas xy xy0 (hg.trans hg0.symm)
                have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
                have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
                rw [hQeq, hv, hπ]
                have hconst : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy0 then
                    (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                     subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1) / (1 - η) ^ 2 else 0)) =
                    fun η => ((treeLaw T).pmf xy *
                      (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                       subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) *
                      (if η < Qstar m.1 j xy0 then (1 : ℝ) / (1 - η) ^ 2 else 0) := by
                  funext η; split_ifs <;> ring
                rw [hconst, intervalIntegral.integral_const_mul]; ring
              have hRHS_fib : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
                  (treeLaw T).pmf xy *
                    (subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                     subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) =
                  ((treeLaw T).map g1).pmf (v, π1) *
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2 v (transcriptBefore s t2 xy) -
                      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1 v π1) := by
                rw [hfib_sum]; apply Finset.sum_congr rfl; intro xy hxy
                have hg := (Finset.mem_filter.mp hxy).2
                have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
                have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
                rw [hv, hπ]
              rw [hLHS_fib, hRHS_fib]
              apply mul_le_mul_of_nonneg_left _ hpos.le
              have hQb := hQstar_bounds m.1 j xy0
              have hQmb := hQmin_bounds m.1 j xy0
              have hI0_le : I0 ≤ Qmin m.1 j xy0 / (1 - Qmin m.1 j xy0) := by
                refine (layer_cake_integral_le hη0 hη1 hQb.1 (hQb.2.trans hQmb.2)).trans ?_
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
              have hQeq_v : Qmin m.1 j xy0 = min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) := by
                dsimp only [Qmin, t1]
                have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg0
                have hπ0 : transcriptBefore s t1 xy0 = π1 := congrArg Prod.snd hg0
                rw [hv0, hπ0]
              rw [hQeq_v] at hI0_le
              exact (mul_le_mul_of_nonneg_right hI0_le hratio.1).trans hratio.2.2
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          · intro xy _
            have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
                (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
                 subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
                fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
                  (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                    (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
                   subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                    (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
              funext η; split_ifs <;> ring
            rw [hrew]; exact hint_ind _ _
        · have hbob : runSpeaker mask s.schedule j = true := by cases h : runSpeaker mask s.schedule j <;> simp_all
          have hinv : ∀ xy b,
              subtreeDeficitX s m.1 b (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) =
              subtreeDeficitX s m.1 b (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy) := fun xy b =>
            subtreeDeficitX_invariant_bob_segment s m.1 b (runEnd_mono mask s.schedule (Nat.le_succ j))
              (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hbob) xy
          simp_rw [hinv, sub_self, zero_div, ite_self, distExpect_const, intervalIntegral.integral_zero, le_rfl]
      · intro j _
        unfold distExpect; apply intervalIntegrable_finset_sum; intro xy _
        have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
            fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
              (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
          funext η; split_ifs <;> ring
        rw [hrew]; exact hint_ind _ _
    · intro m _
      apply intervalIntegrable_finset_sum; intro j _
      unfold distExpect; apply intervalIntegrable_finset_sum; intro xy _
      have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
          (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
           subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
          fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
            (subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitX s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
        funext η; split_ifs <;> ring
      rw [hrew]; exact hint_ind _ _
  have hRHS_B_le : (∫ η in η₀..(1 / 2 : ℝ),
      ∑ m : {m : Fin T // m.val % 2 = 0}, ∑ j ∈ Finset.range R,
        distExpect (treeLaw T) (fun xy =>
          if η < Qstar m.1 j xy then
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2
          else 0)) ≤ offPathWasteB s := by
    rw [intervalIntegral_sum]
    · unfold offPathWasteB; apply Finset.sum_le_sum; intro m _
      rw [intervalIntegral_sum]
      · have htel_RHS : distExpect (treeLaw T) (fun xy =>
            subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy)) =
            ∑ j ∈ Finset.range R, distExpect (treeLaw T) (fun xy =>
              subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
              subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy)) := by
          rw [← distExpect_finset_sum]; congr 1; funext xy
          rw [← subtreeDeficitY_runEnd_last s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy]
          have h0 : subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule 0)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule 0) xy) = 0 := by
            generalize hr : runEnd mask s.schedule 0 = t0
            rw [runEnd_zero] at hr; subst hr; exact subtreeDeficitY_zero s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy
          have hsum := Finset.sum_range_sub (fun j =>
            subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) R
          linarith
        rw [htel_RHS]; apply Finset.sum_le_sum; intro j hj
        have hjR : j < R := Finset.mem_range.mp hj
        by_cases hsp : runSpeaker mask s.schedule j = true
        · let t1 := runEnd mask s.schedule j
          let t2 := runEnd mask s.schedule (j + 1)
          let g1 := fun xy : TreeInput T 0 × TreeInput T 1 =>
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s t1 xy)
          have hQstar_meas : ∀ xy₁ xy₂, g1 xy₁ = g1 xy₂ → Qstar m.1 j xy₁ = Qstar m.1 j xy₂ := by
            intro xy₁ xy₂ hEq
            have hv : (treeProtocol T).prefix xy₁.1 xy₁.2 m.1.val m.1.isLt.le =
                (treeProtocol T).prefix xy₂.1 xy₂.2 m.1.val m.1.isLt.le := congrArg Prod.fst hEq
            have hπ : ∀ r ≤ j, transcriptBefore s (runEnd mask s.schedule r) xy₁ =
                transcriptBefore s (runEnd mask s.schedule r) xy₂ := by
              intro r hr; funext ⟨d, hd⟩
              exact congrFun (congrArg Prod.snd hEq) ⟨d, lt_of_lt_of_le hd (runEnd_mono mask s.schedule hr)⟩
            dsimp only [Qstar]
            exact Finset.inf'_congr (⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩) rfl fun r hr => by
              have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
              simp only [Qmin, hv, hπ r hrj]
          unfold distExpect
          rw [intervalIntegral_sum]
          · rw [← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
                ← Finset.sum_fiberwise_of_maps_to (g := g1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            apply Finset.sum_le_sum; intro ⟨v, π1⟩ _
            by_cases hne : (Finset.univ.filter fun xy : TreeInput T 0 × TreeInput T 1 => g1 xy = (v, π1)).Nonempty
            · obtain ⟨xy0, hxy0⟩ := hne
              have hg0 : g1 xy0 = (v, π1) := (Finset.mem_filter.mp hxy0).2
              have hpos : 0 < ((treeLaw T).map g1).pmf (v, π1) := by
                have hTpos : 0 < (treeLaw T).pmf xy0 := by unfold treeLaw ProbDist.prod ProbDist.uniform; positivity
                rw [← hg0]; exact lt_of_lt_of_le hTpos (probDist_map_pmf_ge (treeLaw T) g1 xy0)
              have hratio := subtreeDeficitY_step_ratio s m.1 m.2 (runEnd_mono mask s.schedule (Nat.le_succ j))
                (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans hsp) v π1 hpos
              have hpos_J : 0 < ((treeLaw T).map fun xy => (xy, g1 xy)).snd.pmf (v, π1) := by
                rw [probDist_map_snd]; exact hpos
              have hfib_sum : ∀ f : TreeInput T 0 × TreeInput T 1 → ℝ,
                  ((treeLaw T).map g1).pmf (v, π1) * distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) f =
                  ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)), (treeLaw T).pmf xy * f xy := by
                intro f; unfold distExpect; rw [Finset.mul_sum]
                have hterm : ∀ xy, ((treeLaw T).map g1).pmf (v, π1) *
                    ((condDist ((treeLaw T).map fun xy' => (xy', g1 xy')) (v, π1)).pmf xy * f xy) =
                    if g1 xy = (v, π1) then (treeLaw T).pmf xy * f xy else 0 := by
                  intro xy; rw [condDist_pmf _ hpos_J, probDist_map_snd]
                  have hJ : ((treeLaw T).map fun xy' => (xy', g1 xy')).pmf (xy, (v, π1)) =
                      if g1 xy = (v, π1) then (treeLaw T).pmf xy else 0 := by
                    simp only [ProbDist.map]; rw [Finset.sum_eq_single xy]
                    · simp
                    · intro _ _ h; rw [if_neg (fun h' => h (Prod.mk.inj h').1)]
                    · simp
                  rw [hJ]; by_cases hEq : g1 xy = (v, π1)
                  · simp only [hEq, ↓reduceIte]; field_simp [hpos.ne']
                  · simp [hEq]
                simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
              set I0 := ∫ η in η₀..(1 / 2 : ℝ), (if η < Qstar m.1 j xy0 then (1 : ℝ) / (1 - η) ^ 2 else 0)
              have hLHS_fib : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
                  ∫ η in η₀..(1 / 2 : ℝ), (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
                    (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                     subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) / (1 - η) ^ 2 else 0) =
                  ((treeLaw T).map g1).pmf (v, π1) * (I0 *
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                      subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                      subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) := by
                rw [← mul_assoc, mul_comm (((treeLaw T).map g1).pmf (v, π1)), mul_assoc, hfib_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro xy hxy
                have hg := (Finset.mem_filter.mp hxy).2
                have hQeq := hQstar_meas xy xy0 (hg.trans hg0.symm)
                have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
                have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
                rw [hQeq, hv, hπ]
                have hconst : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy0 then
                    (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                     subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1) / (1 - η) ^ 2 else 0)) =
                    fun η => ((treeLaw T).pmf xy *
                      (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t2 v (transcriptBefore s t2 xy) -
                       subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) t1 v π1)) *
                      (if η < Qstar m.1 j xy0 then (1 : ℝ) / (1 - η) ^ 2 else 0) := by
                  funext η; split_ifs <;> ring
                rw [hconst, intervalIntegral.integral_const_mul]; ring
              have hRHS_fib : ∑ xy ∈ Finset.univ.filter (fun xy => g1 xy = (v, π1)),
                  (treeLaw T).pmf xy *
                    (subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t2 xy) -
                     subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1
                      ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s t1 xy)) =
                  ((treeLaw T).map g1).pmf (v, π1) *
                    distExpect (condDist ((treeLaw T).map fun xy => (xy, g1 xy)) (v, π1)) (fun xy =>
                      subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t2 v (transcriptBefore s t2 xy) -
                      subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) t1 v π1) := by
                rw [hfib_sum]; apply Finset.sum_congr rfl; intro xy hxy
                have hg := (Finset.mem_filter.mp hxy).2
                have hv : (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg
                have hπ : transcriptBefore s t1 xy = π1 := congrArg Prod.snd hg
                rw [hv, hπ]
              rw [hLHS_fib, hRHS_fib]
              apply mul_le_mul_of_nonneg_left _ hpos.le
              have hQb := hQstar_bounds m.1 j xy0
              have hQmb := hQmin_bounds m.1 j xy0
              have hI0_le : I0 ≤ Qmin m.1 j xy0 / (1 - Qmin m.1 j xy0) := by
                refine (layer_cake_integral_le hη0 hη1 hQb.1 (hQb.2.trans hQmb.2)).trans ?_
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
              have hQeq_v : Qmin m.1 j xy0 = min (bitCondProb s m.1 t1 v π1) (1 - bitCondProb s m.1 t1 v π1) := by
                dsimp only [Qmin, t1]
                have hv0 : (treeProtocol T).prefix xy0.1 xy0.2 m.1.val m.1.isLt.le = v := congrArg Prod.fst hg0
                have hπ0 : transcriptBefore s t1 xy0 = π1 := congrArg Prod.snd hg0
                rw [hv0, hπ0]
              rw [hQeq_v] at hI0_le
              exact (mul_le_mul_of_nonneg_right hI0_le hratio.1).trans hratio.2.2
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          · intro xy _
            have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
                (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
                 subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                  ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                  (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
                fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
                  (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                    (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
                   subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                    ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                    (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
              funext η; split_ifs <;> ring
            rw [hrew]; exact hint_ind _ _
        · have halice : runSpeaker mask s.schedule j = false := by cases h : runSpeaker mask s.schedule j <;> simp_all
          have hinv : ∀ xy b,
              subtreeDeficitY s m.1 b (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) =
              subtreeDeficitY s m.1 b (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy) := fun xy b =>
            subtreeDeficitY_invariant_alice_segment s m.1 b (runEnd_mono mask s.schedule (Nat.le_succ j))
              (fun t hlo hhi => (runSpeaker_of_mem_run mask s.schedule hjR t hlo hhi).trans halice) xy
          simp_rw [hinv, sub_self, zero_div, ite_self, distExpect_const, intervalIntegral.integral_zero, le_rfl]
      · intro j _
        unfold distExpect; apply intervalIntegrable_finset_sum; intro xy _
        have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
            fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
              (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
               subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
          funext η; split_ifs <;> ring
        rw [hrew]; exact hint_ind _ _
    · intro m _
      apply intervalIntegrable_finset_sum; intro j _
      unfold distExpect; apply intervalIntegrable_finset_sum; intro xy _
      have hrew : (fun η : ℝ => (treeLaw T).pmf xy * (if η < Qstar m.1 j xy then
          (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
           subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
            (transcriptBefore s (runEnd mask s.schedule j) xy)) / (1 - η) ^ 2 else 0)) =
          fun η => if η < Qstar m.1 j xy then ((treeLaw T).pmf xy *
            (subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule (j + 1))
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule (j + 1)) xy) -
             subtreeDeficitY s m.1 ((treeProtocol T).transcript xy.1 xy.2 m.1) (runEnd mask s.schedule j)
              ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
              (transcriptBefore s (runEnd mask s.schedule j) xy))) / (1 - η) ^ 2 else 0 := by
        funext η; split_ifs <;> ring
      rw [hrew]; exact hint_ind _ _
  have hdecomp := noiseless_on_off_decomposition s
  linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity


