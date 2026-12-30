import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.FiniteInfo
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TranscriptEntropy
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SubtreeLabels
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Rectangle conditioning under uniform product laws -/

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniformOn {α : Type*} [Fintype α] (A : Finset α) (hA : A.Nonempty) : ProbDist α where
  pmf := fun a => if a ∈ A then (1 : ℝ) / (A.card : ℝ) else 0
  nonneg := fun a => by split_ifs; positivity; exact le_rfl
  sum_one := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    exact mul_one_div_cancel hpos

/-- Conditioning a uniform product distribution `uniform × uniform` on a nonempty rectangle
`A ×ˢ B` yields the product of the uniform distributions on `A` and `B`. -/
theorem uniform_prod_cond_rectangle {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β]
    (g : α × β → γ) (c : γ) (A : Finset α) (B : Finset β)
    (hrect : ∀ x y, g (x, y) = c ↔ x ∈ A ∧ y ∈ B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    let J := ((ProbDist.uniform : ProbDist α).prod (ProbDist.uniform : ProbDist β)).map
      (fun xy => (xy, g xy))
    0 < J.snd.pmf c ∧ condDist J c = (uniformOn A hA).prod (uniformOn B hB) := by
  intro J
  have hcardA : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardB : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hJpmf (x : α) (y : β) :
      J.pmf ((x, y), c) = if x ∈ A ∧ y ∈ B then (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ)) else 0 := by
    simp only [J, ProbDist.map, ProbDist.prod, ProbDist.uniform]
    rw [Finset.sum_eq_single (x, y)]
    · simp [hrect x y]
    · intro xy' _ hne
      have : ¬ (xy', g xy') = ((x, y), c) := fun h => hne (congrArg Prod.fst h)
      simp [this]
    · simp
  have hsnd : J.snd.pmf c = ((A.card : ℝ) * (B.card : ℝ)) *
      ((1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ))) := by
    change (∑ xy : α × β, J.pmf (xy, c)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [hJpmf]
    have hsum : (∑ x : α, ∑ y : β, if x ∈ A ∧ y ∈ B then
        (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ)) else 0) =
        (∑ x : α, if x ∈ A then (1 : ℝ) else 0) * (∑ y : β, if y ∈ B then (1 : ℝ) else 0) *
        ((1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card β : ℝ))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    rw [hsum]
    simp [Finset.sum_ite_mem]
  have hsnd_pos : 0 < J.snd.pmf c := by rw [hsnd]; positivity
  refine ⟨hsnd_pos, ?_⟩
  cases hcd : condDist J c with
  | mk pmf nn s1 =>
    have hEq : ∀ xy : α × β, pmf xy = ((uniformOn A hA).prod (uniformOn B hB)).pmf xy := by
      intro ⟨x, y⟩
      have h1 : pmf (x, y) = (condDist J c).pmf (x, y) := by rw [hcd]
      rw [h1, condDist_pmf J hsnd_pos (x, y), hJpmf, hsnd]
      simp only [ProbDist.prod, uniformOn]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
      · simp only [hx, hy, and_self, ↓reduceIte]
        field_simp [hcardA.ne', hcardB.ne', hApos.ne', hBpos.ne']
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    congr 1
    exact funext hEq

/-- Marginalizing `ProbDist.prod` recovers the first and second factors. -/
theorem prod_map_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (Q : ProbDist β) (f : α → γ) :
    (P.prod Q).map (fun xy => f xy.1) = P.map f := by
  have h : ∀ c : γ, ((P.prod Q).map (fun xy => f xy.1)).pmf c = (P.map f).pmf c := by
    intro c
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : f a = c
    · simp [ha, ← Finset.mul_sum, Q.sum_one]
    · simp [ha]
  cases h1 : (P.prod Q).map (fun xy => f xy.1)
  cases h2 : P.map f
  congr
  funext c
  have := h c
  rw [h1, h2] at this
  exact this

theorem prod_map_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (Q : ProbDist β) (f : β → γ) :
    (P.prod Q).map (fun xy => f xy.2) = Q.map f := by
  have h : ∀ c : γ, ((P.prod Q).map (fun xy => f xy.2)).pmf c = (Q.map f).pmf c := by
    intro c
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro b _
    by_cases hb : f b = c
    · simp [hb, ← Finset.sum_mul, P.sum_one]
    · simp [hb]
  cases h1 : (P.prod Q).map (fun xy => f xy.2)
  cases h2 : Q.map f
  congr
  funext c
  have := h c
  rw [h1, h2] at this
  exact this

/-! ### Maximal same-speaker runs of a `NoiselessStrategy` -/

/-- Run boundaries for a `NoiselessStrategy`: list of `(speaker, endTime)` pairs where
each run `r` covers delivered slots with time in `[start_r, end_r)`. -/
def computeRuns {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) :
    List (Bool × ℕ) :=
  let rec go : (k : ℕ) → k ≤ N → List (Bool × ℕ) → List (Bool × ℕ)
    | 0, _, acc => acc.reverse
    | k + 1, hk, acc =>
      let t : Fin N := ⟨N - (k + 1), by omega⟩
      if hm : mask t = false then
        let sp := sched ⟨t, hm⟩
        let acc' := match acc with
          | (sp0, _) :: rest => if sp0 = sp then (sp0, t.val + 1) :: rest else (sp, t.val + 1) :: acc
          | [] => [(sp, t.val + 1)]
        go k (Nat.le_of_succ_le hk) acc'
      else
        go k (Nat.le_of_succ_le hk) acc
  go N le_rfl []

/-- Run boundary `runEnd mask sched j`: slot index up to which the first `j` runs have completed. -/
def runEnd {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else
    match (computeRuns mask sched)[j - 1]? with
    | some (_, e) => e
    | none => N

/-- Speaker of run `j` (0-indexed). -/
def runSpeaker {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool) (j : ℕ) : Bool :=
  match (computeRuns mask sched)[j]? with
  | some (sp, _) => sp
  | none => false

/-- Every delivered slot in `[runEnd j, runEnd (j + 1))` has speaker `runSpeaker j`. -/
theorem computeRuns_spec {N : ℕ} (mask : Fin N → Bool) (sched : Delivered mask → Bool)
    (fullSched : Fin N → Bool) (hfull : ∀ t : Delivered mask, sched t = fullSched t.val) :
    (computeRuns mask sched).length = runCount (deliveredSpeakers fullSched mask) := by
  -- Prove by induction on the prefix length `m ≤ N` using `runState`!
  let recStep (acc : List (Bool × ℕ)) (sp : Bool) (e : ℕ) : List (Bool × ℕ) :=
    match acc with
    | (sp0, _) :: rest => if sp0 = sp then (sp0, e) :: rest else (sp, e) :: acc
    | [] => [(sp, e)]
  have hlen_step (acc : List (Bool × ℕ)) (sp : Bool) (e : ℕ) :
      (recStep acc sp e).length = acc.length + if acc.head?.map Prod.fst = some sp then 0 else 1 := by
    cases acc with
    | nil => simp [recStep]
    | cons hd tl =>
      rcases hd with ⟨sp0, _⟩
      by_cases h : sp0 = sp <;> simp [recStep, h]
  have hhead_step (acc : List (Bool × ℕ)) (sp : Bool) (e : ℕ) :
      (recStep acc sp e).head?.map Prod.fst = some sp := by
    cases acc with
    | nil => simp [recStep]
    | cons hd tl =>
      rcases hd with ⟨sp0, _⟩
      by_cases h : sp0 = sp <;> simp [recStep, h]
  -- Compare `computeRuns.go` with `List.foldl appendSpeaker` on the delivered speakers!
  have hgo : ∀ (k : ℕ) (hk : k ≤ N) (acc : List (Bool × ℕ)),
      let rem := (List.ofFn fun i : Fin k =>
        let t : Fin N := ⟨N - k + i.val, by omega⟩
        if mask t then none else some (fullSched t)).filterMap id
      (computeRuns.go mask sched k hk acc).length =
        (rem.foldl appendSpeaker (acc.length, acc.head?.map Prod.fst)).1 := by
    intro k
    induction k with
    | zero =>
      intro hk acc
      simp [computeRuns.go]
    | succ k ih =>
      intro hk acc
      unfold computeRuns.go
      dsimp only
      let t : Fin N := ⟨N - (k + 1), by omega⟩
      have hrem : (List.ofFn fun i : Fin (k + 1) =>
          let t' : Fin N := ⟨N - (k + 1) + i.val, by omega⟩
          if mask t' then none else some (fullSched t')).filterMap id =
          (if mask t then [] else [fullSched t]) ++
          (List.ofFn fun i : Fin k =>
            let t' : Fin N := ⟨N - k + i.val, by omega⟩
            if mask t' then none else some (fullSched t')).filterMap id := by
        rw [List.ofFn_succ, List.filterMap_cons]
        have htail : (fun i : Fin k =>
            let t' : Fin N := ⟨N - (k + 1) + i.succ.val, by omega⟩
            if mask t' then none else some (fullSched t')) =
            (fun i : Fin k =>
              let t' : Fin N := ⟨N - k + i.val, by omega⟩
              if mask t' then none else some (fullSched t')) := by
          funext i
          have heq : (⟨N - (k + 1) + i.succ.val, by omega⟩ : Fin N) = ⟨N - k + i.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq]
        rw [htail]
        have h0 : (⟨N - (k + 1) + (0 : Fin (k + 1)).val, by omega⟩ : Fin N) = t :=
          Fin.ext (by simp [t])
        dsimp only
        rw [h0]
        cases mask t <;> simp
      have hfold : (List.foldl appendSpeaker (acc.length, Option.map Prod.fst acc.head?)
          (List.filterMap id (List.ofFn fun i : Fin (k + 1) =>
            let t' : Fin N := ⟨N - (k + 1) + i.val, by omega⟩
            if mask t' = true then none else some (fullSched t')))).1 =
          (List.foldl appendSpeaker (acc.length, Option.map Prod.fst acc.head?)
            ((if mask t = true then [] else [fullSched t]) ++
            List.filterMap id (List.ofFn fun i : Fin k =>
              let t' : Fin N := ⟨N - k + i.val, by omega⟩
              if mask t' = true then none else some (fullSched t')))).1 :=
        congrArg (fun l => (List.foldl appendSpeaker (acc.length, Option.map Prod.fst acc.head?) l).1) hrem
      rw [hfold, List.foldl_append]
      by_cases hm : mask ⟨N - (k + 1), by omega⟩ = false
      · have hmt : mask t = false := hm
        rw [dif_pos hm]
        simp only [hmt, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        rw [ih (Nat.le_of_succ_le hk)]
        have hsp : sched ⟨t, hmt⟩ = fullSched t := hfull ⟨t, hmt⟩
        have hl := hlen_step acc (fullSched t) (t.val + 1)
        have hh := hhead_step acc (fullSched t) (t.val + 1)
        change ((List.ofFn _).filterMap id |>.foldl appendSpeaker
          ((recStep acc (sched ⟨t, hmt⟩) (t.val + 1)).length,
            (recStep acc (sched ⟨t, hmt⟩) (t.val + 1)).head?.map Prod.fst)).1 = _
        rw [hsp, hl, hh]
        rfl
      · have hmt : mask t = true := by cases h : mask t <;> simp_all [t]
        rw [dif_neg hm]
        simp only [hmt, ↓reduceIte, List.foldl_nil]
        exact ih (Nat.le_of_succ_le hk) acc
  have h0 := hgo N le_rfl []
  simpa [computeRuns, runCount, runState, deliveredSpeakers, Nat.sub_self] using h0

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
