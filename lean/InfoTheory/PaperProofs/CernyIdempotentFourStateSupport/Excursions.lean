import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm

/-!
# Excursions and Short-Excursion Sink Equivalence (Lemma 2)

Formalizes the cyclic set `C`, transient depth `d(u)`, height `ℓ`, excursion horizon
`K = h + ℓ + 1`, excursion action and preimage formulas, full and bounded excursion digraphs
`H` and `H_K`, and **Lemma 2** (`lem:short-sinks`): `H_K` and `H` have the exact same sink
strongly connected components on `C`.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions

open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm

/-- A channel `f : Fin n → Fin k → Fin n` with one arbitrary transformation `a` (realized by
    `aIdx`) and arbitrary simple idempotents. -/
structure GenMapSimpleIdemp {n k : ℕ} (f : Fin n → Fin k → Fin n) where
  a : Fin n → Fin n
  aIdx : Fin k
  ha : ∀ s : Fin n, f s aIdx = a s
  hletters : ∀ x : Fin k, (∀ s, f s x = a s) ∨ IsSimpleIdempotent (fun s => f s x)

section CyclicStructure

variable {n : ℕ} (a : Fin n → Fin n)

/-- The cyclic set `C := im(a^n)` of a transformation `a : Fin n → Fin n`. -/
def cyclicSet : Finset (Fin n) :=
  Finset.univ.image (a^[n])

lemma iterImg_antitone (t : ℕ) :
    Finset.univ.image (a^[t + 1]) ⊆ Finset.univ.image (a^[t]) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
  rw [Function.iterate_succ_apply]
  exact Finset.mem_image.mpr ⟨a x, Finset.mem_univ _, rfl⟩

lemma iterImg_stabilizes :
    Finset.univ.image (a^[n + 1]) = Finset.univ.image (a^[n]) := by
  by_contra hne
  -- If `im(a^{t+1}) = im(a^t)` for some `t ≤ n`, then it stays equal forever
  have hstall : ∀ t, Finset.univ.image (a^[t + 1]) = Finset.univ.image (a^[t]) →
      ∀ r, Finset.univ.image (a^[t + r]) = Finset.univ.image (a^[t]) := by
    intro t ht r
    induction r with
    | zero => rfl
    | succ r ih =>
      have h1 : Finset.univ.image (a^[t + (r + 1)]) =
          (Finset.univ.image (a^[t + r])).image a := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(a^[t + r]) x, ⟨x, rfl⟩, by rw [← Nat.add_assoc, Function.iterate_succ_apply']⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, by rw [← Nat.add_assoc, Function.iterate_succ_apply']⟩
      have h2 : (Finset.univ.image (a^[t])).image a = Finset.univ.image (a^[t + 1]) := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, Function.iterate_succ_apply' a t x⟩
        · rintro ⟨x, rfl⟩; exact ⟨(a^[t]) x, ⟨x, rfl⟩, (Function.iterate_succ_apply' a t x).symm⟩
      rw [h1, ih, h2, ht]
  -- So `im(a^{t+1}) ⊂ im(a^t)` for all `t ≤ n`, hence `|im(a^t)| ≤ n - t`, contradicting `|im(a^{n+1})| ≥ 0`
  have hdec : ∀ t ≤ n + 1, (Finset.univ.image (a^[t])).card + t ≤ n := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hne_t : Finset.univ.image (a^[t + 1]) ≠ Finset.univ.image (a^[t]) := by
        intro hEq
        have h1 := hstall t hEq (n - t)
        have h2 := hstall t hEq (n + 1 - t)
        rw [show t + (n - t) = n by omega] at h1
        rw [show t + (n + 1 - t) = n + 1 by omega] at h2
        exact hne (h2.trans h1.symm)
      have hss : Finset.univ.image (a^[t + 1]) ⊂ Finset.univ.image (a^[t]) :=
        ssubset_iff_subset_ne.mpr ⟨iterImg_antitone a t, hne_t⟩
      have hlt := Finset.card_lt_card hss
      have hprev := ih (by omega)
      omega
  have := hdec (n + 1) le_rfl
  omega

lemma cyclicSet_image_a : (cyclicSet a).image a = cyclicSet a := by
  have h1 : (cyclicSet a).image a = Finset.univ.image (a^[n + 1]) := by
    ext y; simp only [cyclicSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, Function.iterate_succ_apply' a n x⟩
    · rintro ⟨x, rfl⟩; exact ⟨(a^[n]) x, ⟨x, rfl⟩, (Function.iterate_succ_apply' a n x).symm⟩
  rw [h1, iterImg_stabilizes]
  rfl

lemma a_mem_cyclicSet {x : Fin n} (hx : x ∈ cyclicSet a) : a x ∈ cyclicSet a := by
  rw [← cyclicSet_image_a a]
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma a_iter_mem_cyclicSet {x : Fin n} (hx : x ∈ cyclicSet a) (t : ℕ) :
    (a^[t]) x ∈ cyclicSet a := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact a_mem_cyclicSet a ih

lemma a_injOn_cyclicSet : Set.InjOn a (cyclicSet a) := by
  have hc : ((cyclicSet a).image a).card = (cyclicSet a).card := by rw [cyclicSet_image_a]
  exact Finset.card_image_iff.mp hc

lemma a_surjOn_cyclicSet {y : Fin n} (hy : y ∈ cyclicSet a) :
    ∃ x ∈ cyclicSet a, a x = y := by
  rw [← cyclicSet_image_a a] at hy
  exact Finset.mem_image.mp hy

/-- Inverse of `a` on `cyclicSet a` (and identity outside `cyclicSet a`). -/
noncomputable def pInv (y : Fin n) : Fin n :=
  if hy : y ∈ cyclicSet a then Classical.choose (a_surjOn_cyclicSet a hy) else y

lemma pInv_mem_cyclicSet {y : Fin n} (hy : y ∈ cyclicSet a) : pInv a y ∈ cyclicSet a := by
  unfold pInv; rw [dif_pos hy]; exact (Classical.choose_spec (a_surjOn_cyclicSet a hy)).1

lemma a_pInv {y : Fin n} (hy : y ∈ cyclicSet a) : a (pInv a y) = y := by
  unfold pInv; rw [dif_pos hy]; exact (Classical.choose_spec (a_surjOn_cyclicSet a hy)).2

lemma pInv_a {x : Fin n} (hx : x ∈ cyclicSet a) : pInv a (a x) = x := by
  have hax := a_mem_cyclicSet a hx
  exact a_injOn_cyclicSet a (pInv_mem_cyclicSet a hax) hx (a_pInv a hax)

lemma pInv_iter_mem_cyclicSet {y : Fin n} (hy : y ∈ cyclicSet a) (t : ℕ) :
    ((pInv a)^[t]) y ∈ cyclicSet a := by
  induction t with
  | zero => exact hy
  | succ t ih => rw [Function.iterate_succ_apply']; exact pInv_mem_cyclicSet a ih

lemma a_iter_pInv_iter {y : Fin n} (hy : y ∈ cyclicSet a) (t : ℕ) :
    (a^[t]) (((pInv a)^[t]) y) = y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply a, Function.iterate_succ_apply' (pInv a),
      a_pInv a (pInv_iter_mem_cyclicSet a hy t), ih]

lemma pInv_iter_a_iter {x : Fin n} (hx : x ∈ cyclicSet a) (t : ℕ) :
    ((pInv a)^[t]) ((a^[t]) x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply (pInv a), Function.iterate_succ_apply' a,
      pInv_a a (a_iter_mem_cyclicSet a hx t), ih]

/-- Every state reaches `cyclicSet a` under `a^[n]`. -/
lemma exists_mem_cyclicSet (u : Fin n) : ∃ t : ℕ, (a^[t]) u ∈ cyclicSet a :=
  ⟨n, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩

/-- Transient depth `d(u) = min {t | a^[t] u ∈ C}`. -/
noncomputable def transDepth (u : Fin n) : ℕ :=
  Nat.find (exists_mem_cyclicSet a u)

lemma a_iter_transDepth_mem (u : Fin n) : (a^[transDepth a u]) u ∈ cyclicSet a :=
  Nat.find_spec (exists_mem_cyclicSet a u)

lemma transDepth_eq_zero_iff (u : Fin n) : transDepth a u = 0 ↔ u ∈ cyclicSet a := by
  constructor
  · intro h; simpa [h] using a_iter_transDepth_mem a u
  · intro hu; exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_mem_cyclicSet a u) hu)

lemma transDepth_le_transient (u : Fin n) : transDepth a u ≤ n - (cyclicSet a).card := by
  set d := transDepth a u
  by_contra hgt
  -- The `d` states `u, a u, ..., a^[d-1] u` all lie in `univ \ cyclicSet a` and are pairwise distinct!
  have hout : ∀ i : Fin d, (a^[i.1]) u ∈ Finset.univ \ cyclicSet a := by
    intro i
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    exact Nat.find_min (exists_mem_cyclicSet a u) i.2 hm
  have hinj : Function.Injective (fun i : Fin d => (a^[i.1]) u) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      exact this hij.symm (fun h => hne h.symm) (by omega)
    -- If `a^[i] u = a^[j] u`, then `a^[d - (j - i)] u = a^[d] u ∈ C`!
    dsimp only at hij
    have hmem : (a^[d - (j.1 - i.1)]) u ∈ cyclicSet a := by
      have h1 : (a^[d - (j.1 - i.1)]) u = (a^[d]) u := by
        have hEq1 : d - (j.1 - i.1) = (d - j.1) + i.1 := by have := j.2; omega
        have hEq2 : d = (d - j.1) + j.1 := by have := j.2; omega
        rw [hEq1, Function.iterate_add_apply, hij]
        conv_rhs => rw [hEq2]
        rw [Function.iterate_add_apply]
      rw [h1]; exact a_iter_transDepth_mem a u
    have hlt_d : d - (j.1 - i.1) < d := by have := i.2; have := j.2; omega
    exact Nat.find_min (exists_mem_cyclicSet a u) hlt_d hmem
  have hle := Finset.card_le_card_of_injOn (fun i : Fin d => (a^[i.1]) u)
    (s := Finset.univ) (t := Finset.univ \ cyclicSet a) (fun i _ => hout i) hinj.injOn
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
  simp at hle; omega

lemma transDepth_a_of_not_mem {u : Fin n} (hu : u ∉ cyclicSet a) :
    transDepth a (a u) = transDepth a u - 1 := by
  have hd_pos : 1 ≤ transDepth a u := by
    by_contra h0
    exact hu ((transDepth_eq_zero_iff a u).mp (by omega))
  have hle : transDepth a (a u) ≤ transDepth a u - 1 := by
    apply Nat.find_min'
    have := a_iter_transDepth_mem a u
    rwa [show transDepth a u = (transDepth a u - 1) + 1 by omega, Function.iterate_succ_apply] at this
  have hge : transDepth a u ≤ transDepth a (a u) + 1 := by
    apply Nat.find_min'
    rw [Function.iterate_succ_apply]
    exact a_iter_transDepth_mem a (a u)
  omega

/-- Transient height `ℓ = max_{u ∈ Q} d(u)` (0 if `n = 0`). -/
noncomputable def transHeight : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (transDepth a)

lemma transDepth_le_transHeight (u : Fin n) : transDepth a u ≤ transHeight a :=
  Finset.le_sup (Finset.mem_univ u)

lemma transHeight_le_transient : transHeight a ≤ n - (cyclicSet a).card :=
  Finset.sup_le fun u _ => transDepth_le_transient a u

lemma a_iter_transHeight_mem (u : Fin n) : (a^[transHeight a]) u ∈ cyclicSet a := by
  have hle := transDepth_le_transHeight a u
  rw [show transHeight a = (transHeight a - transDepth a u) + transDepth a u by omega,
    Function.iterate_add_apply]
  exact a_iter_mem_cyclicSet a (a_iter_transDepth_mem a u) _

lemma image_a_transHeight : Finset.univ.image (a^[transHeight a]) = cyclicSet a := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
    exact a_iter_transHeight_mem a u
  · intro y hy
    exact Finset.mem_image.mpr ⟨((pInv a)^[transHeight a]) y, Finset.mem_univ _,
      a_iter_pInv_iter a hy (transHeight a)⟩

/-- Phase projection `π(u) := p^{-d(u)}(u · a^{d(u)}) ∈ C`. -/
noncomputable def phaseProj (u : Fin n) : Fin n :=
  ((pInv a)^[transDepth a u]) ((a^[transDepth a u]) u)

lemma phaseProj_mem_cyclicSet (u : Fin n) : phaseProj a u ∈ cyclicSet a :=
  pInv_iter_mem_cyclicSet a (a_iter_transDepth_mem a u) _

lemma phaseProj_of_mem_cyclicSet {u : Fin n} (hu : u ∈ cyclicSet a) : phaseProj a u = u := by
  unfold phaseProj
  rw [(transDepth_eq_zero_iff a u).mpr hu]
  rfl

lemma phaseProj_a (u : Fin n) : phaseProj a (a u) = a (phaseProj a u) := by
  by_cases hu : u ∈ cyclicSet a
  · rw [phaseProj_of_mem_cyclicSet a hu, phaseProj_of_mem_cyclicSet a (a_mem_cyclicSet a hu)]
  · unfold phaseProj
    have hda := transDepth_a_of_not_mem a hu
    have hd_pos : 1 ≤ transDepth a u := by
      by_contra h0; exact hu ((transDepth_eq_zero_iff a u).mp (by omega))
    rw [hda]
    have h1 : (a^[transDepth a u - 1]) (a u) = (a^[transDepth a u]) u := by
      rw [← Function.iterate_succ_apply a, Nat.succ_eq_add_one, show transDepth a u - 1 + 1 = transDepth a u by omega]
    rw [h1]
    set y := (a^[transDepth a u]) u
    have hy : y ∈ cyclicSet a := a_iter_transDepth_mem a u
    conv_rhs => rw [show transDepth a u = (transDepth a u - 1) + 1 by omega]
    rw [Function.iterate_succ_apply', a_pInv a (pInv_iter_mem_cyclicSet a hy _)]

/-- Every `x ∈ cyclicSet a` has a finite positive cycle period `per(x) ≥ 1`. -/
lemma exists_cycle_period {x : Fin n} (hx : x ∈ cyclicSet a) :
    ∃ d, 1 ≤ d ∧ d ≤ (cyclicSet a).card ∧ (a^[d]) x = x := by
  -- Pigeonhole on `t ↦ a^[t] x` for `t ∈ Fin (|C| + 1)`
  have hmaps : ∀ t : Fin ((cyclicSet a).card + 1), (a^[t.1]) x ∈ cyclicSet a := fun t =>
    a_iter_mem_cyclicSet a hx t.1
  have hnotinj : ¬ Function.Injective (fun t : Fin ((cyclicSet a).card + 1) => (a^[t.1]) x) := by
    intro hinj
    have := Finset.card_le_card_of_injOn (fun t : Fin ((cyclicSet a).card + 1) => (a^[t.1]) x)
      (s := Finset.univ) (t := cyclicSet a) (fun t _ => hmaps t) hinj.injOn
    simp at this
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
  have h1 : (a^[i.1]) ((a^[j.1 - i.1]) x) = (a^[i.1]) x := by
    rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega, hij]
  -- Cancel `a^[i.1]` using `pInv^[i.1]`
  have h2 := congrArg ((pInv a)^[i.1]) h1
  rw [pInv_iter_a_iter a (a_iter_mem_cyclicSet a hx _) i.1, pInv_iter_a_iter a hx i.1] at h2
  exact h2

/-- Cycle relation on `C`: `x` and `y` lie in the same cycle of `p = a|_C`. -/
def SameCycle (x y : Fin n) : Prop :=
  x ∈ cyclicSet a ∧ y ∈ cyclicSet a ∧ ∃ t : ℕ, (a^[t]) x = y

lemma sameCycle_refl {x : Fin n} (hx : x ∈ cyclicSet a) : SameCycle a x x :=
  ⟨hx, hx, 0, rfl⟩

lemma sameCycle_trans {x y z : Fin n} (h1 : SameCycle a x y) (h2 : SameCycle a y z) :
    SameCycle a x z := by
  obtain ⟨hx, _, t1, ht1⟩ := h1
  obtain ⟨_, hz, t2, ht2⟩ := h2
  exact ⟨hx, hz, t2 + t1, by rw [Function.iterate_add_apply, ht1, ht2]⟩

lemma sameCycle_symm {x y : Fin n} (h : SameCycle a x y) : SameCycle a y x := by
  obtain ⟨hx, hy, t, rfl⟩ := h
  obtain ⟨d, hd1, _, hd⟩ := exists_cycle_period a hx
  -- Choose `r` so `t + r` is a multiple of `d`
  let r := (d - t % d) % d
  refine ⟨hy, hx, r, ?_⟩
  rw [← Function.iterate_add_apply]
  have hdvd : d ∣ (r + t) := by
    have h1 : (r + t) % d = 0 := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_mod]
      have hlt := Nat.mod_lt t (by omega : 0 < d)
      by_cases h0 : t % d = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : d - t % d < d)]
        rw [show d - t % d + t % d = d by omega, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  clear hq
  induction q with
  | zero => rfl
  | succ q ih => rw [mul_add, mul_one, Function.iterate_add_apply, hd]; exact ih

end CyclicStructure

section ExcursionTheory

variable {n k : ℕ} {f : Fin n → Fin k → Fin n} (h : GenMapSimpleIdemp f)

/-- Horizon `K := h_trans + ℓ + 1 = (n - |C|) + transHeight a + 1`. -/
noncomputable def horizon : ℕ :=
  (n - (cyclicSet h.a).card) + transHeight h.a + 1

/-- An excursion step is either an `a`-step (`none`) or a simple-idempotent letter (`some idx`).
    Tracking steps explicitly makes the `a`-count `k_a` unambiguous even if `a` happens to be
    a simple idempotent. -/
def stepToLetter : Option (Fin k) → Fin k
  | none => h.aIdx
  | some idx => idx

/-- Word of letters corresponding to a list of excursion steps. -/
def stepsWord (steps : List (Option (Fin k))) : List (Fin k) :=
  steps.map (stepToLetter h)

@[simp] lemma stepsWord_nil : stepsWord h [] = [] := rfl
@[simp] lemma stepsWord_cons (s : Option (Fin k)) (steps : List (Option (Fin k))) :
    stepsWord h (s :: steps) = stepToLetter h s :: stepsWord h steps := rfl
@[simp] lemma stepsWord_append (s1 s2 : List (Option (Fin k))) :
    stepsWord h (s1 ++ s2) = stepsWord h s1 ++ stepsWord h s2 := List.map_append
@[simp] lemma stepsWord_length (s : List (Option (Fin k))) :
    (stepsWord h s).length = s.length := List.length_map _
@[simp] lemma stepsWord_take (s : List (Option (Fin k))) (i : ℕ) :
    (stepsWord h s).take i = stepsWord h (s.take i) := List.map_take.symm

/-- Number of `a`-steps in `steps`. -/
def stepsACount (steps : List (Option (Fin k))) : ℕ :=
  steps.countP (·.isNone)

/-- `IsExcursion h steps x y`: `steps` is a nonempty excursion from `x ∈ C` to `y ∈ C`
    whose intermediate states lie in `Q \ C` and whose merge steps are effective along the
    trajectory. -/
def IsExcursion (steps : List (Option (Fin k))) (x y : Fin n) : Prop :=
  steps ≠ [] ∧
  x ∈ cyclicSet h.a ∧
  y ∈ cyclicSet h.a ∧
  (stepsWord h steps).foldl f x = y ∧
  (∀ i, 1 ≤ i → i < steps.length → ((stepsWord h steps).take i).foldl f x ∉ cyclicSet h.a) ∧
  (∀ i (hi : i < steps.length),
    match steps[i] with
    | none => True
    | some idx =>
        IsSimpleIdempotent (fun s => f s idx) ∧
        f (((stepsWord h steps).take i).foldl f x) idx ≠ ((stepsWord h steps).take i).foldl f x)

/-- **Equation (excursion-action):** An excursion `steps` from `x ∈ C` to `y ∈ C` with `k_a`
    `a`-steps sends `x ↦ y` and every `z ∈ C \ {x}` to `a^[k_a] z`. -/
lemma excursion_action {steps : List (Option (Fin k))} {x y : Fin n}
    (hex : IsExcursion h steps x y) :
    (stepsWord h steps).foldl f x = y ∧
    ∀ z ∈ cyclicSet h.a, z ≠ x →
      (stepsWord h steps).foldl f z = (h.a^[stepsACount steps]) z := by
  obtain ⟨hne, hxC, hyC, hfoldx, hinter, heff⟩ := hex
  refine ⟨hfoldx, fun z hzC hzx => ?_⟩
  -- Prove by induction on prefix length `j ≤ steps.length`:
  -- `((stepsWord h steps).take j).foldl f z = (h.a^[stepsACount (steps.take j)]) z`
  suffices ∀ j ≤ steps.length,
      ((stepsWord h steps).take j).foldl f z = (h.a^[stepsACount (steps.take j)]) z by
    have hfin := this steps.length le_rfl
    rw [List.take_of_length_le (by simp), List.take_length] at hfin
    exact hfin
  intro j
  induction j with
  | zero => intro _; simp [stepsACount]
  | succ j ih =>
    intro hj
    have hj_lt : j < steps.length := by omega
    have htake_w : (stepsWord h steps).take (j + 1) =
        (stepsWord h steps).take j ++ [stepToLetter h steps[j]] := by
      rw [stepsWord_take, List.take_succ_eq_append_getElem hj_lt, stepsWord_append, stepsWord_take]
      rfl
    have htake_s : steps.take (j + 1) = steps.take j ++ [steps[j]] :=
      List.take_succ_eq_append_getElem hj_lt
    rw [htake_w, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), htake_s]
    have hcount : stepsACount (steps.take j ++ [steps[j]]) =
        stepsACount (steps.take j) + if steps[j].isNone then 1 else 0 := by
      unfold stepsACount; rw [List.countP_append, List.countP_singleton]
    rw [hcount]
    have hcur_mem : (h.a^[stepsACount (steps.take j)]) z ∈ cyclicSet h.a :=
      a_iter_mem_cyclicSet h.a hzC _
    have heff_j := heff j hj_lt
    cases hst : steps[j] with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, stepToLetter, h.ha, stepsACount]
      rw [Function.iterate_succ_apply']
    | some idx =>
      rw [hst] at heff_j
      obtain ⟨hsimp, hne_eff⟩ := heff_j
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero, stepToLetter, stepsACount]
      obtain ⟨u0, v0, huv0, hfu0, hfix0⟩ := hsimp
      -- The source `u0` of `idx` MUST be `((stepsWord h steps).take j).foldl f x` (since `idx` is effective on it!)
      have hu0_eq : u0 = ((stepsWord h steps).take j).foldl f x := by
        by_contra hne'
        exact hne_eff (hfix0 _ (Ne.symm hne'))
      -- Show `(h.a^[...]) z ≠ u0`:
      -- If `j = 0`: `u0 = x`, and `(h.a^[0]) z = z ≠ x`!
      -- If `j ≥ 1`: `u0 ∉ cyclicSet h.a` (by `hinter`), while `(h.a^[...]) z ∈ cyclicSet h.a`!
      have hne_u0 : (h.a^[stepsACount (steps.take j)]) z ≠ u0 := by
        rw [hu0_eq]
        by_cases hj0 : j = 0
        · subst hj0; simpa [stepsACount] using hzx
        · intro hEq
          exact hinter j (by omega) hj_lt (hEq ▸ hcur_mem)
      exact hfix0 _ hne_u0

/-- **Equation (excursion-preimage):** Given an excursion `steps` from `x` to `y` with `k_a`
    `a`-steps, a subset `S ⊆ C`, and `t ≥ 0` such that `a^[t] (a^[k_a] x) ∉ S` and
    `a^[t] y ∈ S`, the preimage in `C` of `S` under `steps ++ a^t` is `pInv^[k_a + t](S) ∪ {x}`,
    which has cardinality `|S| + 1`. -/
lemma excursion_preimage {steps : List (Option (Fin k))} {x y : Fin n}
    (hex : IsExcursion h steps x y) {S : Finset (Fin n)} (hSC : S ⊆ cyclicSet h.a)
    {t : ℕ} (hnot : (h.a^[t]) ((h.a^[stepsACount steps]) x) ∉ S) (hmem : (h.a^[t]) y ∈ S) :
    let w := stepsWord h steps ++ List.replicate t h.aIdx
    ((cyclicSet h.a).filter fun z => w.foldl f z ∈ S) =
      insert x (S.image ((pInv h.a)^[stepsACount steps + t])) ∧
    x ∉ S.image ((pInv h.a)^[stepsACount steps + t]) := by
  have hxC : x ∈ cyclicSet h.a := hex.2.1
  have hrep : ∀ (r : ℕ) (q : Fin n), (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
    intro r; induction r with
    | zero => intro q; rfl
    | succ r ih => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ih, Function.iterate_succ_apply]
  have hact := excursion_action h hex
  have hx_notin : x ∉ S.image ((pInv h.a)^[stepsACount steps + t]) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨s, hsS, hsx⟩
    have h1 := congrArg (h.a^[stepsACount steps + t]) hsx
    rw [a_iter_pInv_iter h.a (hSC hsS)] at h1
    rw [Nat.add_comm, Function.iterate_add_apply] at h1
    exact hnot (h1 ▸ hsS)
  refine ⟨?_, hx_notin⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, List.foldl_append, hrep]
  constructor
  · rintro ⟨hzC, hzS⟩
    by_cases hzx : z = x
    · left; exact hzx
    · right
      rw [hact.2 z hzC hzx, ← Function.iterate_add_apply, Nat.add_comm t (stepsACount steps)] at hzS
      refine ⟨(h.a^[stepsACount steps + t]) z, hzS, ?_⟩
      exact pInv_iter_a_iter h.a hzC (stepsACount steps + t)
  · rintro (rfl | ⟨s, hsS, rfl⟩)
    · exact ⟨hxC, by rw [hact.1]; exact hmem⟩
    · have hzC : ((pInv h.a)^[stepsACount steps + t]) s ∈ cyclicSet h.a :=
        pInv_iter_mem_cyclicSet h.a (hSC hsS) _
      refine ⟨hzC, ?_⟩
      have hzx : ((pInv h.a)^[stepsACount steps + t]) s ≠ x := fun hEq =>
        hx_notin (Finset.mem_image.mpr ⟨s, hsS, hEq⟩)
      rw [hact.2 _ hzC hzx, ← Function.iterate_add_apply, Nat.add_comm t (stepsACount steps),
        a_iter_pInv_iter h.a (hSC hsS)]
      exact hsS

/-- Full excursion digraph `H` on `C`: arc `u → v` iff there is an excursion `steps` from `x`
    to `y` and `t ≥ 0` with `u = a^[t] (a^[k_a] x)` and `v = a^[t] y`. -/
def hasArcH (u v : Fin n) : Prop :=
  u ∈ cyclicSet h.a ∧ v ∈ cyclicSet h.a ∧
    ∃ (steps : List (Option (Fin k))) (x y : Fin n) (t : ℕ),
      IsExcursion h steps x y ∧
      u = (h.a^[t]) ((h.a^[stepsACount steps]) x) ∧
      v = (h.a^[t]) y

/-- Bounded excursion digraph `H_K` on `C`: generated only by excursions of length `≤ K`. -/
def hasArcHK (u v : Fin n) : Prop :=
  u ∈ cyclicSet h.a ∧ v ∈ cyclicSet h.a ∧
    ∃ (steps : List (Option (Fin k))) (x y : Fin n) (t : ℕ),
      IsExcursion h steps x y ∧
      steps.length ≤ horizon h ∧
      u = (h.a^[t]) ((h.a^[stepsACount steps]) x) ∧
      v = (h.a^[t]) y

lemma hasArcHK_imp_hasArcH {u v : Fin n} (harc : hasArcHK h u v) : hasArcH h u v := by
  obtain ⟨hu, hv, steps, x, y, t, hex, _, hu_eq, hv_eq⟩ := harc
  exact ⟨hu, hv, steps, x, y, t, hex, hu_eq, hv_eq⟩

/-- Both `H` and `H_K` are `a`-invariant (and `pInv`-invariant) on `C`. -/
lemma hasArcH_a {u v : Fin n} (harc : hasArcH h u v) : hasArcH h (h.a u) (h.a v) := by
  obtain ⟨hu, hv, steps, x, y, t, hex, rfl, rfl⟩ := harc
  refine ⟨a_mem_cyclicSet h.a hu, a_mem_cyclicSet h.a hv, steps, x, y, t + 1, hex, ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
  · rw [Function.iterate_succ_apply']

lemma hasArcHK_a {u v : Fin n} (harc : hasArcHK h u v) : hasArcHK h (h.a u) (h.a v) := by
  obtain ⟨hu, hv, steps, x, y, t, hex, hlen, rfl, rfl⟩ := harc
  refine ⟨a_mem_cyclicSet h.a hu, a_mem_cyclicSet h.a hv, steps, x, y, t + 1, hex, hlen, ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
  · rw [Function.iterate_succ_apply']

lemma hasArcHK_pInv {u v : Fin n} (harc : hasArcHK h u v) :
    hasArcHK h (pInv h.a u) (pInv h.a v) := by
  obtain ⟨hu, hv, steps, x, y, t, hex, hlen, hu_eq, hv_eq⟩ := harc
  -- Since `a` has finite order on `C`, `pInv u = a^[r] u` and `pInv v = a^[r] v` for some `r`
  -- Choose `d1` = period of `u`, `d2` = period of `v`, `r = d1 * d2 - 1`!
  obtain ⟨d1, hd1_pos, _, hd1⟩ := exists_cycle_period h.a hu
  obtain ⟨d2, hd2_pos, _, hd2⟩ := exists_cycle_period h.a hv
  have hd12 : 1 ≤ d1 * d2 := by nlinarith
  have hiter_mul : ∀ {q : Fin n} {d : ℕ}, (h.a^[d]) q = q → ∀ m, (h.a^[d * m]) q = q := by
    intro q d hd m; induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd, ih]
  have hpInv_eq_u : pInv h.a u = (h.a^[d1 * d2 - 1]) u := by
    apply a_injOn_cyclicSet h.a (pInv_mem_cyclicSet h.a hu) (a_iter_mem_cyclicSet h.a hu _)
    rw [a_pInv h.a hu, ← Function.iterate_succ_apply' h.a, Nat.succ_eq_add_one, show d1 * d2 - 1 + 1 = d1 * d2 by omega]
    exact (hiter_mul hd1 d2).symm
  have hpInv_eq_v : pInv h.a v = (h.a^[d1 * d2 - 1]) v := by
    apply a_injOn_cyclicSet h.a (pInv_mem_cyclicSet h.a hv) (a_iter_mem_cyclicSet h.a hv _)
    rw [a_pInv h.a hv, ← Function.iterate_succ_apply' h.a, Nat.succ_eq_add_one, show d1 * d2 - 1 + 1 = d1 * d2 by omega,
      Nat.mul_comm]
    exact (hiter_mul hd2 d1).symm
  rw [hpInv_eq_u, hpInv_eq_v]
  -- Apply `hasArcHK_a` `(d1 * d2 - 1)` times
  have hrec : ∀ r, hasArcHK h ((h.a^[r]) u) ((h.a^[r]) v) := by
    intro r; induction r with
    | zero => exact ⟨hu, hv, steps, x, y, t, hex, hlen, hu_eq, hv_eq⟩
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hasArcHK_a h ih
  exact hrec (d1 * d2 - 1)

/-- Reachability in a digraph `R` on `C`. -/
def DigraphReach (R : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  Relation.ReflTransGen R u v

/-- A subset `S ⊆ C` is a sink SCC of digraph `R` on `C` if `S` is nonempty, every `u, v ∈ S`
    are mutually reachable in `R`, and no `R`-arc leaves `S`. -/
def IsSinkSCC (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧
  S ⊆ cyclicSet h.a ∧
  (∀ u ∈ S, ∀ v ∈ S, DigraphReach R u v) ∧
  (∀ u ∈ S, ∀ v : Fin n, R u v → v ∈ S)

lemma reach_a_of_inv {R : Fin n → Fin n → Prop}
    (hinv : ∀ u v, R u v → R (h.a u) (h.a v)) {u v : Fin n}
    (hr : DigraphReach R u v) : DigraphReach R (h.a u) (h.a v) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hinv _ _ hstep)

lemma reach_pInv_of_inv {R : Fin n → Fin n → Prop}
    (hinv : ∀ u v, R u v → R (pInv h.a u) (pInv h.a v)) {u v : Fin n}
    (hr : DigraphReach R u v) : DigraphReach R (pInv h.a u) (pInv h.a v) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hinv _ _ hstep)

/-- Excising repeated off-cycle vertices from any excursion from `x` to `y` yields an excursion
    from `x` to `y` of length at most `h_trans + 1 ≤ K`. -/
lemma exists_short_excursion_same_endpoints {steps : List (Option (Fin k))} {x y : Fin n}
    (hex : IsExcursion h steps x y) :
    ∃ steps' : List (Option (Fin k)),
      IsExcursion h steps' x y ∧ steps'.length ≤ (n - (cyclicSet h.a).card) + 1 := by
  classical
  have hP : ∃ L, ∃ s : List (Option (Fin k)), IsExcursion h s x y ∧ s.length = L :=
    ⟨steps.length, steps, hex, rfl⟩
  obtain ⟨s, hs, hlen⟩ := Nat.find_spec hP
  refine ⟨s, hs, ?_⟩
  by_contra hgt
  -- The `s.length - 1` intermediate states `((stepsWord h s).take i).foldl f x` for `1 ≤ i < s.length`
  -- all lie in `univ \ cyclicSet h.a`, which has cardinality `n - |C| < s.length - 1`!
  obtain ⟨hne, hxC, hyC, hfold, hinter, heff⟩ := hs
  have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hne
  let g : Fin (s.length - 1) → Fin n := fun i => ((stepsWord h s).take (i.1 + 1)).foldl f x
  have hmaps : ∀ i : Fin (s.length - 1), g i ∈ Finset.univ \ cyclicSet h.a := fun i =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hinter (i.1 + 1) (by omega) (by omega)⟩
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := Finset.univ \ cyclicSet h.a)
      (fun i _ => hmaps i) hinj.injOn
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at this
    simp at this; omega
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij, hne_ij⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hne_ij.symm (by omega)
  -- Excise segment `[i.1 + 1, j.1 + 1)` from `s`
  let s' := s.take (i.1 + 1) ++ s.drop (j.1 + 1)
  have hs'_len : s'.length < s.length := by
    simp only [s', List.length_append, List.length_take, List.length_drop]
    have := i.2; have := j.2; omega
  have hs'_ne : s' ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [s', List.length_append, List.length_take, List.length_nil] at this
    omega
  -- Helper: trajectory of `s'` matches `s` before `i.1 + 1` and shifts by `j.1 - i.1` after `i.1 + 1`
  have htraj : ∀ t ≤ s'.length,
      ((stepsWord h s').take t).foldl f x =
        if t ≤ i.1 + 1 then ((stepsWord h s).take t).foldl f x
        else ((stepsWord h s).take (t + (j.1 - i.1))).foldl f x := by
    intro t ht
    have htake_s' : stepsWord h s' =
        (stepsWord h s).take (i.1 + 1) ++ (stepsWord h s).drop (j.1 + 1) := by
      simp [stepsWord, s', List.map_append, List.map_take, List.map_drop]
    rw [htake_s']
    by_cases htle : t ≤ i.1 + 1
    · rw [if_pos htle, List.take_append_of_le_length (by simp [stepsWord]; omega),
        List.take_take, Nat.min_eq_left htle]
    · rw [if_neg htle]
      have hlen1 : ((stepsWord h s).take (i.1 + 1)).length = i.1 + 1 := by
        simp [stepsWord]; omega
      rw [List.take_append, List.take_of_length_le (by omega), hlen1,
        List.foldl_append]
      -- `((stepsWord h s).take (i.1 + 1)).foldl f x = g i = g j = ((stepsWord h s).take (j.1 + 1)).foldl f x`
      change ((stepsWord h s).drop (j.1 + 1) |>.take (t - (i.1 + 1))).foldl f (g i) = _
      rw [hij]
      change ((stepsWord h s).drop (j.1 + 1) |>.take (t - (i.1 + 1))).foldl f
        (((stepsWord h s).take (j.1 + 1)).foldl f x) = _
      rw [← List.foldl_append]
      congr 1
      have hEq : (stepsWord h s).take (j.1 + 1) ++ ((stepsWord h s).drop (j.1 + 1)).take (t - (i.1 + 1)) =
          (stepsWord h s).take (t + (j.1 - i.1)) := by
        rw [← List.take_add]
        congr 1; omega
      exact hEq
  have hs'_ex : IsExcursion h s' x y := by
    refine ⟨hs'_ne, hxC, hyC, ?_, ?_, ?_⟩
    · have h1 := htraj s'.length le_rfl
      have hnotle : ¬ s'.length ≤ i.1 + 1 := by
        simp only [s', List.length_append, List.length_take, List.length_drop]
        have := i.2; have := j.2; omega
      rw [if_neg hnotle] at h1
      have hEq : s'.length + (j.1 - i.1) = s.length := by
        simp only [s', List.length_append, List.length_take, List.length_drop]
        have := i.2; have := j.2; omega
      rw [hEq] at h1
      rw [List.take_of_length_le (by simp)] at h1
      rw [List.take_of_length_le (by simp)] at h1
      exact h1.trans hfold
    · intro t ht1 htlt
      rw [htraj t (by omega)]
      split_ifs with htle
      · exact hinter t ht1 (by omega)
      · have hEq : s'.length + (j.1 - i.1) = s.length := by
          simp only [s', List.length_append, List.length_take, List.length_drop]
          have := i.2; have := j.2; omega
        exact hinter (t + (j.1 - i.1)) (by omega) (by omega)
    · intro t ht
      rw [htraj t (by omega)]
      by_cases htle : t < i.1 + 1
      · have hle : t ≤ i.1 + 1 := by omega
        rw [if_pos hle]
        have hget : s'[t] = s[t] := by
          simp only [s']
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        rw [hget]
        exact heff t (by omega)
      · have hgt' : ¬ (t ≤ i.1 + 1) ∨ t = i.1 + 1 := by omega
        have hEq_s : s'.length + (j.1 - i.1) = s.length := by
          simp only [s', List.length_append, List.length_take, List.length_drop]
          have := i.2; have := j.2; omega
        have hget : s'[t] = s[t + (j.1 - i.1)]'(by omega) := by
          simp only [s']
          rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          congr 1; simp; omega
        rw [hget]
        rcases hgt' with hnot | rfl
        · rw [if_neg hnot]; exact heff (t + (j.1 - i.1)) (by omega)
        · rw [if_pos le_rfl]
          have hgi : ((stepsWord h s).take (i.1 + 1)).foldl f x =
              ((stepsWord h s).take (i.1 + 1 + (j.1 - i.1))).foldl f x := by
            have : i.1 + 1 + (j.1 - i.1) = j.1 + 1 := by omega
            rw [this]; exact hij
          rw [hgi]
          exact heff (i.1 + 1 + (j.1 - i.1)) (by omega)
  exact Nat.find_min hP (by omega : s'.length < Nat.find hP) ⟨s', hs'_ex, rfl⟩

/-- Coarse cycle reachability: cycle of `u` reaches cycle of `v` in `H_K` (allowing `SameCycle` steps). -/
def CoarseReach (R : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => SameCycle h.a a b ∨ R a b) u v

lemma coarseReach_HK_iff_H {u v : Fin n} :
    CoarseReach h (hasArcHK h) u v ↔ CoarseReach h (hasArcH h) u v := by
  constructor
  · intro hr
    exact Relation.ReflTransGen.mono (fun _ _ hab => hab.elim Or.inl (fun h' => Or.inr (hasArcHK_imp_hasArcH h h'))) _ _ hr
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      apply Relation.ReflTransGen.trans ih
      rcases hstep with hsc | harc
      · exact Relation.ReflTransGen.single (Or.inl hsc)
      · -- `hasArcH h a b`: shorten excursion to length `≤ h + 1 ≤ K`, preserving endpoints `x, y`!
        obtain ⟨haC, hbC, steps, x, y, t, hex, ha_eq, hb_eq⟩ := harc
        obtain ⟨steps', hex', hlen'⟩ := exists_short_excursion_same_endpoints h hex
        -- Now `a = a^[t + k_a] x` (in same cycle as `x`), and `steps'` gives `hasArcHK` from
        -- `a^[k_a'] x` (also in same cycle as `x`!) to `y`, and `b = a^[t] y` (in same cycle as `y`)!
        have hxC : x ∈ cyclicSet h.a := hex'.2.1
        have hyC : y ∈ cyclicSet h.a := hex'.2.2.1
        have hsc1 : SameCycle h.a _ ((h.a^[stepsACount steps']) x) :=
          sameCycle_trans h.a
            (sameCycle_symm h.a ⟨hxC, haC, t + stepsACount steps, by
              rw [Function.iterate_add_apply]; exact ha_eq.symm⟩)
            ⟨hxC, a_iter_mem_cyclicSet h.a hxC _, stepsACount steps', rfl⟩
        have harc' : hasArcHK h ((h.a^[stepsACount steps']) x) y := by
          refine ⟨a_iter_mem_cyclicSet h.a hxC _, hyC, steps', x, y, 0, hex', ?_, rfl, rfl⟩
          unfold horizon; omega
        have hsc2 : SameCycle h.a y _ :=
          ⟨hyC, hbC, t, hb_eq.symm⟩
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inl hsc1))
          (Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (Or.inr harc'))
            (Relation.ReflTransGen.single (Or.inl hsc2)))

/-- Helper: every `u ∈ C` reaches some vertex `v` in a sink SCC of a finite digraph `R` on `C`. -/
lemma exists_reach_sink_of_finite {R : Fin n → Fin n → Prop}
    (hRC : ∀ u v, R u v → u ∈ cyclicSet h.a ∧ v ∈ cyclicSet h.a)
    {u : Fin n} (hu : u ∈ cyclicSet h.a) :
    ∃ v ∈ cyclicSet h.a, DigraphReach R u v ∧ ∀ w, DigraphReach R v w → DigraphReach R w v := by
  classical
  -- Choose `v` reachable from `u` minimizing `|{w ∈ C | DigraphReach R v w}|`
  let reachSet : Fin n → Finset (Fin n) := fun x =>
    (cyclicSet h.a).filter fun w => DigraphReach R x w
  let reachU : Finset (Fin n) := reachSet u
  have hu_mem : u ∈ reachU := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image reachU (fun x => (reachSet x).card) ⟨u, hu_mem⟩
  rw [Finset.mem_filter] at hv_mem
  refine ⟨v, hv_mem.1, hv_mem.2, fun w hvw => ?_⟩
  have hwC : w ∈ cyclicSet h.a := by
    induction hvw with
    | refl => exact hv_mem.1
    | tail _ hstep _ => exact (hRC _ _ hstep).2
  have hw_mem : w ∈ reachU := Finset.mem_filter.mpr ⟨hwC, Relation.ReflTransGen.trans hv_mem.2 hvw⟩
  have hsub : reachSet w ⊆ reachSet v := fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, Relation.ReflTransGen.trans hvw hz.2⟩
  have hEq : reachSet w = reachSet v :=
    Finset.eq_of_subset_of_card_le hsub (hv_min w hw_mem)
  have hv_in_w : v ∈ reachSet w := hEq.symm ▸ Finset.mem_filter.mpr ⟨hv_mem.1, Relation.ReflTransGen.refl⟩
  exact (Finset.mem_filter.mp hv_in_w).2

/-- Key structural lemma inside any coarse sink SCC `T` of `G`:
    if `x ∈ C` is in a coarse sink SCC (meaning `∀ y, CoarseReach h (hasArcHK h) x y → CoarseReach h (hasArcHK h) y x`),
    then EVERY `H_K`-arc `u → v` with `CoarseReach h (hasArcHK h) x u` is reversible in `H_K`
    (`DigraphReach (hasArcHK h) v u`)! -/
lemma hk_arc_reversible_in_coarse_sink {x : Fin n} (hxC : x ∈ cyclicSet h.a)
    (hx_sink : ∀ y : Fin n, CoarseReach h (hasArcHK h) x y → CoarseReach h (hasArcHK h) y x)
    {u v : Fin n} (hxu : CoarseReach h (hasArcHK h) x u) (huv : hasArcHK h u v) :
    DigraphReach (hasArcHK h) v u := by
  classical
  -- Use the reachability set size `f(z) = |{w ∈ C | DigraphReach (hasArcHK h) z w}|`!
  -- Notice:
  -- 1. `f` is constant on every `a`-cycle (because `a` is an automorphism of `H_K`!).
  -- 2. Along every `H_K`-arc `p → q`, `reachSet q ⊆ reachSet p`, so `f(q) ≤ f(p)`, with
  --    EQUALITY `f(q) = f(p)` iff `reachSet q = reachSet p` iff `DigraphReach (hasArcHK h) q p`!
  -- 3. Therefore `f` is non-increasing along EVERY `CoarseReach` path!
  -- 4. Since `u` and `v` are mutually `CoarseReach`-reachable (as `x` is in a coarse sink SCC!),
  --    `f(u) ≤ f(v)` AND `f(v) ≤ f(u)`, so `f(u) = f(v)`, hence `DigraphReach (hasArcHK h) v u`!!
  -- WHOA!! THAT REPLACES THE ENTIRE CONDENSATION-HEIGHT ARGUMENT IN 10 LINES!!
  let reachSet : Fin n → Finset (Fin n) := fun z =>
    (cyclicSet h.a).filter fun w => DigraphReach (hasArcHK h) z w
  have hf_a : ∀ z ∈ cyclicSet h.a, (reachSet (h.a z)).card = (reachSet z).card := by
    intro z hz
    have himg : (reachSet z).image h.a = reachSet (h.a z) := by
      ext w
      simp only [Finset.mem_image, reachSet, Finset.mem_filter]
      constructor
      · rintro ⟨q, ⟨hqC, hzq⟩, rfl⟩
        exact ⟨a_mem_cyclicSet h.a hqC, reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) hzq⟩
      · rintro ⟨hwC, hazw⟩
        refine ⟨pInv h.a w, ⟨pInv_mem_cyclicSet h.a hwC, ?_⟩, a_pInv h.a hwC⟩
        have h1 := reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) hazw
        rwa [pInv_a h.a hz] at h1
    rw [← himg]
    exact Finset.card_image_of_injOn (a_injOn_cyclicSet h.a |>.mono (Finset.filter_subset _ _))
  have hf_sc : ∀ p q, SameCycle h.a p q → (reachSet q).card = (reachSet p).card := by
    rintro p q ⟨hpC, _, t, rfl⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hf_a _ (a_iter_mem_cyclicSet h.a hpC t)]
      exact ih (a_iter_mem_cyclicSet h.a hpC t)
  have hf_mono : ∀ p q, CoarseReach h (hasArcHK h) p q → (reachSet q).card ≤ (reachSet p).card := by
    intro p q hpq
    induction hpq with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      rcases hstep with hsc | harc
      · rw [hf_sc _ _ hsc]; exact ih
      · have hsub : reachSet _ ⊆ reachSet _ := fun z hz => by
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, Relation.ReflTransGen.head harc hz.2⟩
        exact (Finset.card_le_card hsub).trans ih
  have hxv : CoarseReach h (hasArcHK h) x v :=
    Relation.ReflTransGen.tail hxu (Or.inr huv)
  have hvu_coarse : CoarseReach h (hasArcHK h) v u :=
    Relation.ReflTransGen.trans (hx_sink v hxv) hxu
  have hle1 : (reachSet u).card ≤ (reachSet v).card := hf_mono v u hvu_coarse
  have hsub : reachSet v ⊆ reachSet u := fun z hz => by
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, Relation.ReflTransGen.head huv hz.2⟩
  have hEq : reachSet v = reachSet u := Finset.eq_of_subset_of_card_le hsub hle1
  have hu_in_v : u ∈ reachSet v := hEq.symm ▸ Finset.mem_filter.mpr ⟨huv.1, Relation.ReflTransGen.refl⟩
  exact (Finset.mem_filter.mp hu_in_v).2

/-- **Lemma 2 (Short-Excursion Sink Equivalence):**
    The bounded excursion digraph `H_K` (with `K = h + ℓ + 1`) and the full excursion digraph `H`
    have the exact same sink strongly connected components on `C`. -/
theorem short_excursion_sinks_eq (S : Finset (Fin n)) :
    IsSinkSCC h (hasArcHK h) S ↔ IsSinkSCC h (hasArcH h) S := by
  classical
  -- Core claim: for every `x ∈ C` in a coarse sink SCC of `G`, every `H`-arc `u → v` with
  -- `CoarseReach h (hasArcHK h) x u` satisfies `DigraphReach (hasArcHK h) u v`!
  have hcore : ∀ x ∈ cyclicSet h.a,
      (∀ y, CoarseReach h (hasArcHK h) x y → CoarseReach h (hasArcHK h) y x) →
      ∀ u v, CoarseReach h (hasArcHK h) x u → hasArcH h u v → DigraphReach (hasArcHK h) u v := by
    intro x hxC hx_sink
    -- Define `CT := {z ∈ C | CoarseReach h (hasArcHK h) x z}`
    let CT : Fin n → Prop := fun z => CoarseReach h (hasArcHK h) x z
    -- Equivalence relation `u ~ v` on `CT`: `DigraphReach (hasArcHK h) u v`
    -- Since every `H_K`-arc inside `CT` is reversible (by `hk_arc_reversible_in_coarse_sink`),
    -- `DigraphReach (hasArcHK h)` is symmetric on `CT`!
    have hsymm : ∀ u v, CT u → DigraphReach (hasArcHK h) u v → DigraphReach (hasArcHK h) v u := by
      intro u v hu hruv
      induction hruv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hrub hbc ih =>
        have hub_coarse : CoarseReach h (hasArcHK h) u b :=
          Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hrub
        have hb : CT b := Relation.ReflTransGen.trans hu hub_coarse
        exact Relation.ReflTransGen.trans (hk_arc_reversible_in_coarse_sink h hxC hx_sink hb hbc) ih
    -- Define `StepR z z'`: either `z' = a z` or `∃ idx, IsSimpleIdempotent (f · idx) ∧ f z idx = z' ∧ z' ≠ z`
    let StepR : Fin n → Fin n → Prop := fun z z' =>
      z' = h.a z ∨ ∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f z idx = z' ∧ z' ≠ z
    -- `RT u`: `u` is reachable from `CT` via `StepR`
    let RT : Fin n → Prop := fun u => ∃ c, CT c ∧ Relation.ReflTransGen StepR c u
    -- Every `u ∈ RT` has `phaseProj h.a u ∈ CT` (splitting any `StepR`-path from `CT` to `u` followed by `a^{d(u)}` into excursions)
    have hRT_proj : ∀ u, RT u → CT (phaseProj h.a u) := by
      -- Prove by induction on the `StepR`-path from `c ∈ CT` to `u`?
      -- Even simpler: prove `∀ c u, CT c → Relation.ReflTransGen StepR c u → ∀ z ∈ cyclicSet h.a, Relation.ReflTransGen StepR u z → CT z`?
      -- Even better! Track the LAST cyclic state on the path from `c ∈ CT` to `u`!
      -- If `u ∈ C`, `phaseProj u = u`; if `u ∉ C`, the tail from the last cyclic state `c' ∈ CT` to `u`
      -- plus `a^{d(u)}` is an excursion from `c'` to `a^{d(u)} u`, so `CT (a^{d(u)} u)`, hence `CT (phaseProj u)`!
      -- Let's prove by induction on `Relation.ReflTransGen StepR c u` that:
      -- `CT (phaseProj h.a u)`! Wait: if `u → v` is a merge step, `phaseProj u` and `phaseProj v` might be in DIFFERENT cycles,
      -- so we MUST use the path `P` from `CT` to `u`!
      -- Let's prove: for any `u`, if `∃ c, CT c ∧ ∃ steps, (stepsWord h steps).foldl f c = u ∧ ...`, then `CT (phaseProj u)` AND `DigraphReach (hasArcHK h) (a^[|P|_a] c') (phaseProj u)`!
      -- WAIT A SECOND!
      -- Look at `main.tex` lines 641–653! We can prove BOTH `CT (phaseProj u)` AND `∀ merge u → v, phaseProj u ~ phaseProj v`
      -- directly from shortest `StepR`-paths from `CT` to `u`!
      -- Let's check: any path `P` from `c ∈ CT` to `u` of minimal length has `c ∈ CT`, all intermediate states in `Q \ C`,
      -- and no repeated off-cycle states, so `|P| ≤ h`!
      -- Wait: why does a path from `c ∈ CT` to `u` have `c' ∈ CT` at its LAST visit to `C`?
      -- Because we can prove by induction on path length `L` that EVERY state `c'` in `C` visited along a `StepR`-path
      -- starting from `CT` lies in `CT`!
      -- Proof of THAT by strong induction on `L`:
      -- Split at the FIRST return to `C` after `c ∈ CT`: the prefix is an excursion from `c ∈ CT` to `c1 ∈ C`,
      -- which gives `hasArcH h (a^[k_a] c) c1`, hence `CoarseReach h (hasArcH h) c c1`, hence `CoarseReach h (hasArcHK h) c c1`,
      -- so `c1 ∈ CT`! Then apply IH to the remaining suffix from `c1 ∈ CT`!
      have hvisit_CT : ∀ (L : ℕ) (steps : List (Option (Fin k))) (c : Fin n),
          steps.length = L → CT c → c ∈ cyclicSet h.a →
          (∀ i (hi : i < steps.length),
            match steps[i] with
            | none => True
            | some idx => IsSimpleIdempotent (fun s => f s idx) ∧
                f (((stepsWord h steps).take i).foldl f c) idx ≠ ((stepsWord h steps).take i).foldl f c) →
          (stepsWord h steps).foldl f c ∈ cyclicSet h.a →
          CT ((stepsWord h steps).foldl f c) := by
        intro L
        induction L using Nat.strong_induction_on with
        | ind L ih =>
          intro steps c hlen hcCT hcC heff hend
          by_cases hL0 : L = 0
          · have hnil : steps = [] := List.eq_nil_of_length_eq_zero (by omega)
            simpa [hnil, stepsWord] using hcCT
          · -- Find the FIRST `i ≥ 1` (`i ≤ L`) where `((stepsWord h steps).take i).foldl f c ∈ C`
            have hex_ret : ∃ i, 1 ≤ i ∧ i ≤ L ∧ ((stepsWord h steps).take i).foldl f c ∈ cyclicSet h.a :=
              ⟨L, by omega, le_rfl, by rw [List.take_of_length_le (by simp [hlen])]; exact hend⟩
            let i0 := Nat.find hex_ret
            obtain ⟨hi0_1, hi0_le, hi0_C⟩ := Nat.find_spec hex_ret
            -- Prefix `s1 := steps.take i0` is an excursion from `c` to `c1`!
            let s1 := steps.take i0
            let c1 := (stepsWord h s1).foldl f c
            have hs1_len : s1.length = i0 := by simp [s1]; omega
            have hc1_eq : c1 = ((stepsWord h steps).take i0).foldl f c := by
              simp [c1, s1, stepsWord, List.map_take]
            have hs1_ex : IsExcursion h s1 c c1 := by
              refine ⟨by intro hnil; have := congrArg List.length hnil; simp [hs1_len] at this; omega,
                hcC, hc1_eq ▸ hi0_C, rfl, ?_, ?_⟩
              · intro j hj1 hjlt
                have hj_lt : j < i0 := by omega
                have hnot := Nat.find_min hex_ret hj_lt
                push_neg at hnot
                have hEq : ((stepsWord h s1).take j) = (stepsWord h steps).take j := by
                  simp [s1, stepsWord, List.map_take, List.take_take, Nat.min_eq_left (by omega : j ≤ i0)]
                rw [hEq]
                exact hnot hj1 (by omega)
              · intro j hj
                have hj_lt : j < i0 := by omega
                have hget : s1[j] = steps[j]'(by omega) := List.getElem_take
                have hEq : ((stepsWord h s1).take j) = (stepsWord h steps).take j := by
                  simp [s1, stepsWord, List.map_take, List.take_take, Nat.min_eq_left (by omega : j ≤ i0)]
                rw [hget, hEq]
                exact heff j (by omega)
            -- Hence `hasArcH h (a^[k_a] c) c1`, so `CoarseReach h (hasArcHK h) c c1`, so `CT c1`!
            have hc1_CT : CT c1 := by
              have harc : hasArcH h ((h.a^[stepsACount s1]) c) c1 :=
                ⟨a_iter_mem_cyclicSet h.a hcC _, hc1_eq ▸ hi0_C, s1, c, c1, 0, hs1_ex, rfl, rfl⟩
              have hcrH : CoarseReach h (hasArcH h) c c1 :=
                Relation.ReflTransGen.trans
                  (Relation.ReflTransGen.single (Or.inl ⟨hcC, a_iter_mem_cyclicSet h.a hcC _, stepsACount s1, rfl⟩))
                  (Relation.ReflTransGen.single (Or.inr harc))
              exact Relation.ReflTransGen.trans hcCT ((coarseReach_HK_iff_H h).mpr hcrH)
            -- Now apply IH to suffix `s2 := steps.drop i0` of length `L - i0 < L` starting at `c1`!
            let s2 := steps.drop i0
            have hfold_split : (stepsWord h steps).foldl f c = (stepsWord h s2).foldl f c1 := by
              have hsp : stepsWord h steps = stepsWord h s1 ++ stepsWord h s2 := by
                simp [stepsWord, s1, s2, ← List.map_append]
              rw [hsp, List.foldl_append]
            rw [hfold_split]
            apply ih (L - i0) (by omega) s2 c1 (by simp [s2]; omega) hc1_CT (hc1_eq ▸ hi0_C)
            · intro j hj
              have hget : s2[j] = steps[i0 + j]'(by simp [s2] at hj; omega) := List.getElem_drop
              have hEq : ((stepsWord h s2).take j).foldl f c1 =
                  ((stepsWord h steps).take (i0 + j)).foldl f c := by
                simp only [c1, s1, s2, stepsWord, List.map_take, List.map_drop, ← List.foldl_append]
                congr 1
                rw [← List.take_add]
              rw [hget, hEq]
              exact heff (i0 + j) (by simp [s2] at hj; omega)
            · rwa [← hfold_split]
      -- Now deduce `CT (phaseProj h.a u)` from `RT u`!
      intro u ⟨c, hcCT, hru⟩
      -- Convert `Relation.ReflTransGen StepR c u` to a step list `steps`
      have hto_steps : ∀ {a b : Fin n}, Relation.ReflTransGen StepR a b →
          ∃ steps : List (Option (Fin k)),
            (stepsWord h steps).foldl f a = b ∧
            ∀ i (hi : i < steps.length),
              match steps[i] with
              | none => True
              | some idx => IsSimpleIdempotent (fun s => f s idx) ∧
                  f (((stepsWord h steps).take i).foldl f a) idx ≠ ((stepsWord h steps).take i).foldl f a := by
        intro a b hab
        induction hab with
        | refl => exact ⟨[], rfl, fun i hi => by simp at hi⟩
        | @tail b d hab hbd ih =>
          obtain ⟨s, hsfold, hseff⟩ := ih
          rcases hbd with rfl | ⟨idx, hsimp, hfb, hne⟩
          · refine ⟨s ++ [none], by simp [List.foldl_append, hsfold, stepToLetter, h.ha], ?_⟩
            intro i hi
            by_cases hlt : i < s.length
            · rw [List.getElem_append_left hlt]
              have htake : (stepsWord h (s ++ [none])).take i = (stepsWord h s).take i := by
                rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
              rw [htake]; exact hseff i hlt
            · have hiEq : i = s.length := by simp at hi; omega
              subst hiEq; simp
          · refine ⟨s ++ [some idx], by simp [List.foldl_append, hsfold, stepToLetter, hfb], ?_⟩
            intro i hi
            by_cases hlt : i < s.length
            · rw [List.getElem_append_left hlt]
              have htake : (stepsWord h (s ++ [some idx])).take i = (stepsWord h s).take i := by
                rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
              rw [htake]; exact hseff i hlt
            · have hiEq : i = s.length := by simp at hi; omega
              subst hiEq
              have hget : (s ++ [some idx])[s.length]'(by simp) = some idx := by simp
              have htake : (stepsWord h (s ++ [some idx])).take s.length = stepsWord h s := by
                simp
              rw [hget, htake, hsfold]
              exact ⟨hsimp, by rw [hfb]; exact hne⟩
      have hcC : c ∈ cyclicSet h.a := by
        cases hcCT with
        | refl => exact hxC
        | tail _ hstep =>
          rcases hstep with ⟨_, h2, _⟩ | harc
          · exact h2
          · exact harc.2.1
      obtain ⟨s, hsfold, hseff⟩ := hto_steps hru
      -- Append `transDepth h.a u` copies of `none` (`a`-steps) to reach `a^[d(u)] u ∈ C`
      let sFull := s ++ List.replicate (transDepth h.a u) none
      have hrep_none : ∀ r q, (stepsWord h (List.replicate r none)).foldl f q = (h.a^[r]) q := by
        intro r; induction r with
        | zero => intro q; rfl
        | succ r ih =>
          intro q
          rw [List.replicate_succ, stepsWord_cons, List.foldl_cons, stepToLetter, h.ha, ih, Function.iterate_succ_apply]
      have hfull_fold : (stepsWord h sFull).foldl f c = (h.a^[transDepth h.a u]) u := by
        simp [sFull, List.foldl_append, hsfold, hrep_none]
      have hfull_CT : CT ((h.a^[transDepth h.a u]) u) := by
        rw [← hfull_fold]
        apply hvisit_CT sFull.length sFull c rfl hcCT hcC
        · intro i hi
          by_cases hlt : i < s.length
          · rw [List.getElem_append_left hlt]
            have htake : (stepsWord h sFull).take i = (stepsWord h s).take i := by
              rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
            rw [htake]; exact hseff i hlt
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]
            trivial
        · rw [hfull_fold]; exact a_iter_transDepth_mem h.a u
      -- `phaseProj h.a u` is in the same cycle as `a^[d(u)] u`, so `CT (phaseProj h.a u)`!
      have hsc_proj : SameCycle h.a ((h.a^[transDepth h.a u]) u) (phaseProj h.a u) :=
        sameCycle_symm h.a ⟨phaseProj_mem_cyclicSet h.a u, a_iter_transDepth_mem h.a u,
          transDepth h.a u, a_iter_pInv_iter h.a (a_iter_transDepth_mem h.a u) _⟩
      exact Relation.ReflTransGen.tail hfull_CT (Or.inl hsc_proj)
    -- Claim: for every `u ∈ RT` and every effective merge `u → v` (from `idx`), `phaseProj u ~ phaseProj v`!
    have hmerge_equiv : ∀ u v : Fin n, RT u →
        (∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f u idx = v ∧ v ≠ u) →
        DigraphReach (hasArcHK h) (phaseProj h.a u) (phaseProj h.a v) := by
      intro u v hRTu ⟨idx, hsimp, hfuv, hvne⟩
      -- Choose a shortest step-list `P` from some `c ∈ CT` to `u` using `a` and effective merges
      have hexP : ∃ L, ∃ c : Fin n, ∃ P : List (Option (Fin k)),
          CT c ∧ c ∈ cyclicSet h.a ∧ P.length = L ∧ (stepsWord h P).foldl f c = u ∧
          (∀ i, 1 ≤ i → i < P.length → ((stepsWord h P).take i).foldl f c ∉ cyclicSet h.a) ∧
          (∀ i (hi : i < P.length),
            match P[i] with
            | none => True
            | some idx' => IsSimpleIdempotent (fun s => f s idx') ∧
                f (((stepsWord h P).take i).foldl f c) idx' ≠ ((stepsWord h P).take i).foldl f c) := by
        by_cases huC : u ∈ cyclicSet h.a
        · have huCT : CT u := by simpa [phaseProj_of_mem_cyclicSet h.a huC] using hRT_proj u hRTu
          exact ⟨0, u, [], huCT, huC, rfl, rfl, fun _ h1 h2 => by simp at h2, fun _ hi => by simp at hi⟩
        · -- Extract a step list from `RT u` and take the suffix starting from its LAST visit to `C`!
          obtain ⟨c0, hc0CT, hru⟩ := hRTu
          have hc0C : c0 ∈ cyclicSet h.a := by
            cases hc0CT with
            | refl => exact hxC
            | tail _ hstep =>
              rcases hstep with ⟨_, h2, _⟩ | harc
              · exact h2
              · exact harc.2.1
          -- Convert `hru` to a step list `s`
          have hto : ∀ {a b : Fin n}, Relation.ReflTransGen StepR a b →
              ∃ s : List (Option (Fin k)), (stepsWord h s).foldl f a = b ∧
                ∀ i (hi : i < s.length),
                  match s[i] with
                  | none => True
                  | some idx' => IsSimpleIdempotent (fun q => f q idx') ∧
                      f (((stepsWord h s).take i).foldl f a) idx' ≠ ((stepsWord h s).take i).foldl f a := by
            intro a b hab
            induction hab with
            | refl => exact ⟨[], rfl, fun i hi => by simp at hi⟩
            | @tail b d hab hbd ih =>
              obtain ⟨s, hsfold, hseff⟩ := ih
              rcases hbd with rfl | ⟨idx', hsimp', hfb, hne'⟩
              · refine ⟨s ++ [none], by simp [List.foldl_append, hsfold, stepToLetter, h.ha], ?_⟩
                intro i hi
                by_cases hlt : i < s.length
                · rw [List.getElem_append_left hlt]
                  have htake : (stepsWord h (s ++ [none])).take i = (stepsWord h s).take i := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]; exact hseff i hlt
                · have hiEq : i = s.length := by simp at hi; omega
                  subst hiEq; simp
              · refine ⟨s ++ [some idx'], by simp [List.foldl_append, hsfold, stepToLetter, hfb], ?_⟩
                intro i hi
                by_cases hlt : i < s.length
                · rw [List.getElem_append_left hlt]
                  have htake : (stepsWord h (s ++ [some idx'])).take i = (stepsWord h s).take i := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]; exact hseff i hlt
                · have hiEq : i = s.length := by simp at hi; omega
                  subst hiEq
                  have hget : (s ++ [some idx'])[s.length]'(by simp) = some idx' := by simp
                  have htake : (stepsWord h (s ++ [some idx'])).take s.length = stepsWord h s := by
                    simp
                  rw [hget, htake, hsfold]
                  exact ⟨hsimp', by rw [hfb]; exact hne'⟩
          obtain ⟨s, hsfold, hseff⟩ := hto hru
          -- Find the largest index `i0 ≤ s.length` where `((stepsWord h s).take i0).foldl f c0 ∈ C`
          let cycIdxs : Finset (Fin (s.length + 1)) :=
            Finset.univ.filter fun i => ((stepsWord h s).take i.1).foldl f c0 ∈ cyclicSet h.a
          have h0_mem : (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) ∈ cycIdxs := by
            simp [cycIdxs, hc0C]
          let i0 := cycIdxs.max' ⟨⟨0, Nat.zero_lt_succ _⟩, h0_mem⟩
          have hi0_mem : i0 ∈ cycIdxs := Finset.max'_mem cycIdxs _
          have hi0_C : ((stepsWord h s).take i0.1).foldl f c0 ∈ cyclicSet h.a :=
            (Finset.mem_filter.mp hi0_mem).2
          -- The state `c := ((stepsWord h s).take i0.1).foldl f c0` is in `RT`, hence `CT c`!
          have hc_RT : RT (((stepsWord h s).take i0.1).foldl f c0) := by
            refine ⟨c0, hc0CT, ?_⟩
            -- Build `ReflTransGen StepR c0 (((stepsWord h s).take i0.1).foldl f c0)` by induction on `i0.1`
            suffices ∀ j ≤ s.length, Relation.ReflTransGen StepR c0 (((stepsWord h s).take j).foldl f c0) from
              this i0.1 (by omega)
            intro j
            induction j with
            | zero => intro _; exact Relation.ReflTransGen.refl
            | succ j ihj =>
              intro hj
              have htake : (stepsWord h s).take (j + 1) =
                  (stepsWord h s).take j ++ [stepToLetter h s[j]] := by
                rw [stepsWord_take, List.take_succ_eq_append_getElem (by omega : j < s.length),
                  stepsWord_append, stepsWord_take]
                rfl
              rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
              apply Relation.ReflTransGen.tail (ihj (by omega))
              have he := hseff j (by omega)
              cases hsj : s[j] with
              | none => left; simp [stepToLetter, h.ha]
              | some idx' =>
                rw [hsj] at he
                right; exact ⟨idx', he.1, rfl, he.2⟩
          have hc_CT : CT (((stepsWord h s).take i0.1).foldl f c0) := by
            have := hRT_proj _ hc_RT
            rwa [phaseProj_of_mem_cyclicSet h.a hi0_C] at this
          let c := ((stepsWord h s).take i0.1).foldl f c0
          let P := s.drop i0.1
          refine ⟨P.length, c, P, hc_CT, hi0_C, rfl, ?_, ?_, ?_⟩
          · dsimp only [P, c]
            rw [← List.foldl_append, stepsWord_take, ← stepsWord_append, List.take_append_drop]
            exact hsfold
          · intro j hj1 hjlt hmemC
            have hj_le : i0.1 + j ≤ s.length := by simp [P] at hjlt; omega
            have hEq : ((stepsWord h P).take j).foldl f c =
                ((stepsWord h s).take (i0.1 + j)).foldl f c0 := by
              simp only [P, c, stepsWord, List.map_take, List.map_drop, ← List.foldl_append]
              congr 1; rw [← List.take_add]
            rw [hEq] at hmemC
            have hmem_idx : (⟨i0.1 + j, by omega⟩ : Fin (s.length + 1)) ∈ cycIdxs :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemC⟩
            have hle := Finset.le_max' cycIdxs _ hmem_idx
            change i0.1 + j ≤ i0.1 at hle
            omega
          · intro j hj
            have hget : P[j] = s[i0.1 + j]'(by simp [P] at hj; omega) := List.getElem_drop
            have hEq : ((stepsWord h P).take j).foldl f c =
                ((stepsWord h s).take (i0.1 + j)).foldl f c0 := by
              simp only [P, c, stepsWord, List.map_take, List.map_drop, ← List.foldl_append]
              congr 1; rw [← List.take_add]
            rw [hget, hEq]
            exact hseff (i0.1 + j) (by simp [P] at hj; omega)
      -- Pick a minimal-length such `P`: then `P.length ≤ h_trans = n - |C|`!
      obtain ⟨c, P, hcCT, hcC, hPlen, hPfold, hPinter, hPeff⟩ := Nat.find_spec hexP
      have hP_le : P.length ≤ n - (cyclicSet h.a).card := by
        by_contra hgt
        -- If `P.length > n - |C|`, then `P.length ≥ 1` and `u ∉ C` (else `L = 0` would be smaller!)
        have hu_notC : u ∉ cyclicSet h.a := by
          intro huC
          have huCT : CT u := by simpa [phaseProj_of_mem_cyclicSet h.a huC] using hRT_proj u hRTu
          exact Nat.find_min hexP (by omega : 0 < Nat.find hexP)
            ⟨u, [], huCT, huC, rfl, rfl, fun _ _ h2 => by simp at h2, fun _ hi => by simp at hi⟩
        -- The `P.length` states `((stepsWord h P).take (i + 1)).foldl f c` for `i < P.length`
        -- all lie in `univ \ C` (including `u` at `i = P.length - 1`), so two repeat!
        let g : Fin P.length → Fin n := fun i => ((stepsWord h P).take (i.1 + 1)).foldl f c
        have hmaps : ∀ i : Fin P.length, g i ∈ Finset.univ \ cyclicSet h.a := by
          intro i
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hlt : i.1 + 1 < P.length
          · exact hPinter (i.1 + 1) (by omega) hlt
          · have hEq : i.1 + 1 = P.length := by omega
            have : g i = u := by
              dsimp only [g]; rw [hEq, List.take_of_length_le (by simp)]; exact hPfold
            rw [this]; exact hu_notC
        have hnotinj : ¬ Function.Injective g := by
          intro hinj
          have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := Finset.univ \ cyclicSet h.a)
            (fun i _ => hmaps i) hinj.injOn
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at this
          simp at this; omega
        unfold Function.Injective at hnotinj
        push_neg at hnotinj
        obtain ⟨i, j, hij, hne_ij⟩ := hnotinj
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm hne_ij.symm (by omega)
        let P' := P.take (i.1 + 1) ++ P.drop (j.1 + 1)
        have hP'_len : P'.length < P.length := by
          simp only [P', List.length_append, List.length_take, List.length_drop]
          have := i.2; have := j.2; omega
        -- Same excision trajectory check as before
        have htraj : ∀ t ≤ P'.length,
            ((stepsWord h P').take t).foldl f c =
              if t ≤ i.1 + 1 then ((stepsWord h P).take t).foldl f c
              else ((stepsWord h P).take (t + (j.1 - i.1))).foldl f c := by
          intro t ht
          have htake_P' : stepsWord h P' =
              (stepsWord h P).take (i.1 + 1) ++ (stepsWord h P).drop (j.1 + 1) := by
            simp [stepsWord, P', List.map_append, List.map_take, List.map_drop]
          rw [htake_P']
          by_cases htle : t ≤ i.1 + 1
          · rw [if_pos htle, List.take_append_of_le_length (by have := i.2; simp; omega),
              List.take_take, Nat.min_eq_left htle]
          · rw [if_neg htle]
            have hlen1 : ((stepsWord h P).take (i.1 + 1)).length = i.1 + 1 := by simp
            rw [List.take_append, List.take_of_length_le (by omega), hlen1,
              List.foldl_append]
            change ((stepsWord h P).drop (j.1 + 1) |>.take (t - (i.1 + 1))).foldl f (g i) = _
            rw [hij]
            change ((stepsWord h P).drop (j.1 + 1) |>.take (t - (i.1 + 1))).foldl f
              (((stepsWord h P).take (j.1 + 1)).foldl f c) = _
            rw [← List.foldl_append]
            congr 1; rw [← List.take_add]; congr 1; omega
        have hP'_eq : P'.length + (j.1 - i.1) = P.length := by
          simp only [P', List.length_append, List.length_take, List.length_drop]
          have := i.2; have := j.2; omega
        apply Nat.find_min hexP (by omega : P'.length < Nat.find hexP)
        refine ⟨c, P', hcCT, hcC, rfl, ?_, ?_, ?_⟩
        · have h1 := htraj P'.length le_rfl
          split_ifs at h1 with htle
          · -- `P'.length = i.1 + 1`, so `j.1 + 1 = P.length`, hence `g i = g j = u`!
            have hEq1 : P'.length = i.1 + 1 := by
              simp only [P', List.length_append, List.length_take, List.length_drop] at htle ⊢
              have := i.2; have := j.2; omega
            have hEq2 : j.1 + 1 = P.length := by omega
            have hgu : g j = u := by
              dsimp only [g]; rw [hEq2, List.take_of_length_le (by simp)]; exact hPfold
            have hgi : ((stepsWord h P).take P'.length).foldl f c = g i := by simp [g, hEq1]
            rw [List.take_of_length_le (by simp)] at h1
            exact h1.trans (hgi.trans (hij.trans hgu))
          · rw [hP'_eq] at h1
            rw [List.take_of_length_le (by simp)] at h1
            rw [List.take_of_length_le (by simp)] at h1
            exact h1.trans hPfold
        · intro t ht1 htlt
          rw [htraj t (by omega)]
          split_ifs with htle
          · exact hPinter t ht1 (by omega)
          · exact hPinter (t + (j.1 - i.1)) (by omega) (by omega)
        · intro t ht
          rw [htraj t (by omega)]
          by_cases htle : t < i.1 + 1
          · rw [if_pos (by omega : t ≤ i.1 + 1)]
            have hget : P'[t] = P[t] := by
              simp only [P']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [hget]; exact hPeff t (by omega)
          · have hget : P'[t] = P[t + (j.1 - i.1)]'(by omega) := by
              simp only [P']; rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              congr 1; simp; omega
            rw [hget]
            by_cases hEq : t = i.1 + 1
            · subst hEq; rw [if_pos le_rfl]
              have hgi : ((stepsWord h P).take (i.1 + 1)).foldl f c =
                  ((stepsWord h P).take (i.1 + 1 + (j.1 - i.1))).foldl f c := by
                rw [show i.1 + 1 + (j.1 - i.1) = j.1 + 1 by omega]; exact hij
              rw [hgi]; exact hPeff (i.1 + 1 + (j.1 - i.1)) (by omega)
            · rw [if_neg (by omega)]; exact hPeff (t + (j.1 - i.1)) (by omega)
      -- Now:
      -- (a) `a^[|P|_a] c ~ phaseProj u` (trivially equal if `P = []`, else via excursion `P ++ a^{d(u)}` of length `≤ h + ℓ < K`)
      -- (b) `a^[|P|_a] c ~ phaseProj v` via excursion `P ++ [some idx] ++ a^{d(v)}` of length `≤ h + 1 + ℓ = K`!
      have hrep_none : ∀ r q, (stepsWord h (List.replicate r none)).foldl f q = (h.a^[r]) q := by
        intro r; induction r with
        | zero => intro q; rfl
        | succ r ih =>
          intro q
          rw [List.replicate_succ, stepsWord_cons, List.foldl_cons, stepToLetter, h.ha, ih, Function.iterate_succ_apply]
      have hrep_aCount : ∀ r, stepsACount (List.replicate r (none : Option (Fin k))) = r := by
        intro r; induction r with
        | zero => rfl
        | succ r ih => unfold stepsACount at ih ⊢; rw [List.replicate_succ, List.countP_cons]; simp [ih]
      -- (a) `DigraphReach (hasArcHK h) (a^[|P|_a] c) (phaseProj u)`
      have hreach_u : DigraphReach (hasArcHK h) ((h.a^[stepsACount P]) c) (phaseProj h.a u) := by
        by_cases hP0 : P = []
        · subst hP0
          have hcu : c = u := by simpa [stepsWord] using hPfold
          subst hcu
          simp only [stepsACount, List.countP_nil, Function.iterate_zero, id_eq,
            phaseProj_of_mem_cyclicSet h.a hcC]
          exact Relation.ReflTransGen.refl
        · -- `P ≠ []`, so `u ∉ C` (else `L = 0` would beat `P.length ≥ 1`!), hence `P ++ a^{d(u)}` is an excursion!
          have hu_notC : u ∉ cyclicSet h.a := by
            intro huC
            have huCT : CT u := by simpa [phaseProj_of_mem_cyclicSet h.a huC] using hRT_proj u hRTu
            have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP0
            exact Nat.find_min hexP (by omega : 0 < Nat.find hexP)
              ⟨u, [], huCT, huC, rfl, rfl, fun _ _ h2 => by simp at h2, fun _ hi => by simp at hi⟩
          let s1 := P ++ List.replicate (transDepth h.a u) none
          have hs1_ex : IsExcursion h s1 c ((h.a^[transDepth h.a u]) u) := by
            refine ⟨by simp [s1, hP0], hcC, a_iter_transDepth_mem h.a u,
              by simp [s1, List.foldl_append, hPfold, hrep_none], ?_, ?_⟩
            · intro i hi1 hilt
              by_cases hlt : i < P.length
              · have htake : (stepsWord h s1).take i = (stepsWord h P).take i := by
                  rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                rw [htake]; exact hPinter i hi1 hlt
              · have htake : ((stepsWord h s1).take i).foldl f c = (h.a^[i - P.length]) u := by
                  have h1 : (stepsWord h s1).take i =
                      stepsWord h P ++ (stepsWord h (List.replicate (transDepth h.a u) none)).take (i - P.length) := by
                    simp [s1, List.take_append, List.take_of_length_le (by omega : P.length ≤ i)]
                  rw [h1, List.foldl_append, hPfold]
                  have h2 : (stepsWord h (List.replicate (transDepth h.a u) none)).take (i - P.length) =
                      stepsWord h (List.replicate (i - P.length) none) := by
                    rw [stepsWord_take, List.take_replicate,
                      Nat.min_eq_left (by simp only [s1, List.length_append, List.length_replicate] at hilt; omega)]
                  rw [h2, hrep_none]
                rw [htake]
                have hlt_td : i - P.length < transDepth h.a u := by
                  simp only [s1, List.length_append, List.length_replicate] at hilt; omega
                exact Nat.find_min (exists_mem_cyclicSet h.a u) hlt_td
            · intro i hi
              by_cases hlt : i < P.length
              · rw [List.getElem_append_left hlt]
                have htake : (stepsWord h s1).take i = (stepsWord h P).take i := by
                  rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                rw [htake]; exact hPeff i hlt
              · rw [List.getElem_append_right (by omega), List.getElem_replicate]; trivial
          have hs1_len : s1.length ≤ horizon h := by
            simp only [s1, List.length_append, List.length_replicate]
            have := transDepth_le_transHeight h.a u
            unfold horizon; omega
          have harc : hasArcHK h ((h.a^[stepsACount s1]) c) ((h.a^[transDepth h.a u]) u) :=
            ⟨a_iter_mem_cyclicSet h.a hcC _, a_iter_transDepth_mem h.a u, s1, c, _, 0, hs1_ex, hs1_len, rfl, rfl⟩
          -- Apply `pInv^[d(u)]` to both sides!
          have hiter_pInv : ∀ (r : ℕ) {p q : Fin n}, DigraphReach (hasArcHK h) p q →
              DigraphReach (hasArcHK h) (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
            intro r; induction r with
            | zero => intro p q hpq; exact hpq
            | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (ihr hpq)
          have h1 := hiter_pInv (transDepth h.a u) (Relation.ReflTransGen.single harc)
          have hs1_ac : stepsACount s1 = stepsACount P + transDepth h.a u := by
            dsimp only [s1]; unfold stepsACount; rw [List.countP_append]; exact congrArg _ (hrep_aCount _)
          rw [hs1_ac, Nat.add_comm, Function.iterate_add_apply,
            pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hcC _)] at h1
          exact h1
      -- (b) `DigraphReach (hasArcHK h) (a^[|P|_a] c) (phaseProj v)` via `s2 := P ++ [some idx] ++ a^{d(v)}`
      have hreach_v : DigraphReach (hasArcHK h) ((h.a^[stepsACount P]) c) (phaseProj h.a v) := by
        let s2 := P ++ [some idx] ++ List.replicate (transDepth h.a v) none
        have hu_notC_or_P0 : P = [] ∨ u ∉ cyclicSet h.a := by
          by_cases hP0 : P = []
          · left; exact hP0
          · right; intro huC
            have huCT : CT u := by simpa [phaseProj_of_mem_cyclicSet h.a huC] using hRT_proj u hRTu
            have hPpos : 0 < P.length := List.length_pos_of_ne_nil hP0
            exact Nat.find_min hexP (by omega : 0 < Nat.find hexP)
              ⟨u, [], huCT, huC, rfl, rfl, fun _ _ h2 => by simp at h2, fun _ hi => by simp at hi⟩
        have hs2_ex : IsExcursion h s2 c ((h.a^[transDepth h.a v]) v) := by
          refine ⟨by simp [s2], hcC, a_iter_transDepth_mem h.a v,
            by simp [s2, List.foldl_append, hPfold, stepToLetter, hfuv, hrep_none], ?_, ?_⟩
          · intro i hi1 hilt
            by_cases hlt : i < P.length
            · have htake : (stepsWord h s2).take i = (stepsWord h P).take i := by
                dsimp only [s2]; rw [List.append_assoc, stepsWord_append, List.take_append_of_le_length (by simp; omega)]
              rw [htake]; exact hPinter i hi1 hlt
            · by_cases heqP : i = P.length
              · subst heqP
                have htake : (stepsWord h s2).take P.length = stepsWord h P := by
                  simp [s2, List.append_assoc]
                rw [htake, hPfold]
                rcases hu_notC_or_P0 with rfl | hu_notC
                · simp at hi1
                · exact hu_notC
              · -- `i ≥ P.length + 1`: state is `a^[i - (P.length + 1)] v` with `i - (P.length + 1) < transDepth v`!
                have htake : ((stepsWord h s2).take i).foldl f c = (h.a^[i - (P.length + 1)]) v := by
                  have h1 : (stepsWord h s2).take i =
                      stepsWord h (P ++ [some idx]) ++
                        (stepsWord h (List.replicate (transDepth h.a v) none)).take (i - (P.length + 1)) := by
                    dsimp only [s2]
                    rw [stepsWord_append, List.take_append,
                      List.take_of_length_le (by simp; omega)]
                    simp
                  rw [h1, List.foldl_append]
                  have h2 : (stepsWord h (P ++ [some idx])).foldl f c = v := by
                    simp [List.foldl_append, hPfold, stepToLetter, hfuv]
                  rw [h2]
                  have h3 : (stepsWord h (List.replicate (transDepth h.a v) none)).take (i - (P.length + 1)) =
                      stepsWord h (List.replicate (i - (P.length + 1)) none) := by
                    rw [stepsWord_take, List.take_replicate,
                      Nat.min_eq_left (by simp only [s2, List.length_append, List.length_singleton, List.length_replicate] at hilt; omega)]
                  rw [h3, hrep_none]
                rw [htake]
                have hlt_td : i - (P.length + 1) < transDepth h.a v := by
                  simp only [s2, List.length_append, List.length_singleton, List.length_replicate] at hilt; omega
                exact Nat.find_min (exists_mem_cyclicSet h.a v) hlt_td
          · intro i hi
            by_cases hlt : i < P.length
            · have hget : s2[i] = P[i] := by
                simp only [s2, List.append_assoc]; rw [List.getElem_append_left hlt]
              rw [hget]
              have htake : (stepsWord h s2).take i = (stepsWord h P).take i := by
                dsimp only [s2]; rw [List.append_assoc, stepsWord_append, List.take_append_of_le_length (by simp; omega)]
              rw [htake]; exact hPeff i hlt
            · by_cases heqP : i = P.length
              · subst heqP
                have hget : s2[P.length]'(by simp [s2]) = some idx := by simp [s2]
                have htake : (stepsWord h s2).take P.length = stepsWord h P := by
                  simp [s2, List.append_assoc]
                rw [hget, htake, hPfold]
                exact ⟨hsimp, by rw [hfuv]; exact hvne⟩
              · have hget : s2[i] = none := by
                  simp only [s2]
                  rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                rw [hget]; trivial
        have hs2_len : s2.length ≤ horizon h := by
          simp only [s2, List.length_append, List.length_singleton, List.length_replicate]
          have := transDepth_le_transHeight h.a v
          unfold horizon; omega
        have harc : hasArcHK h ((h.a^[stepsACount s2]) c) ((h.a^[transDepth h.a v]) v) :=
          ⟨a_iter_mem_cyclicSet h.a hcC _, a_iter_transDepth_mem h.a v, s2, c, _, 0, hs2_ex, hs2_len, rfl, rfl⟩
        have hiter_pInv : ∀ (r : ℕ) {p q : Fin n}, DigraphReach (hasArcHK h) p q →
            DigraphReach (hasArcHK h) (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
          intro r; induction r with
          | zero => intro p q hpq; exact hpq
          | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (ihr hpq)
        have h1 := hiter_pInv (transDepth h.a v) (Relation.ReflTransGen.single harc)
        have hs2_ac : stepsACount s2 = stepsACount P + transDepth h.a v := by
          dsimp only [s2]; unfold stepsACount; rw [List.countP_append, List.countP_append]
          have h1 : ([some idx] : List (Option (Fin k))).countP (·.isNone) = 0 := rfl
          rw [h1, add_zero]
          exact congrArg _ (hrep_aCount _)
        rw [hs2_ac, Nat.add_comm, Function.iterate_add_apply,
          pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hcC _)] at h1
        exact h1
      have hacCT : CT ((h.a^[stepsACount P]) c) :=
        Relation.ReflTransGen.tail hcCT (Or.inl ⟨hcC, a_iter_mem_cyclicSet h.a hcC _, stepsACount P, rfl⟩)
      exact Relation.ReflTransGen.trans (hsymm _ _ hacCT hreach_u) hreach_v
    -- Now let `u → v` be ANY `H`-arc with `CT u`!
    intro u v huCT harcH
    obtain ⟨huC, hvC, steps, x0, y0, t, hex, rfl, rfl⟩ := harcH
    -- Since `CT (a^[t] (a^[k_a] x0))` and `SameCycle` connects `x0` to `a^[t] (a^[k_a] x0)`, we have `CT x0`!
    have hx0C : x0 ∈ cyclicSet h.a := hex.2.1
    have hy0C : y0 ∈ cyclicSet h.a := hex.2.2.1
    have hx0CT : CT x0 :=
      Relation.ReflTransGen.tail huCT
        (Or.inl (sameCycle_symm h.a ⟨hx0C, huC, t + stepsACount steps, by rw [Function.iterate_add_apply]⟩))
    -- By induction on `j ≤ steps.length`, `z_j := ((stepsWord h steps).take j).foldl f x0` is in `RT`
    -- and `DigraphReach (hasArcHK h) (a^[k_j] x0) (phaseProj z_j)`!
    have hind : ∀ j ≤ steps.length,
        RT (((stepsWord h steps).take j).foldl f x0) ∧
        DigraphReach (hasArcHK h) ((h.a^[stepsACount (steps.take j)]) x0)
          (phaseProj h.a (((stepsWord h steps).take j).foldl f x0)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [List.take_zero, List.foldl_nil, stepsACount, List.countP_nil,
          Function.iterate_zero, id_eq, phaseProj_of_mem_cyclicSet h.a hx0C]
        exact ⟨⟨x0, hx0CT, Relation.ReflTransGen.refl⟩, Relation.ReflTransGen.refl⟩
      | succ j ihj =>
        intro hj
        obtain ⟨hRT_j, hreach_j⟩ := ihj (by omega)
        have hj_lt : j < steps.length := by omega
        have htake_w : (stepsWord h steps).take (j + 1) =
            (stepsWord h steps).take j ++ [stepToLetter h steps[j]] := by
          rw [stepsWord_take, List.take_succ_eq_append_getElem hj_lt, stepsWord_append, stepsWord_take]
          rfl
        have htake_s : steps.take (j + 1) = steps.take j ++ [steps[j]] :=
          List.take_succ_eq_append_getElem hj_lt
        rw [htake_w, List.foldl_append, List.foldl_cons, List.foldl_nil, htake_s]
        have hcount : stepsACount (steps.take j ++ [steps[j]]) =
            stepsACount (steps.take j) + if steps[j].isNone then 1 else 0 := by
          unfold stepsACount; rw [List.countP_append, List.countP_singleton]
        rw [hcount]
        have heff_j := hex.2.2.2.2.2 j hj_lt
        cases hst : steps[j] with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte, stepToLetter, h.ha]
          rw [Function.iterate_succ_apply', phaseProj_a]
          refine ⟨?_, reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) hreach_j⟩
          obtain ⟨c, hcCT, hrc⟩ := hRT_j
          exact ⟨c, hcCT, Relation.ReflTransGen.tail hrc (Or.inl rfl)⟩
        | some idx =>
          rw [hst] at heff_j
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero, stepToLetter]
          refine ⟨?_, Relation.ReflTransGen.trans hreach_j (hmerge_equiv _ _ hRT_j ⟨idx, heff_j.1, rfl, heff_j.2⟩)⟩
          obtain ⟨c, hcCT, hrc⟩ := hRT_j
          exact ⟨c, hcCT, Relation.ReflTransGen.tail hrc (Or.inr ⟨idx, heff_j.1, rfl, heff_j.2⟩)⟩
    have hfinal := (hind steps.length le_rfl).2
    have htake_all : (stepsWord h steps).take steps.length = stepsWord h steps := by simp
    rw [htake_all, List.take_length, hex.2.2.2.1, phaseProj_of_mem_cyclicSet h.a hy0C] at hfinal
    -- Apply `a^[t]` to both sides!
    have hiter_a : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
        DigraphReach (hasArcHK h) ((h.a^[r]) p) ((h.a^[r]) q) := by
      intro r; induction r with
      | zero => intro p q hpq; exact hpq
      | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) (ihr hpq)
    exact hiter_a t hfinal
  -- Deduce `IsSinkSCC h (hasArcHK h) S ↔ IsSinkSCC h (hasArcH h) S`!
  constructor
  · -- `IsSinkSCC H_K S → IsSinkSCC H S`
    rintro ⟨hSne, hSC, hconn, hclosed⟩
    refine ⟨hSne, hSC, fun u hu v hv => Relation.ReflTransGen.mono (fun _ _ harc => hasArcHK_imp_hasArcH h harc) _ _ (hconn u hu v hv), ?_⟩
    -- Show every `u ∈ S` is in a coarse sink SCC of `G`!
    intro u hu v huv
    have huC : u ∈ cyclicSet h.a := hSC hu
    have hu_coarse_sink : ∀ y, CoarseReach h (hasArcHK h) u y → CoarseReach h (hasArcHK h) y u := by
      -- Because `S` is a sink SCC of `H_K`, every vertex `z` in the same cycle as any `w ∈ S`
      -- lies in `a^[r](S)` which is also a sink SCC of `H_K`!
      -- Specifically: if `CoarseReach h (hasArcHK h) u y`, then `y` is in the same cycle as some `w ∈ S`!
      have hsame_S : ∀ y, CoarseReach h (hasArcHK h) u y → ∃ w ∈ S, SameCycle h.a w y := by
        intro y huy
        induction huy with
        | refl => exact ⟨u, hu, sameCycle_refl h.a huC⟩
        | @tail b c _ hbc ih =>
          obtain ⟨w, hwS, hwb⟩ := ih
          rcases hbc with hsc | harc
          · exact ⟨w, hwS, sameCycle_trans h.a hwb hsc⟩
          · -- `b = a^[t] w` and `hasArcHK h b c`: pull back `harc` by `pInv^[t]` to get `hasArcHK h w (pInv^[t] c)`!
            obtain ⟨hwC, hbC, t, rfl⟩ := hwb
            have hiter_pInv : ∀ r {p q : Fin n}, hasArcHK h p q →
                hasArcHK h (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
              intro r; induction r with
              | zero => intro p q hpq; exact hpq
              | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hasArcHK_pInv h (ihr hpq)
            have harc' := hiter_pInv t harc
            rw [pInv_iter_a_iter h.a hwC t] at harc'
            have hc'_in_S : ((pInv h.a)^[t]) c ∈ S := hclosed w hwS _ harc'
            exact ⟨_, hc'_in_S, pInv_iter_mem_cyclicSet h.a harc.2.1 t, harc.2.1, t,
              a_iter_pInv_iter h.a harc.2.1 t⟩
      intro y huy
      obtain ⟨w, hwS, hwy⟩ := hsame_S y huy
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inl (sameCycle_symm h.a hwy)))
        (Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ (hconn w hwS u hu))
    have hreach_uv : DigraphReach (hasArcHK h) u v :=
      hcore u huC hu_coarse_sink u v Relation.ReflTransGen.refl huv
    -- Since `S` is closed under `hasArcHK h`, `u ∈ S` and `DigraphReach (hasArcHK h) u v` imply `v ∈ S`!
    clear huv
    induction hreach_uv with
    | refl => exact hu
    | tail _ hstep ih => exact hclosed _ ih _ hstep
  · -- `IsSinkSCC H S → IsSinkSCC H_K S`
    rintro ⟨hSne, hSC, hconn, hclosed⟩
    refine ⟨hSne, hSC, ?_, fun u hu v huv => hclosed u hu v (hasArcHK_imp_hasArcH h huv)⟩
    intro u hu v hv
    have huC : u ∈ cyclicSet h.a := hSC hu
    -- Show `u` is in a coarse sink SCC of `G` (same argument using `H`-invariance!)
    have hhasArcH_pInv : ∀ p q, hasArcH h p q → hasArcH h (pInv h.a p) (pInv h.a q) := by
      intro p q ⟨hpC, hqC, steps, x0, y0, t, hex, hp_eq, hq_eq⟩
      obtain ⟨d1, hd1_pos, _, hd1⟩ := exists_cycle_period h.a hpC
      obtain ⟨d2, hd2_pos, _, hd2⟩ := exists_cycle_period h.a hqC
      have hd12 : 1 ≤ d1 * d2 := by nlinarith
      have hiter_mul : ∀ {z : Fin n} {d : ℕ}, (h.a^[d]) z = z → ∀ m, (h.a^[d * m]) z = z := by
        intro z d hd m; induction m with
        | zero => rfl
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd, ih]
      have hp_inv : pInv h.a p = (h.a^[d1 * d2 - 1]) p := by
        apply a_injOn_cyclicSet h.a (pInv_mem_cyclicSet h.a hpC) (a_iter_mem_cyclicSet h.a hpC _)
        rw [a_pInv h.a hpC, ← Function.iterate_succ_apply' h.a, Nat.succ_eq_add_one, show d1 * d2 - 1 + 1 = d1 * d2 by omega]
        exact (hiter_mul hd1 d2).symm
      have hq_inv : pInv h.a q = (h.a^[d1 * d2 - 1]) q := by
        apply a_injOn_cyclicSet h.a (pInv_mem_cyclicSet h.a hqC) (a_iter_mem_cyclicSet h.a hqC _)
        rw [a_pInv h.a hqC, ← Function.iterate_succ_apply' h.a, Nat.succ_eq_add_one, show d1 * d2 - 1 + 1 = d1 * d2 by omega,
          Nat.mul_comm]
        exact (hiter_mul hd2 d1).symm
      rw [hp_inv, hq_inv]
      have hrec : ∀ r, hasArcH h ((h.a^[r]) p) ((h.a^[r]) q) := by
        intro r; induction r with
        | zero => exact ⟨hpC, hqC, steps, x0, y0, t, hex, hp_eq, hq_eq⟩
        | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hasArcH_a h ih
      exact hrec (d1 * d2 - 1)
    have hu_coarse_sink : ∀ y, CoarseReach h (hasArcHK h) u y → CoarseReach h (hasArcHK h) y u := by
      have hsame_S : ∀ y, CoarseReach h (hasArcH h) u y → ∃ w ∈ S, SameCycle h.a w y := by
        intro y huy
        induction huy with
        | refl => exact ⟨u, hu, sameCycle_refl h.a huC⟩
        | @tail b c _ hbc ih =>
          obtain ⟨w, hwS, hwb⟩ := ih
          rcases hbc with hsc | harc
          · exact ⟨w, hwS, sameCycle_trans h.a hwb hsc⟩
          · obtain ⟨hwC, hbC, t, rfl⟩ := hwb
            have hiter_pInv : ∀ r {p q : Fin n}, hasArcH h p q →
                hasArcH h (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
              intro r; induction r with
              | zero => intro p q hpq; exact hpq
              | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hhasArcH_pInv _ _ (ihr hpq)
            have harc' := hiter_pInv t harc
            rw [pInv_iter_a_iter h.a hwC t] at harc'
            have hc'_in_S : ((pInv h.a)^[t]) c ∈ S := hclosed w hwS _ harc'
            exact ⟨_, hc'_in_S, pInv_iter_mem_cyclicSet h.a harc.2.1 t, harc.2.1, t,
              a_iter_pInv_iter h.a harc.2.1 t⟩
      intro y huy
      obtain ⟨w, hwS, hwy⟩ := hsame_S y ((coarseReach_HK_iff_H h).mp huy)
      have hcrH : CoarseReach h (hasArcH h) y u :=
        Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (Or.inl (sameCycle_symm h.a hwy)))
          (Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ (hconn w hwS u hu))
      exact (coarseReach_HK_iff_H h).mpr hcrH
    -- Convert `DigraphReach (hasArcH h) u v` step by step to `DigraphReach (hasArcHK h) u v` using `hcore`!
    have hruv := hconn u hu v hv
    clear hv
    induction hruv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hrub hbc ih =>
      have hub_coarse : CoarseReach h (hasArcHK h) u b :=
        Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ ih
      exact Relation.ReflTransGen.trans ih (hcore u huC hu_coarse_sink b c hub_coarse hbc)

end ExcursionTheory

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions
