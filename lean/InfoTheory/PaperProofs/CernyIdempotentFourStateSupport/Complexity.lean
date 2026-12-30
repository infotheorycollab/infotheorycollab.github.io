import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm

/-!
# Sharp Complexity Dichotomy Gadgets (Theorem 2)

Formalizes Theorem 2 (`thm:complexity`) of the paper:
1. Polynomial-size Set Cover reduction to deciding `L_r(A) ≤ n - r + 1` in the
   one-permutation + simple-idempotent class, where `a` is a fixed-point-free involution
   and `rt(A) ≤ n + 1`.
2. General polynomial NP witness length bound (`≤ n - 1`) for specified-subset
   synchronization using simple idempotents alone, plus the polynomial-size Set Cover
   reduction to a height-2 acyclic simple-idempotent merge digraph fixing an absorbing state.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Complexity

open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm

/-- A Set Cover instance `(U, F)` with `|U| = m ≥ 1`, `|F| = t ≥ 1`, where every element
    of `U` is covered by at least one set in `F`. -/
structure SetCoverInstance where
  m : ℕ
  t : ℕ
  hm : 1 ≤ m
  ht : 1 ≤ t
  sets : Fin t → Finset (Fin m)
  hcov : ∀ i : Fin m, ∃ j : Fin t, i ∈ sets j

/-- Existence of a set cover of size at most `k`. -/
def HasSetCover (inst : SetCoverInstance) (k : ℕ) : Prop :=
  ∃ J : Finset (Fin inst.t), J.card ≤ k ∧ ∀ i : Fin inst.m, ∃ j ∈ J, i ∈ inst.sets j

/-! ### Part 1: Involution + Simple-Idempotent Gadget (Theorem 2(1)) -/

section InvolutionGadget

variable (inst : SetCoverInstance)

/-- Half the state count: `m` element states `s_i`, `1` sink `q_0`, and `t` set states `q_{j+1}`. -/
def invHalf : ℕ := inst.m + inst.t + 1

/-- Total state count `n = 2 * (m + t + 1)`. -/
def invN : ℕ := 2 * invHalf inst

/-- Alphabet size `1 + m * t + (t + 1)` (polynomial in `m + t`). -/
def invK : ℕ := 1 + inst.m * inst.t + (inst.t + 1)

/-- State constructors for the involution gadget. -/
def stS (i : Fin inst.m) : Fin (invN inst) := ⟨i.1, by unfold invN invHalf; omega⟩
def stQ0 : Fin (invN inst) := ⟨inst.m, by unfold invN invHalf; omega⟩
def stQ (j : Fin inst.t) : Fin (invN inst) := ⟨inst.m + 1 + j.1, by unfold invN invHalf; omega⟩
def stTwin (x : Fin (invN inst)) : Fin (invN inst) :=
  ⟨if x.1 < invHalf inst then x.1 + invHalf inst else x.1 - invHalf inst, by
    unfold invN; split_ifs <;> omega⟩

@[simp] lemma stS_val (i : Fin inst.m) : (stS inst i).1 = i.1 := rfl
@[simp] lemma stQ0_val : (stQ0 inst).1 = inst.m := rfl
@[simp] lemma stQ_val (j : Fin inst.t) : (stQ inst j).1 = inst.m + 1 + j.1 := rfl

@[simp] lemma stTwin_stS_val (i : Fin inst.m) :
    (stTwin inst (stS inst i)).1 = i.1 + invHalf inst := by
  have := i.2; dsimp only [stTwin, stS]; unfold invHalf; split_ifs <;> omega

@[simp] lemma stTwin_stQ0_val :
    (stTwin inst (stQ0 inst)).1 = inst.m + invHalf inst := by
  dsimp only [stTwin, stQ0]; unfold invHalf; split_ifs <;> omega

@[simp] lemma stTwin_stQ_val (j : Fin inst.t) :
    (stTwin inst (stQ inst j)).1 = inst.m + 1 + j.1 + invHalf inst := by
  have := j.2; dsimp only [stTwin, stQ]; unfold invHalf; split_ifs <;> omega

/-- The fixed-point-free involution swapping unprimed and primed twins. -/
def invPerm : Equiv.Perm (Fin (invN inst)) where
  toFun := stTwin inst
  invFun := stTwin inst
  left_inv x := by
    ext; simp only [stTwin]; unfold invN at *; split_ifs <;> omega
  right_inv x := by
    ext; simp only [stTwin]; unfold invN at *; split_ifs <;> omega

lemma invPerm_fpf (x : Fin (invN inst)) : invPerm inst x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [invPerm, Equiv.coe_fn_mk, stTwin] at hv
  have hh : 1 ≤ invHalf inst := by unfold invHalf; omega
  split_ifs at hv <;> omega

lemma invPerm_invol (x : Fin (invN inst)) : invPerm inst (invPerm inst x) = x :=
  (invPerm inst).left_inv x

/-- Transition function of the involution gadget:
    - letter `0` is `invPerm inst`
    - letters `1 .. m*t`: for `(i, j)` with `i ∈ sets j`, `e_{s'_i → q_{j+1}}` (else `e_{q'_0 → q_0}`)
    - letters `1 + m*t .. m*t + t + 1`: `e_{q'_j → q_0}` for `0 ≤ j ≤ t`. -/
def invAut : Fin (invN inst) → Fin (invK inst) → Fin (invN inst) := fun s x =>
  if x.1 = 0 then invPerm inst s
  else if hx : x.1 < 1 + inst.m * inst.t then
    let idx := x.1 - 1
    let i : Fin inst.m := ⟨idx / inst.t, Nat.div_lt_of_lt_mul (by
      have hmt : 1 ≤ inst.m * inst.t := Nat.mul_pos inst.hm inst.ht
      dsimp only [idx]; rw [mul_comm]; omega)⟩
    let j : Fin inst.t := ⟨idx % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    if i ∈ inst.sets j then
      simpleIdemp (stTwin inst (stS inst i)) (stQ inst j) s
    else
      simpleIdemp (stTwin inst (stQ0 inst)) (stQ0 inst) s
  else
    let j := x.1 - (1 + inst.m * inst.t)
    let qj : Fin (invN inst) := ⟨inst.m + j, by unfold invN invHalf invK at *; omega⟩
    simpleIdemp (stTwin inst qj) (stQ0 inst) s

lemma simpleIdemp_isSimple {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    IsSimpleIdempotent (simpleIdemp u v) :=
  ⟨u, v, huv, by simp [simpleIdemp], fun z hz => by simp [simpleIdemp, hz]⟩

def invAut_onePerm : OnePermSimpleIdemp (invAut inst) where
  a := invPerm inst
  aIdx := ⟨0, by unfold invK; omega⟩
  ha s := by simp [invAut]
  hletters x := by
    by_cases hx0 : x.1 = 0
    · left; intro s; simp [invAut, hx0]
    · right
      unfold invAut
      simp only [hx0, ↓reduceIte]
      split_ifs with h1 h2
      · apply simpleIdemp_isSimple
        intro heq
        have hv := congrArg Fin.val heq
        have hi : (x.1 - 1) / inst.t < inst.m :=
          Nat.div_lt_of_lt_mul (by
            have hmt : 1 ≤ inst.m * inst.t := Nat.mul_pos inst.hm inst.ht
            rw [mul_comm]; omega)
        have hj : (x.1 - 1) % inst.t < inst.t := Nat.mod_lt _ (by have := inst.ht; omega)
        rw [stTwin_stS_val, stQ_val] at hv
        unfold invHalf at hv; omega
      · apply simpleIdemp_isSimple
        exact invPerm_fpf inst (stQ0 inst)
      · apply simpleIdemp_isSimple
        intro heq
        have hv := congrArg Fin.val heq
        simp only [stTwin, stQ0] at hv
        unfold invHalf at hv
        have hxj : x.1 < 1 + inst.m * inst.t + (inst.t + 1) := x.2
        split_ifs at hv <;> omega

/-- Exact characterization of the single-step merge relation `mergeStepMat (invAut inst)`:
    every non-reflexive edge goes from a primed state (`≥ invHalf`) to an unprimed state (`< invHalf`). -/
lemma invAut_mergeStep_iff (x y : Fin (invN inst)) :
    mergeStepMat (invAut inst) x y = true ↔
      x = y ∨
      (∃ i : Fin inst.m, ∃ j : Fin inst.t, i ∈ inst.sets j ∧
        x = stTwin inst (stS inst i) ∧ y = stQ inst j) ∨
      (∃ r : Fin (inst.t + 1), x = stTwin inst ⟨inst.m + r.1, by have := r.2; unfold invN invHalf; omega⟩ ∧
        y = stQ0 inst) := by
  simp only [mergeStepMat, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨idx, hsimp, hfx⟩)
    · left; rfl
    · by_cases hx0 : idx.1 = 0
      · exfalso
        have : (fun s => invAut inst s idx) = invPerm inst := funext fun s => by simp [invAut, hx0]
        rw [this] at hsimp
        exact simpleIdemp_not_bijective hsimp (invPerm inst).bijective
      · unfold invAut at hfx
        simp only [hx0, ↓reduceIte] at hfx
        split_ifs at hfx with h1 h2
        · -- `simpleIdemp (stTwin (stS i)) (stQ j) x = y`
          unfold simpleIdemp at hfx
          split_ifs at hfx with hxu
          · right; left
            set q := idx.1 - 1
            refine ⟨⟨q / inst.t, _⟩, ⟨q % inst.t, _⟩, h2, hxu, hfx.symm⟩
          · left; exact hfx
        · unfold simpleIdemp at hfx
          split_ifs at hfx with hxu
          · right; right; exact ⟨⟨0, by omega⟩, hxu, hfx.symm⟩
          · left; exact hfx
        · unfold simpleIdemp at hfx
          split_ifs at hfx with hxu
          · right; right
            refine ⟨⟨idx.1 - (1 + inst.m * inst.t), by have := idx.2; unfold invK at this; omega⟩,
              hxu, hfx.symm⟩
          · left; exact hfx
  · rintro (rfl | ⟨i, j, hij, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
    · left; rfl
    · right
      let idxVal := 1 + (i.1 * inst.t + j.1)
      have hidx_lt : idxVal < 1 + inst.m * inst.t := by
        have hi : i.1 + 1 ≤ inst.m := i.2
        have hj : j.1 < inst.t := j.2
        have : i.1 * inst.t + j.1 < (i.1 + 1) * inst.t := by rw [add_mul, one_mul]; omega
        have : (i.1 + 1) * inst.t ≤ inst.m * inst.t := Nat.mul_le_mul_right inst.t hi
        omega
      let idx : Fin (invK inst) := ⟨idxVal, by unfold invK; omega⟩
      have hdiv : (idxVal - 1) / inst.t = i.1 := by
        have h1 : idxVal - 1 = i.1 * inst.t + j.1 := by omega
        rw [h1, mul_comm, Nat.mul_add_div (by have := inst.ht; omega), Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (idxVal - 1) % inst.t = j.1 := by
        have h1 : idxVal - 1 = i.1 * inst.t + j.1 := by omega
        rw [h1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hfun : ∀ s, invAut inst s idx = simpleIdemp (stTwin inst (stS inst i)) (stQ inst j) s := by
        intro s
        unfold invAut
        have hne0 : idx.1 ≠ 0 := by simp [idx, idxVal]
        have hidx_lt' : idx.1 < 1 + inst.m * inst.t := hidx_lt
        simp only [hne0, ↓reduceIte, hidx_lt', ↓reduceDIte]
        have hiEq : (⟨(idx.1 - 1) / inst.t, Nat.div_lt_of_lt_mul (by
            have hmt : 1 ≤ inst.m * inst.t := Nat.mul_pos inst.hm inst.ht
            have : idx.1 < 1 + inst.m * inst.t := hidx_lt
            rw [mul_comm]; omega)⟩ : Fin inst.m) = i := Fin.ext hdiv
        have hjEq : (⟨(idx.1 - 1) % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩ : Fin inst.t) = j := Fin.ext hmod
        simp only [hiEq, hjEq, hij, ↓reduceIte]
      refine ⟨idx, ?_, by rw [hfun]; simp [simpleIdemp]⟩
      have hEq : (fun s => invAut inst s idx) = simpleIdemp (stTwin inst (stS inst i)) (stQ inst j) :=
        funext hfun
      rw [hEq]
      apply simpleIdemp_isSimple
      intro heq
      have hv := congrArg Fin.val heq
      have := i.2; have := j.2
      simp only [stTwin_stS_val, stQ_val] at hv; unfold invHalf at hv; omega
    · right
      let idxVal := 1 + inst.m * inst.t + r.1
      let idx : Fin (invK inst) := ⟨idxVal, by have := r.2; unfold invK; omega⟩
      have hfun : ∀ s, invAut inst s idx =
          simpleIdemp (stTwin inst ⟨inst.m + r.1, by have := r.2; unfold invN invHalf; omega⟩) (stQ0 inst) s := by
        intro s
        unfold invAut
        have hne0 : idx.1 ≠ 0 := by simp [idx, idxVal]
        have hnotlt : ¬ (idx.1 < 1 + inst.m * inst.t) := by simp [idx, idxVal]
        simp only [hne0, ↓reduceIte, hnotlt, ↓reduceDIte]
        have hrEq : idx.1 - (1 + inst.m * inst.t) = r.1 := by simp [idx, idxVal]
        simp only [hrEq]
      refine ⟨idx, ?_, by rw [hfun]; simp [simpleIdemp]⟩
      have hEq : (fun s => invAut inst s idx) =
          simpleIdemp (stTwin inst ⟨inst.m + r.1, by have := r.2; unfold invN invHalf; omega⟩) (stQ0 inst) :=
        funext hfun
      rw [hEq]
      apply simpleIdemp_isSimple
      intro heq
      have hv := congrArg Fin.val heq
      have := r.2
      simp only [stTwin, stQ0] at hv; unfold invHalf at hv; split_ifs at hv <;> omega

/-- Because every non-reflexive merge edge goes from a primed state (`≥ invHalf`) to an
    unprimed state (`< invHalf`), `B = mergeClosureMat` equals `mergeStepMat`! -/
lemma invAut_mergeClosure_eq_step :
    mergeClosureMat (invAut inst) = mergeStepMat (invAut inst) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [mergeClosureMat_iff_reachable]
  constructor
  · rintro ⟨d, hd⟩
    induction d generalizing x with
    | zero => rw [bmPow_zero, bmId_apply] at hd; rw [hd]; exact mergeStepMat_refl _ _
    | succ d ih =>
      rw [bmPow_succ', bmMul_apply] at hd
      obtain ⟨z, hxz, hzy⟩ := hd
      have hzy' := ih z hzy
      rw [invAut_mergeStep_iff] at hxz hzy' ⊢
      rcases hxz with rfl | hxz_edge
      · exact hzy'
      · -- `z` is unprimed (`z.1 < invHalf`), so `z` has no non-reflexive outgoing edge in `mergeStepMat`!
        have hz_lt : z.1 < invHalf inst := by
          rcases hxz_edge with ⟨_, j, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · have := j.2; simp only [stQ]; unfold invHalf; omega
          · simp only [stQ0]; unfold invHalf; omega
        rcases hzy' with rfl | hzy_edge
        · exact Or.inr hxz_edge
        · exfalso
          have hz_ge : invHalf inst ≤ z.1 := by
            rcases hzy_edge with ⟨i, _, _, rfl, _⟩ | ⟨r, rfl, _⟩
            · simp only [stTwin_stS_val]; omega
            · have := r.2; simp only [stTwin]; unfold invHalf; split_ifs <;> omega
          omega
  · intro h; exact ⟨1, by rwa [bmPow_one]⟩

/-- Direct evaluation of `(B * P * B)_{x, y}`:
    - `s_i` reaches `{s'_i} ∪ {q_j : i ∈ F_j}`
    - every other state reaches `q_0`! -/
lemma invAut_BPB_q0 {x : Fin (invN inst)} (hx : ¬ ∃ i : Fin inst.m, x = stS inst i) :
    bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst)) x (stQ0 inst) = true := by
  rw [bmMul_apply, prodMat]
  -- Case split on whether `x` is unprimed `q_r` (`m ≤ x.1 < half`), primed `s'_i` (`half ≤ x.1 < half + m`), or primed `q'_r`
  by_cases hx_lt : x.1 < invHalf inst
  · -- `x` is unprimed and not `s_i`, so `x = q_r` for some `r < t + 1`
    have hxm : inst.m ≤ x.1 := by
      by_contra hlt
      exact hx ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩
    set r := x.1 - inst.m
    have hr : r < inst.t + 1 := by unfold invHalf at hx_lt; omega
    have hxEq : x = ⟨inst.m + r, by unfold invN invHalf; omega⟩ := by ext; simp [r]; omega
    refine ⟨stTwin inst x, ?_, ?_⟩
    · rw [bmMul_apply]; exact ⟨x, mergeClosureMat_refl _ x, by simp [permMat, invPerm]⟩
    · rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
      right; right; exact ⟨⟨r, hr⟩, by rw [hxEq], rfl⟩
  · -- `x` is primed: `invHalf ≤ x.1`
    set u := x.1 - invHalf inst
    have hu : u < invHalf inst := by have := x.2; unfold invN at *; omega
    by_cases hum : u < inst.m
    · -- `x = s'_i` for `i = ⟨u, hum⟩`; pick any `j` with `i ∈ sets j` (by `inst.hcov`)
      let i : Fin inst.m := ⟨u, hum⟩
      obtain ⟨j, hij⟩ := inst.hcov i
      have hxEq : x = stTwin inst (stS inst i) := by
        have := x.2; ext; simp only [stTwin_stS_val, i, u]; omega
      -- `s'_i --B--> q_{j+1} --P--> q'_{j+1} --B--> q_0`
      refine ⟨stTwin inst (stQ inst j), ?_, ?_⟩
      · rw [bmMul_apply]
        refine ⟨stQ inst j, ?_, by simp [permMat, invPerm]⟩
        rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; left; exact ⟨i, j, hij, hxEq, rfl⟩
      · rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; right
        refine ⟨⟨1 + j.1, by omega⟩, ?_, rfl⟩
        congr 1; ext; simp [stQ]; omega
    · -- `x = q'_r` for `r = u - m < t + 1`: `q'_r --B--> q_0 --P--> q'_0 --B--> q_0`
      set r := u - inst.m
      have hr : r < inst.t + 1 := by unfold invHalf at hu; omega
      have hxEq : x = stTwin inst ⟨inst.m + r, by unfold invN invHalf; omega⟩ := by
        have := x.2; ext
        show x.1 = if inst.m + r < invHalf inst then inst.m + r + invHalf inst else inst.m + r - invHalf inst
        have hlt : inst.m + r < invHalf inst := by unfold invHalf; omega
        rw [if_pos hlt]; omega
      refine ⟨stTwin inst (stQ0 inst), ?_, ?_⟩
      · rw [bmMul_apply]
        refine ⟨stQ0 inst, ?_, by simp [permMat, invPerm]⟩
        rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; right; exact ⟨⟨r, hr⟩, hxEq, rfl⟩
      · rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; right; exact ⟨⟨0, by omega⟩, rfl, rfl⟩

lemma invAut_BPB_s_iff (i : Fin inst.m) (y : Fin (invN inst)) :
    bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst)) (stS inst i) y = true ↔
      y = stTwin inst (stS inst i) ∨ ∃ j : Fin inst.t, i ∈ inst.sets j ∧ y = stQ inst j := by
  rw [bmMul_apply, prodMat]
  constructor
  · rintro ⟨w, hDw, hwy⟩
    rw [bmMul_apply] at hDw
    obtain ⟨z, hsz, hzw⟩ := hDw
    rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff] at hsz
    -- `stS inst i` is unprimed, so `z = stS inst i`
    have hz : z = stS inst i := by
      rcases hsz with rfl | ⟨i', _, _, hEq, _⟩ | ⟨r, hEq, _⟩
      · rfl
      · exfalso; have hv := congrArg Fin.val hEq; have := i.2
        simp only [stS_val, stTwin_stS_val] at hv; unfold invHalf at hv; omega
      · exfalso; have hv := congrArg Fin.val hEq; have := i.2; have := r.2
        simp only [stS_val, stTwin] at hv; unfold invHalf at hv; split_ifs at hv <;> omega
    subst hz
    have hwEq : w = stTwin inst (stS inst i) := by
      have : invPerm inst (stS inst i) = w := by simpa [permMat] using hzw
      exact this.symm
    rw [hwEq] at hwy
    rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff] at hwy
    rcases hwy with rfl | ⟨i', j, hij', hEq, rfl⟩ | ⟨r, hEq, rfl⟩
    · left; rfl
    · right
      have hiEq : i' = i := by
        have := (invPerm inst).injective hEq
        ext; simpa [stS] using (congrArg Fin.val this).symm
      subst hiEq; exact ⟨j, hij', rfl⟩
    · exfalso
      have := (invPerm inst).injective hEq
      have hv := congrArg Fin.val this
      have := i.2
      simp only [stS] at hv; omega
  · rintro (rfl | ⟨j, hij, rfl⟩)
    · refine ⟨stTwin inst (stS inst i), ?_, mergeClosureMat_refl _ _⟩
      rw [bmMul_apply]
      exact ⟨stS inst i, mergeClosureMat_refl _ _, by simp [permMat, invPerm]⟩
    · refine ⟨stTwin inst (stS inst i), ?_, ?_⟩
      · rw [bmMul_apply]
        exact ⟨stS inst i, mergeClosureMat_refl _ _, by simp [permMat, invPerm]⟩
      · rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; left; exact ⟨i, j, hij, rfl, rfl⟩

lemma invAut_BPB_q0_row (y : Fin (invN inst)) :
    bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst)) (stQ0 inst) y = true ↔
      y = stTwin inst (stQ0 inst) ∨ y = stQ0 inst := by
  rw [bmMul_apply, prodMat]
  constructor
  · rintro ⟨w, hDw, hwy⟩
    rw [bmMul_apply] at hDw
    obtain ⟨z, hqz, hzw⟩ := hDw
    rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff] at hqz
    have hz : z = stQ0 inst := by
      rcases hqz with rfl | ⟨i', _, _, hEq, _⟩ | ⟨r, hEq, _⟩
      · rfl
      · exfalso; have hv := congrArg Fin.val hEq
        simp only [stQ0_val, stTwin_stS_val] at hv; unfold invHalf at hv; omega
      · exfalso; have hv := congrArg Fin.val hEq; have := r.2
        simp only [stQ0_val, stTwin] at hv; unfold invHalf at hv; split_ifs at hv <;> omega
    subst hz
    have hwEq : w = stTwin inst (stQ0 inst) := by
      have : invPerm inst (stQ0 inst) = w := by simpa [permMat] using hzw
      exact this.symm
    rw [hwEq] at hwy
    rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff] at hwy
    rcases hwy with rfl | ⟨i', j, _, hEq, _⟩ | ⟨_, _, rfl⟩
    · left; rfl
    · exfalso
      have := (invPerm inst).injective hEq
      have hv := congrArg Fin.val this
      have := i'.2
      simp only [stQ0, stS] at hv; omega
    · right; rfl
  · rintro (rfl | rfl)
    · refine ⟨stTwin inst (stQ0 inst), ?_, mergeClosureMat_refl _ _⟩
      rw [bmMul_apply]
      exact ⟨stQ0 inst, mergeClosureMat_refl _ _, by simp [permMat, invPerm]⟩
    · refine ⟨stTwin inst (stQ0 inst), ?_, ?_⟩
      · rw [bmMul_apply]
        exact ⟨stQ0 inst, mergeClosureMat_refl _ _, by simp [permMat, invPerm]⟩
      · rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
        right; right; exact ⟨⟨0, by omega⟩, rfl, rfl⟩

/-- **Theorem 2(1), upper bound on reset threshold:** `rt(invAut inst) ≤ n + 1`. -/
theorem invAut_rt_le_add_one :
    ∃ w : List (Fin (invK inst)), IsResetSequence (invAut inst) w ∧ w.length ≤ invN inst + 1 := by
  -- Column `stTwin (stQ0)` of `D^3` is all-ones!
  have hD3 : ∀ x : Fin (invN inst),
      bmPow (prodMat (invAut inst) (invPerm inst)) 3 x (stTwin inst (stQ0 inst)) = true := by
    intro x
    rw [show (3 : ℕ) = 2 + 1 by rfl, bmPow_succ, bmMul_apply]
    -- Show `(D^2)_{x, y} = true` for some `y` with `D y (stTwin q0) = true`
    -- Since `D^2 = (D * B) * P` and `D = B * P`, `(D^3)_{x, q'_0} = true` iff `∃ z, (D * B)_{x, z} = true ∧ (P * B * P)_{z, q'_0} = true`
    -- Easier: `D^3 = (D * B) * (P * B * P)`: from any `x`, `D * B` reaches `q_0` (if `x ≠ s_i`) or `q_j` (if `x = s_i`);
    -- then `P` sends `q_0 ↦ q'_0` or `q_j ↦ q'_j`, then `B` sends `q'_r ↦ q_0`, then `P` sends `q_0 ↦ q'_0`!
    have hstep : ∃ r : Fin (inst.t + 1),
        bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst)) x
          ⟨inst.m + r.1, by have := r.2; unfold invN invHalf; omega⟩ = true := by
      by_cases hx : ∃ i : Fin inst.m, x = stS inst i
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, hij⟩ := inst.hcov i
        refine ⟨⟨1 + j.1, by omega⟩, ?_⟩
        have hEq : (⟨inst.m + (1 + j.1), by have := j.2; unfold invN invHalf; omega⟩ : Fin (invN inst)) = stQ inst j := by
          ext; simp [stQ]; omega
        rw [hEq, invAut_BPB_s_iff]
        right; exact ⟨j, hij, rfl⟩
      · exact ⟨⟨0, by omega⟩, invAut_BPB_q0 inst hx⟩
    obtain ⟨r, hxr⟩ := hstep
    rw [bmMul_apply] at hxr
    obtain ⟨w, hDw, hwr⟩ := hxr
    set qr : Fin (invN inst) := ⟨inst.m + r.1, by have := r.2; unfold invN invHalf; omega⟩
    refine ⟨stTwin inst qr, ?_, ?_⟩
    · rw [bmPow_succ, bmPow_one, bmMul_apply]
      refine ⟨w, hDw, ?_⟩
      rw [prodMat, bmMul_apply]
      exact ⟨qr, hwr, by simp [permMat, invPerm]⟩
    · rw [prodMat, bmMul_apply]
      refine ⟨stQ0 inst, ?_, by simp [permMat, invPerm]⟩
      rw [invAut_mergeClosure_eq_step, invAut_mergeStep_iff]
      right; right; exact ⟨r, rfl, rfl⟩
  have hcov : RowCoveredBy (bmPow (prodMat (invAut inst) (invPerm inst)) 3) {stTwin inst (stQ0 inst)} :=
    fun u => ⟨stTwin inst (stQ0 inst), Finset.mem_singleton_self _, hD3 u⟩
  obtain ⟨w, hcard, hlen⟩ := one_perm_upper_bound (invAut_onePerm inst) (by omega) hcov
  rw [Finset.card_singleton] at hcard hlen
  refine ⟨w, (isReset_iff_card_le_one _).mpr hcard, ?_⟩
  have hn : 2 ≤ invN inst := by unfold invN invHalf; omega
  omega

/-- **Theorem 2(1), exact Set Cover equivalence:**
    `L_{k+1}(invAut inst) ≤ n - (k + 1) + 1` if and only if `HasSetCover inst k`. -/
theorem invAut_iff_set_cover (k : ℕ) (hk : k ≤ inst.t) :
    (∃ w : List (Fin (invK inst)),
        (imgSet (invAut inst) w).card ≤ k + 1 ∧ w.length ≤ invN inst - (k + 1) + 1) ↔
      HasSetCover inst k := by
  classical
  have hk_lt_n : k + 1 ≤ invN inst := by unfold invN invHalf; omega
  constructor
  · rintro ⟨w, hcard, hlen⟩
    obtain ⟨T, Y, hYcard, hcov, hTlen⟩ := one_perm_lower_bound (invAut_onePerm inst) hcard
    have hT_le : T ≤ 1 := by omega
    -- Lift `RowCoveredBy (D^(T+1)) Y` to `RowCoveredBy (D^2) Y'` with `|Y'| ≤ k + 1`
    have hD2_cov : ∃ Y2 : Finset (Fin (invN inst)), Y2.card ≤ k + 1 ∧
        RowCoveredBy (bmPow (prodMat (invAut inst) (invPerm inst)) 2) Y2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with rfl | rfl
      · -- `T = 0`: `Y` covers `D^1`, so `Y.image a` covers `D^2` (since `B ≥ I`)
        refine ⟨Y.image (invPerm inst), Finset.card_image_le.trans hYcard, fun x => ?_⟩
        obtain ⟨y, hy, hxy⟩ := hcov x
        refine ⟨invPerm inst y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
        rw [bmPow_succ, bmPow_one, bmMul_apply]
        rw [zero_add, bmPow_one] at hxy
        refine ⟨y, hxy, ?_⟩
        rw [prodMat, bmMul_apply]
        exact ⟨y, mergeClosureMat_refl _ y, by simp [permMat]⟩
      · exact ⟨Y, hYcard, hcov⟩
    obtain ⟨Y2, hY2card, hY2cov⟩ := hD2_cov
    -- Pull back by `a⁻¹` to get `Z := Y2.image a.symm` covering `D * B = B * P * B`
    let Z := Y2.image (invPerm inst).symm
    have hZcard : Z.card ≤ k + 1 := Finset.card_image_le.trans hY2card
    have hZcov : RowCoveredBy (bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst))) Z := by
      intro x
      obtain ⟨y, hyY2, hxy⟩ := hY2cov x
      rw [bmPow_succ, bmPow_one, bmMul_apply] at hxy
      obtain ⟨w, hxw, hwy⟩ := hxy
      rw [prodMat, bmMul_apply] at hwy
      obtain ⟨z, hwz, hzy⟩ := hwy
      simp only [permMat, decide_eq_true_eq] at hzy
      refine ⟨z, Finset.mem_image.mpr ⟨y, hyY2, by rw [← hzy, Equiv.symm_apply_apply]⟩, ?_⟩
      rw [bmMul_apply]
      exact ⟨w, hxw, hwz⟩
    -- Row `q_0` forces `Z` to contain `q_0` or `q'_0`
    obtain ⟨z0, hz0Z, hq0z0⟩ := hZcov (stQ0 inst)
    rw [invAut_BPB_q0_row] at hq0z0
    -- Every `s_i` is covered by some `z ∈ Z`, which must be `s'_i` or `q_j` (`i ∈ F_j`).
    -- Map each `z ∈ Z \ {z0}` to a set index `j : Fin t`:
    -- if `z = stQ j` → `j`; if `z = stTwin (stS i)` → arbitrary `j` with `i ∈ sets j`; else `0`.
    let pickJ : Fin (invN inst) → Fin inst.t := fun z =>
      if hz1 : inst.m + 1 ≤ z.1 ∧ z.1 < inst.m + 1 + inst.t then
        ⟨z.1 - (inst.m + 1), by omega⟩
      else if hz2 : invHalf inst ≤ z.1 ∧ z.1 < invHalf inst + inst.m then
        Classical.choose (inst.hcov ⟨z.1 - invHalf inst, by omega⟩)
      else ⟨0, by have := inst.ht; omega⟩
    let J : Finset (Fin inst.t) := (Z.erase z0).image pickJ
    refine ⟨J, ?_, ?_⟩
    · calc J.card ≤ (Z.erase z0).card := Finset.card_image_le
        _ = Z.card - 1 := Finset.card_erase_of_mem hz0Z
        _ ≤ k := by omega
    · intro i
      obtain ⟨z, hzZ, hiz⟩ := hZcov (stS inst i)
      rw [invAut_BPB_s_iff] at hiz
      -- Note `z ≠ z0` because `z0 ∈ {q'_0, q_0}` while `z ∈ {s'_i} ∪ {q_{j+1}}`!
      have hzne : z ≠ z0 := by
        intro hEq; subst hEq
        rcases hq0z0 with rfl | rfl <;> rcases hiz with h1 | ⟨j, _, h1⟩
        · have hv := congrArg Fin.val h1; have := i.2
          simp only [stTwin_stQ0_val, stTwin_stS_val] at hv; omega
        · have hv := congrArg Fin.val h1; have := j.2
          simp only [stTwin_stQ0_val, stQ_val] at hv; unfold invHalf at hv; omega
        · have hv := congrArg Fin.val h1
          simp only [stQ0_val, stTwin_stS_val] at hv; unfold invHalf at hv; omega
        · have hv := congrArg Fin.val h1; simp only [stQ0_val, stQ_val] at hv; omega
      have hz_er : z ∈ Z.erase z0 := Finset.mem_erase.mpr ⟨hzne, hzZ⟩
      refine ⟨pickJ z, Finset.mem_image.mpr ⟨z, hz_er, rfl⟩, ?_⟩
      rcases hiz with rfl | ⟨j, hij, rfl⟩
      · have hcond1 : ¬ (inst.m + 1 ≤ (stTwin inst (stS inst i)).1 ∧
            (stTwin inst (stS inst i)).1 < inst.m + 1 + inst.t) := by
          simp only [stTwin_stS_val]; unfold invHalf; omega
        have hcond2 : invHalf inst ≤ (stTwin inst (stS inst i)).1 ∧
            (stTwin inst (stS inst i)).1 < invHalf inst + inst.m := by
          have := i.2; simp only [stTwin_stS_val]; omega
        dsimp only [pickJ]
        rw [dif_neg hcond1, dif_pos hcond2]
        convert Classical.choose_spec (inst.hcov i)
        all_goals (simp only [stTwin_stS_val]; omega)
      · have hcond1 : inst.m + 1 ≤ (stQ inst j).1 ∧ (stQ inst j).1 < inst.m + 1 + inst.t := by
          have := j.2; simp only [stQ_val]; omega
        simp only [pickJ, hcond1, ↓reduceDIte]
        have hjEq : (⟨(stQ inst j).1 - (inst.m + 1), by omega⟩ : Fin inst.t) = j := by
          ext; simp only [stQ_val]; omega
        convert hij
        exact hjEq
  · -- Converse: given a set cover `J` of size `≤ k`, `Z := {q_0} ∪ {q_j : j ∈ J}` covers `D * B`,
    -- so `Y := Z.image a` covers `D^2` with `|Y| ≤ k + 1`!
    rintro ⟨J, hJcard, hJcov⟩
    let Z : Finset (Fin (invN inst)) := insert (stQ0 inst) (J.image (stQ inst))
    have hZcard : Z.card ≤ k + 1 := by
      calc Z.card ≤ (J.image (stQ inst)).card + 1 := Finset.card_insert_le _ _
        _ ≤ J.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ k + 1 := by omega
    have hZcov : RowCoveredBy (bmMul (prodMat (invAut inst) (invPerm inst)) (mergeClosureMat (invAut inst))) Z := by
      intro x
      by_cases hx : ∃ i : Fin inst.m, x = stS inst i
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, hjJ, hij⟩ := hJcov i
        refine ⟨stQ inst j, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjJ, rfl⟩), ?_⟩
        rw [invAut_BPB_s_iff]; right; exact ⟨j, hij, rfl⟩
      · exact ⟨stQ0 inst, Finset.mem_insert_self _ _, invAut_BPB_q0 inst hx⟩
    -- Pad `Z` to size `k + 1`? Even simpler: `Y := Z.image a` has `|Y| ≤ k + 1` and covers `D^2`,
    -- and wait: `one_perm_upper_bound` gives length `n - |Y| + 1`, which might be `> n - (k + 1) + 1`
    -- if `|Y| < k + 1`! So pad `Z` with arbitrary elements of `Fin (invN inst)` to size EXACTLY `k + 1`!
    have hex_pad : ∃ Y : Finset (Fin (invN inst)), Z ⊆ Y ∧ Y.card = k + 1 := by
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq
        (s := Finset.univ \ Z) (n := k + 1 - Z.card) (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega)
      refine ⟨Z ∪ E, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint Z E := Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
    obtain ⟨Z', hZZ', hZ'card⟩ := hex_pad
    let Y := Z'.image (invPerm inst)
    have hYcard : Y.card = k + 1 := by
      rw [Finset.card_image_of_injective _ (invPerm inst).injective, hZ'card]
    have hYcov : RowCoveredBy (bmPow (prodMat (invAut inst) (invPerm inst)) 2) Y := by
      intro x
      obtain ⟨z, hzZ, hxz⟩ := hZcov x
      rw [bmMul_apply] at hxz
      obtain ⟨w, hxw, hwz⟩ := hxz
      refine ⟨invPerm inst z, Finset.mem_image.mpr ⟨z, hZZ' hzZ, rfl⟩, ?_⟩
      rw [bmPow_succ, bmPow_one, bmMul_apply]
      refine ⟨w, hxw, ?_⟩
      rw [prodMat, bmMul_apply]
      exact ⟨z, hwz, by simp [permMat]⟩
    obtain ⟨w, hcard, hlen⟩ := one_perm_upper_bound (invAut_onePerm inst) (by omega : 1 ≤ 2) hYcov
    rw [hYcard] at hcard hlen
    exact ⟨w, hcard, by omega⟩

end InvolutionGadget

/-! ### Part 2: Simple-Idempotent Subset Synchronization (Theorem 2(2)) -/

/-- **Theorem 2(2), NP membership bound:** For ANY channel on `Fin n` whose letters are all
    simple idempotents and ANY nonempty subset `S ⊆ Fin n`, if some word synchronizes `S`,
    then some word of length at most `n - 1` synchronizes `S`. -/
theorem subset_sync_witness_le_sub_one {n k : ℕ} {f : Fin n → Fin k → Fin n}
    (hall : ∀ x : Fin k, IsSimpleIdempotent (fun s => f s x))
    (S : Finset (Fin n)) (hSne : S.Nonempty)
    (hsync : ∃ w : List (Fin k), (S.image fun s => w.foldl f s).card = 1) :
    ∃ u : List (Fin k), (S.image fun s => u.foldl f s).card = 1 ∧ u.length ≤ n - 1 := by
  classical
  obtain ⟨w, hw⟩ := hsync
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hw
  -- Every `s ∈ S` satisfies `w.foldl f s = z`, hence `mergeClosureMat f s z = true`
  have hS_sub : S ⊆ bmPreimage (mergeClosureMat f) {z} := by
    intro s hs
    have hfs : w.foldl f s = z := by
      have : w.foldl f s ∈ S.image (fun q => w.foldl f q) := Finset.mem_image.mpr ⟨s, hs, rfl⟩
      rw [hz, Finset.mem_singleton] at this; exact this
    simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      exists_eq_left]
    rw [← hfs, mergeClosureMat_iff_reachable]
    -- By induction on `w`, `Reachable (mergeStepMat f) s (w.foldl f s)`
    clear hfs hz hw hSne hs
    induction w using List.reverseRecOn with
    | nil => exact ⟨0, by simp [bmPow_zero, bmId_apply]⟩
    | append_singleton w x ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨d + 1, ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bmPow_succ, bmMul_apply]
      refine ⟨w.foldl f s, hd, ?_⟩
      simp only [mergeStepMat, decide_eq_true_eq]
      right; exact ⟨x, hall x, rfl⟩
  obtain ⟨u, _, hulen, hupre⟩ := exists_greedy_merge_word f {z}
  refine ⟨u, ?_, ?_⟩
  · have himg : S.image (fun s => u.foldl f s) = {z} := by
      apply Finset.Subset.antisymm
      · intro q hq
        rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
        exact (hupre s).mpr (hS_sub hs)
      · intro q hq
        rcases Finset.mem_singleton.mp hq with rfl
        obtain ⟨s0, hs0⟩ := hSne
        have hs0z : u.foldl f s0 = q := Finset.mem_singleton.mp ((hupre s0).mpr (hS_sub hs0))
        exact Finset.mem_image.mpr ⟨s0, hs0, hs0z⟩
    rw [himg, Finset.card_singleton]
  · have hle : (bmPreimage (mergeClosureMat f) {z}).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    rw [Finset.card_singleton] at hulen
    omega

section SubsetGadget

variable (inst : SetCoverInstance)

/-- State count `m + t + 1` for the height-2 acyclic subset-synchronization gadget. -/
def subN : ℕ := inst.m + inst.t + 1

/-- Alphabet size `m * t + t` (polynomial in `m + t`). -/
def subK : ℕ := inst.m * inst.t + inst.t

def subU (i : Fin inst.m) : Fin (subN inst) := ⟨i.1, by unfold subN; omega⟩
def subV (j : Fin inst.t) : Fin (subN inst) := ⟨inst.m + j.1, by unfold subN; omega⟩
def subZ : Fin (subN inst) := ⟨inst.m + inst.t, by unfold subN; omega⟩

@[simp] lemma subU_val (i : Fin inst.m) : (subU inst i).1 = i.1 := rfl
@[simp] lemma subV_val (j : Fin inst.t) : (subV inst j).1 = inst.m + j.1 := rfl
@[simp] lemma subZ_val : (subZ inst).1 = inst.m + inst.t := rfl

/-- Initial subset `S = {u_0, ..., u_{m-1}, z}`. -/
def subInit : Finset (Fin (subN inst)) :=
  insert (subZ inst) (Finset.univ.image (subU inst))

/-- Transition function of the height-2 acyclic simple-idempotent gadget. -/
def subAut : Fin (subN inst) → Fin (subK inst) → Fin (subN inst) := fun s x =>
  if hx : x.1 < inst.m * inst.t then
    let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by
      have := inst.ht; rw [mul_comm]; omega)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    if i ∈ inst.sets j then
      simpleIdemp (subU inst i) (subV inst j) s
    else
      simpleIdemp (subV inst ⟨0, by have := inst.ht; omega⟩) (subZ inst) s
  else
    let j : Fin inst.t := ⟨x.1 - inst.m * inst.t, by unfold subK at *; omega⟩
    simpleIdemp (subV inst j) (subZ inst) s

lemma subAut_all_simple (x : Fin (subK inst)) : IsSimpleIdempotent (fun s => subAut inst s x) := by
  by_cases h1 : x.1 < inst.m * inst.t
  · let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    by_cases h2 : i ∈ inst.sets j
    · have hfun : (fun s => subAut inst s x) = simpleIdemp (subU inst i) (subV inst j) :=
        funext fun s => by dsimp only [subAut]; rw [dif_pos h1]; exact if_pos h2
      rw [hfun]; apply simpleIdemp_isSimple
      intro h; have : i.1 = inst.m + j.1 := congrArg Fin.val h; have := i.2; omega
    · have hfun : (fun s => subAut inst s x) = simpleIdemp (subV inst ⟨0, by have := inst.ht; omega⟩) (subZ inst) :=
        funext fun s => by dsimp only [subAut]; rw [dif_pos h1]; exact if_neg h2
      rw [hfun]; apply simpleIdemp_isSimple
      intro h; have : inst.m + 0 = inst.m + inst.t := congrArg Fin.val h; have := inst.ht; omega
  · let j : Fin inst.t := ⟨x.1 - inst.m * inst.t, by have := x.2; unfold subK at this; omega⟩
    have hfun : (fun s => subAut inst s x) = simpleIdemp (subV inst j) (subZ inst) :=
      funext fun s => by dsimp only [subAut]; rw [dif_neg h1]
    rw [hfun]; apply simpleIdemp_isSimple
    intro h; have : inst.m + j.1 = inst.m + inst.t := congrArg Fin.val h; have := j.2; omega

lemma subAut_fixes_z (x : Fin (subK inst)) : subAut inst (subZ inst) x = subZ inst := by
  by_cases h1 : x.1 < inst.m * inst.t
  · let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    by_cases h2 : i ∈ inst.sets j
    · dsimp only [subAut]; rw [dif_pos h1, if_pos h2]
      have hne : subZ inst ≠ subU inst i := by
        intro h; have : inst.m + inst.t = i.1 := congrArg Fin.val h; have := i.2; omega
      change simpleIdemp (subU inst i) (subV inst j) (subZ inst) = subZ inst
      simp [simpleIdemp, hne]
    · dsimp only [subAut]; rw [dif_pos h1, if_neg h2]
      have hne : subZ inst ≠ subV inst ⟨0, by have := inst.ht; omega⟩ := by
        intro h; have : inst.m + inst.t = inst.m + 0 := congrArg Fin.val h; have := inst.ht; omega
      simp [simpleIdemp, hne]
  · dsimp only [subAut]; rw [dif_neg h1]
    have hne : subZ inst ≠ subV inst ⟨x.1 - inst.m * inst.t, by have := x.2; unfold subK at this; omega⟩ := by
      intro h; have : inst.m + inst.t = inst.m + (x.1 - inst.m * inst.t) := congrArg Fin.val h
      have := x.2; unfold subK at this; omega
    simp [simpleIdemp, hne]

/-- Layer function (`0` for `u_i`, `1` for `v_j`, `2` for `z`): every non-trivial transition
    strictly increases layer, proving acyclicity of height `2`. -/
def subLayer (s : Fin (subN inst)) : ℕ :=
  if s.1 < inst.m then 0 else if s.1 < inst.m + inst.t then 1 else 2

lemma subAut_layer_strict (s : Fin (subN inst)) (x : Fin (subK inst))
    (hne : subAut inst s x ≠ s) : subLayer inst s < subLayer inst (subAut inst s x) := by
  by_cases h1 : x.1 < inst.m * inst.t
  · let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    by_cases h2 : i ∈ inst.sets j
    · dsimp only [subAut] at hne ⊢; rw [dif_pos h1, if_pos h2] at hne ⊢
      unfold simpleIdemp at hne ⊢
      split_ifs at hne ⊢ with hs
      · rw [hs]; have := i.2; have := j.2; dsimp only [subLayer, subU, subV]; split_ifs <;> omega
      · exact absurd rfl hne
    · dsimp only [subAut] at hne ⊢; rw [dif_pos h1, if_neg h2] at hne ⊢
      unfold simpleIdemp at hne ⊢
      split_ifs at hne ⊢ with hs
      · rw [hs]; have := inst.ht; dsimp only [subLayer, subV, subZ]; split_ifs <;> omega
      · exact absurd rfl hne
  · dsimp only [subAut] at hne ⊢; rw [dif_neg h1] at hne ⊢
    unfold simpleIdemp at hne ⊢
    split_ifs at hne ⊢ with hs
    · rw [hs]; have := x.2; unfold subK at this; dsimp only [subLayer, subV, subZ]; split_ifs <;> omega
    · exact absurd rfl hne

/-- Source state of letter `x` in `subAut inst`. -/
def subSrc (x : Fin (subK inst)) : Fin (subN inst) :=
  if hx : x.1 < inst.m * inst.t then
    let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by
      have := inst.ht; rw [mul_comm]; omega)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    if i ∈ inst.sets j then subU inst i else subV inst ⟨0, by have := inst.ht; omega⟩
  else
    subV inst ⟨x.1 - inst.m * inst.t, by unfold subK at *; omega⟩

lemma subAut_fixes_ne_src (s : Fin (subN inst)) (x : Fin (subK inst)) (h : s ≠ subSrc inst x) :
    subAut inst s x = s := by
  by_cases h1 : x.1 < inst.m * inst.t
  · let i : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
    let j : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
    by_cases h2 : i ∈ inst.sets j
    · dsimp only [subSrc] at h; rw [dif_pos h1, if_pos h2] at h
      dsimp only [subAut]; rw [dif_pos h1, if_pos h2]; simp [simpleIdemp, h]
    · dsimp only [subSrc] at h; rw [dif_pos h1, if_neg h2] at h
      dsimp only [subAut]; rw [dif_pos h1, if_neg h2]; simp [simpleIdemp, h]
  · dsimp only [subSrc] at h; rw [dif_neg h1] at h
    dsimp only [subAut]; rw [dif_neg h1]; simp [simpleIdemp, h]

/-- **Theorem 2(2), exact Set Cover equivalence:**
    `subInit inst` can be synchronized in at most `m + k` steps if and only if `HasSetCover inst k`. -/
theorem subAut_iff_set_cover (k : ℕ) :
    (∃ w : List (Fin (subK inst)),
        ((subInit inst).image fun s => w.foldl (subAut inst) s).card = 1 ∧ w.length ≤ inst.m + k) ↔
      HasSetCover inst k := by
  classical
  constructor
  · rintro ⟨w, hw_card, hw_len⟩
    -- Since `z ∈ subInit` and every letter fixes `z`, `w.foldl (subAut inst) s = subZ` for all `s ∈ subInit`
    have hz_fix : ∀ (u : List (Fin (subK inst))), u.foldl (subAut inst) (subZ inst) = subZ inst := by
      intro u; induction u with
      | nil => rfl
      | cons a u ih => simp [List.foldl_cons, subAut_fixes_z, ih]
    have hall_to_z : ∀ i : Fin inst.m, w.foldl (subAut inst) (subU inst i) = subZ inst := by
      intro i
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hw_card
      have hz_mem : subZ inst ∈ (subInit inst).image (fun s => w.foldl (subAut inst) s) :=
        Finset.mem_image.mpr ⟨subZ inst, Finset.mem_insert_self _ _, hz_fix w⟩
      have hu_mem : w.foldl (subAut inst) (subU inst i) ∈ (subInit inst).image (fun s => w.foldl (subAut inst) s) :=
        Finset.mem_image.mpr ⟨subU inst i, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), rfl⟩
      rw [hc, Finset.mem_singleton] at hz_mem hu_mem
      exact hu_mem.trans hz_mem.symm
    -- For each `i : Fin m`, `w` must contain some letter `x` with `subSrc x = subU i`, which moves `u_i` to some `v_j` with `i ∈ sets j`,
    -- AND after that step, `w` must contain a letter `y` with `subSrc y = subV j`!
    -- Even simpler: let `U_used := {s ∈ univ | ∃ x ∈ w, subSrc x = s}`.
    -- Actually, count distinct sources of letters in `w`: `S_src := (w.map (subSrc inst)).toFinset` has `S_src.card ≤ w.length`!
    -- Wait: if EVERY `subU i` is in `S_src` (that's `m` elements!) AND for each `i`, there is some `j(i)` with `i ∈ sets (j(i))` and `subV (j(i)) ∈ S_src`:
    -- Then `J := {j : Fin t | subV j ∈ S_src}` is a Set Cover of `U` AND `S_src` contains all `m` disjoint `subU i` plus all `|J|` disjoint `subV j`,
    -- so `m + |J| ≤ S_src.card ≤ w.length ≤ m + k`, giving `|J| ≤ k`!!
    -- OH!! THAT'S A 10-LINE PROOF WITHOUT EVEN INDEXING POSITIONS IN `w`!!
    let S_src : Finset (Fin (subN inst)) := (w.map (subSrc inst)).toFinset
    have hcard_le : S_src.card ≤ w.length := by
      calc S_src.card ≤ (w.map (subSrc inst)).length := List.toFinset_card_le _
        _ = w.length := List.length_map _
    -- Prove: for every `i : Fin m`, `subU i ∈ S_src` AND `∃ j : Fin t, i ∈ sets j ∧ subV j ∈ S_src`!
    have htrace : ∀ i : Fin inst.m,
        subU inst i ∈ S_src ∧ ∃ j : Fin inst.t, i ∈ inst.sets j ∧ subV inst j ∈ S_src := by
      intro i
      -- Trace `u_i` through `w`: by induction on `w`, if `w.foldl f (subU i) = subZ`,
      -- find the first letter moving `subU i` to some `subV j` (`i ∈ sets j`), then the remainder moves `subV j` to `subZ`!
      have haux : ∀ (u : List (Fin (subK inst))), u.foldl (subAut inst) (subU inst i) = subZ inst →
          subU inst i ∈ u.map (subSrc inst) ∧
          ∃ j : Fin inst.t, i ∈ inst.sets j ∧ subV inst j ∈ u.map (subSrc inst) := by
        intro u
        induction u with
        | nil =>
          intro h; simp only [List.foldl_nil] at h
          have := congrArg Fin.val h; simp [subU, subZ] at this; omega
        | cons x u ih =>
          intro h
          rw [List.foldl_cons] at h
          by_cases hsrc : subSrc inst x = subU inst i
          · -- `x` moves `subU i` to `subV j` for some `j` with `i ∈ sets j`
            have hx_info : ∃ j : Fin inst.t, i ∈ inst.sets j ∧ subAut inst (subU inst i) x = subV inst j := by
              by_cases h1 : x.1 < inst.m * inst.t
              · let i' : Fin inst.m := ⟨x.1 / inst.t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
                let j' : Fin inst.t := ⟨x.1 % inst.t, Nat.mod_lt _ (by have := inst.ht; omega)⟩
                by_cases h2 : i' ∈ inst.sets j'
                · dsimp only [subSrc] at hsrc; rw [dif_pos h1, if_pos h2] at hsrc
                  have hiEq : i' = i := Fin.ext (by simpa [subU] using congrArg Fin.val hsrc)
                  refine ⟨j', hiEq ▸ h2, ?_⟩
                  dsimp only [subAut]; rw [dif_pos h1, if_pos h2]
                  change simpleIdemp (subU inst i') (subV inst j') (subU inst i) = subV inst j'
                  rw [hiEq]; simp [simpleIdemp]
                · dsimp only [subSrc] at hsrc; rw [dif_pos h1, if_neg h2] at hsrc
                  exfalso; have : inst.m + 0 = i.1 := congrArg Fin.val hsrc; have := i.2; omega
              · dsimp only [subSrc] at hsrc; rw [dif_neg h1] at hsrc
                exfalso; have : inst.m + (x.1 - inst.m * inst.t) = i.1 := congrArg Fin.val hsrc; have := i.2; omega
            obtain ⟨j, hij, hfx⟩ := hx_info
            rw [hfx] at h
            -- Now `u.foldl f (subV j) = subZ`, so `subV j ∈ u.map (subSrc inst)`!
            have hv_mem : subV inst j ∈ u.map (subSrc inst) := by
              clear hfx hsrc ih
              induction u with
              | nil =>
                simp only [List.foldl_nil] at h
                have := congrArg Fin.val h; simp [subV, subZ] at this; omega
              | cons y u ihy =>
                rw [List.foldl_cons] at h
                by_cases hy : subSrc inst y = subV inst j
                · simp [hy]
                · rw [subAut_fixes_ne_src inst (subV inst j) y (Ne.symm hy)] at h
                  exact List.mem_cons_of_mem _ (ihy h)
            refine ⟨by simp [hsrc], j, hij, List.mem_cons_of_mem _ hv_mem⟩
          · rw [subAut_fixes_ne_src inst (subU inst i) x (Ne.symm hsrc)] at h
            obtain ⟨hu, j, hij, hv⟩ := ih h
            exact ⟨List.mem_cons_of_mem _ hu, j, hij, List.mem_cons_of_mem _ hv⟩
      obtain ⟨hu, j, hij, hv⟩ := haux w (hall_to_z i)
      exact ⟨List.mem_toFinset.mpr hu, j, hij, List.mem_toFinset.mpr hv⟩
    let J : Finset (Fin inst.t) := Finset.univ.filter fun j => subV inst j ∈ S_src
    refine ⟨J, ?_, fun i => ?_⟩
    · -- `Finset.univ.image (subU inst)` and `J.image (subV inst)` are disjoint subsets of `S_src`
      have hsubU : Finset.univ.image (subU inst) ⊆ S_src := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        exact (htrace i).1
      have hsubV : J.image (subV inst) ⊆ S_src := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      have hdisj : Disjoint (Finset.univ.image (subU inst)) (J.image (subV inst)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_image.mp hs1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨j, _, hEq⟩
        have := congrArg Fin.val hEq; simp [subU, subV] at this; omega
      have hUcard : (Finset.univ.image (subU inst)).card = inst.m := by
        rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by simpa [subU] using congrArg Fin.val hab))]
        simp
      have hVcard : (J.image (subV inst)).card = J.card :=
        Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; simp [subV] at this; omega))
      have hle := Finset.card_le_card (Finset.union_subset hsubU hsubV)
      rw [Finset.card_union_of_disjoint hdisj, hUcard, hVcard] at hle
      omega
    · obtain ⟨_, j, hij, hv⟩ := htrace i
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hij⟩
  · -- Converse: given a set cover `J` of size `≤ k`, apply `e_{u_i → v_{j(i)}}` for each `i`,
    -- followed by `e_{v_j → z}` for each `j ∈ J`!
    rintro ⟨J, hJcard, hJcov⟩
    let jOf : Fin inst.m → Fin inst.t := fun i => Classical.choose (hJcov i)
    have hjOf_mem : ∀ i, jOf i ∈ J ∧ i ∈ inst.sets (jOf i) := fun i => Classical.choose_spec (hJcov i)
    -- Letter for `e_{u_i → v_{jOf i}}`
    let uLet : Fin inst.m → Fin (subK inst) := fun i =>
      ⟨i.1 * inst.t + (jOf i).1, by
        unfold subK
        have hi : i.1 + 1 ≤ inst.m := i.2
        have hj : (jOf i).1 < inst.t := (jOf i).2
        have : i.1 * inst.t + (jOf i).1 < (i.1 + 1) * inst.t := by rw [add_mul, one_mul]; omega
        have : (i.1 + 1) * inst.t ≤ inst.m * inst.t := Nat.mul_le_mul_right inst.t hi
        omega⟩
    -- Letter for `e_{v_j → z}`
    let vLet : Fin inst.t → Fin (subK inst) := fun j =>
      ⟨inst.m * inst.t + j.1, by unfold subK; omega⟩
    have huLet_action : ∀ (i : Fin inst.m) (s : Fin (subN inst)),
        subAut inst s (uLet i) = simpleIdemp (subU inst i) (subV inst (jOf i)) s := by
      intro i s
      unfold subAut uLet
      have hlt : i.1 * inst.t + (jOf i).1 < inst.m * inst.t := by
        have hi : i.1 + 1 ≤ inst.m := i.2
        have hj : (jOf i).1 < inst.t := (jOf i).2
        have : i.1 * inst.t + (jOf i).1 < (i.1 + 1) * inst.t := by rw [add_mul, one_mul]; omega
        have : (i.1 + 1) * inst.t ≤ inst.m * inst.t := Nat.mul_le_mul_right inst.t hi
        omega
      simp only [hlt, ↓reduceDIte]
      have hdiv : (i.1 * inst.t + (jOf i).1) / inst.t = i.1 := by
        rw [mul_comm, Nat.mul_add_div (by have := inst.ht; omega), Nat.div_eq_of_lt (jOf i).2, add_zero]
      have hmod : (i.1 * inst.t + (jOf i).1) % inst.t = (jOf i).1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (jOf i).2]
      have hiEq : (⟨(i.1 * inst.t + (jOf i).1) / inst.t,
          Nat.div_lt_of_lt_mul (by rw [mul_comm inst.t inst.m]; exact hlt)⟩ : Fin inst.m) = i := Fin.ext hdiv
      have hjEq : (⟨(i.1 * inst.t + (jOf i).1) % inst.t,
          Nat.mod_lt _ (by have := inst.ht; omega)⟩ : Fin inst.t) = jOf i := Fin.ext hmod
      simp only [hiEq, hjEq, (hjOf_mem i).2, ↓reduceIte]
    have hvLet_action : ∀ (j : Fin inst.t) (s : Fin (subN inst)),
        subAut inst s (vLet j) = simpleIdemp (subV inst j) (subZ inst) s := by
      intro j s
      unfold subAut vLet
      have hnotlt : ¬ (inst.m * inst.t + j.1 < inst.m * inst.t) := by omega
      simp only [hnotlt, ↓reduceDIte]
      have hjEq : (⟨inst.m * inst.t + j.1 - inst.m * inst.t, by have := j.2; omega⟩ : Fin inst.t) = j := by
        ext; dsimp only; omega
      simp only [hjEq]
    let w1 : List (Fin (subK inst)) := (List.finRange inst.m).map uLet
    let w2 : List (Fin (subK inst)) := J.toList.map vLet
    let w := w1 ++ w2
    -- After `w1`, every `subU i` lands in `subV (jOf i)` (and `subZ` stays at `subZ`)
    have hw1_u : ∀ i : Fin inst.m, w1.foldl (subAut inst) (subU inst i) = subV inst (jOf i) := by
      intro i
      -- General lemma: folding `(l.map uLet)` on `subU i` gives `subV (jOf i)` if `i ∈ l` and `subU i` if `i ∉ l`
      have hfold : ∀ (l : List (Fin inst.m)),
          (l.map uLet).foldl (subAut inst) (subU inst i) =
            if i ∈ l then subV inst (jOf i) else subU inst i := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.foldl_cons, huLet_action]
          by_cases hia : i = a
          · subst hia
            simp only [simpleIdemp, ↓reduceIte, List.mem_cons, true_or]
            -- `subV (jOf i)` is fixed by all `uLet b`
            have hfixV : ∀ (l' : List (Fin inst.m)),
                (l'.map uLet).foldl (subAut inst) (subV inst (jOf i)) = subV inst (jOf i) := by
              intro l'; induction l' with
              | nil => rfl
              | cons b l' ih' =>
                rw [List.map_cons, List.foldl_cons, huLet_action]
                have hne : subV inst (jOf i) ≠ subU inst b := by
                  intro h; have := congrArg Fin.val h; simp [subV, subU] at this; omega
                simp [simpleIdemp, hne, ih']
            exact hfixV l
          · have hne : subU inst i ≠ subU inst a := fun h =>
              hia (Fin.ext (by simpa [subU] using congrArg Fin.val h))
            simp only [simpleIdemp, hne, ↓reduceIte, List.mem_cons, hia, false_or]
            exact ih
      have := hfold (List.finRange inst.m)
      simpa [w1, List.mem_finRange] using this
    -- After `w2`, every `subV j` (`j ∈ J`) lands in `subZ`
    have hw2_v : ∀ j ∈ J, w2.foldl (subAut inst) (subV inst j) = subZ inst := by
      intro j hj
      have hfold : ∀ (l : List (Fin inst.t)),
          (l.map vLet).foldl (subAut inst) (subV inst j) =
            if j ∈ l then subZ inst else subV inst j := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.foldl_cons, hvLet_action]
          by_cases hja : j = a
          · subst hja
            simp only [simpleIdemp, ↓reduceIte, List.mem_cons, true_or]
            have hfixZ : ∀ (l' : List (Fin inst.t)),
                (l'.map vLet).foldl (subAut inst) (subZ inst) = subZ inst := by
              intro l'; induction l' with
              | nil => rfl
              | cons b l' ih' => rw [List.map_cons, List.foldl_cons, subAut_fixes_z, ih']
            exact hfixZ l
          · have hne : subV inst j ≠ subV inst a := fun h =>
              hja (Fin.ext (by have := congrArg Fin.val h; simp [subV] at this; omega))
            simp only [simpleIdemp, hne, ↓reduceIte, List.mem_cons, hja, false_or]
            exact ih
      have := hfold J.toList
      simpa [w2, Finset.mem_toList, hj] using this
    have hz_fix : ∀ (u : List (Fin (subK inst))), u.foldl (subAut inst) (subZ inst) = subZ inst := by
      intro u; induction u with
      | nil => rfl
      | cons a u ih => simp [List.foldl_cons, subAut_fixes_z, ih]
    refine ⟨w, ?_, ?_⟩
    · have himg : (subInit inst).image (fun s => w.foldl (subAut inst) s) = {subZ inst} := by
        ext q
        simp only [Finset.mem_image, subInit, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨s, rfl | hs, rfl⟩
          · exact hz_fix w
          · rcases hs with ⟨i, _, rfl⟩
            rw [List.foldl_append, hw1_u i, hw2_v (jOf i) (hjOf_mem i).1]
        · rintro rfl
          exact ⟨subZ inst, Or.inl rfl, hz_fix w⟩
      rw [himg, Finset.card_singleton]
    · simp only [w, w1, w2, List.length_append, List.length_map, List.length_finRange,
        Finset.length_toList]
      omega

end SubsetGadget

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Complexity
