import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Converses2a

/-!
# Theorem 1 (`thm:a2-dichotomy`): Exact Dichotomy at `a = 2`

This file proves Theorem 1:
- Part 1 (`ℓ = 3, a = 2`): `rhoStar R 3 2 = Phi 3 2 R = 2/3 - 4/3 * R` for all `0 < R < 1/2`,
  with the sharp folding threshold `s ≥ max 15 (3 + ⌈4R / ε⌉)`.
- Part 2 (`ℓ ≥ 4, a = 2`): Strict failure `rhoStar R ℓ 2 < Phi ℓ 2 R` for every `ℓ ≥ 4`,
  independently of evaluation points, with the exact explicit bounds:
  - `ℓ = 4`: `≤ 3/4 - 25/16 * R` on `(0, 4/71)` (via coordinate converse) and extended to `(0, 1/7]`
    with strict separation on `(0, 1/6)` via Theorem 6 (`theorem_converses_42`);
  - `ℓ = 5`: `≤ 4/5 - 41/25 * R` on `(0, 5/184)`;
  - `ℓ = 6`: `≤ 5/6 - 31/18 * R` on `(0, 3/131)`;
  - `ℓ = 7`: `≤ 6/7 - 87/49 * R` on `(0, 7/501)`;
  - `ℓ ≥ 8`: `≤ 1 - 1/ℓ - (32ℓ² - 270)/(15ℓ²) * R < Phi ℓ 2 R` on `(0, R₀(ℓ))`.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open scoped BigOperators

/-! ### Computable Coordinate-Axis Witnesses for `ℓ ∈ {4, 5, 6, 7}` -/

section ConcreteWitnesses

/-- Generic lifting lemma: a decidable finite configuration in `Fin D → Fin B` lifts to a
`CoordConfig (ZMod p) D ℓ M` for every prime `p ≥ B` with identical `totalCovered` and `hitAxes`. -/
lemma coordConfig_of_fin {D ℓ M B G c_max c_min : ℕ} (hB : 0 < B)
    (pts : Fin M → Fin D → Fin B)
    (hpts_inj : Function.Injective pts)
    (chFun : Fin D → Fin ℓ → (Fin D → Fin B))
    (htot : (∑ i : Fin M, (Finset.univ.filter fun j : Fin D =>
      Function.update (pts i) j ⟨0, hB⟩ ∈ Finset.univ.image (chFun j)).card) = D * ℓ + G)
    (hbounds : ∀ i : Fin M,
      c_min ≤ (Finset.univ.filter fun j : Fin D =>
        Function.update (pts i) j ⟨0, hB⟩ ∈ Finset.univ.image (chFun j)).card ∧
      (Finset.univ.filter fun j : Fin D =>
        Function.update (pts i) j ⟨0, hB⟩ ∈ Finset.univ.image (chFun j)).card ≤ c_max) :
    ∀ (p : ℕ) [Fact p.Prime], B ≤ p →
      ∃ cfg : CoordConfig (ZMod p) D ℓ M,
        cfg.totalCovered = D * ℓ + G ∧
        (∀ x ∈ cfg.P, c_min ≤ cfg.hitAxes x ∧ cfg.hitAxes x ≤ c_max) := by
  intro p hp hBp
  let lift : (Fin D → Fin B) → (Fin D → ZMod p) := fun v j => ((v j).val : ZMod p)
  have hlift_inj : Function.Injective lift := by
    intro u v huv; funext j; apply Fin.ext
    have hj := congrFun huv j
    have hu : (u j).val < p := lt_of_lt_of_le (u j).isLt hBp
    have hv : (v j).val < p := lt_of_lt_of_le (v j).isLt hBp
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    have h1 := congrArg ZMod.val hj
    rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h1
  have hdrop : ∀ (j : Fin D) (v : Fin D → Fin B),
      dropCoord j (lift v) = lift (Function.update v j ⟨0, hB⟩) := by
    intro j v; funext k; unfold dropCoord lift
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  let cfg : CoordConfig (ZMod p) D ℓ M := {
    P := Finset.univ.image (fun i : Fin M => lift (pts i))
    hP_card := by
      rw [Finset.card_image_of_injective _ (fun a b h => hpts_inj (hlift_inj h)), Finset.card_fin]
    chosen := fun j => (Finset.univ.image (chFun j)).image lift
    hchosen_card := fun j =>
      le_trans Finset.card_image_le (le_trans Finset.card_image_le (by simp))
  }
  have hhit : ∀ i : Fin M, cfg.hitAxes (lift (pts i)) =
      (Finset.univ.filter fun j : Fin D =>
        Function.update (pts i) j ⟨0, hB⟩ ∈ Finset.univ.image (chFun j)).card := by
    intro i; unfold CoordConfig.hitAxes; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cfg, hdrop, Finset.mem_image,
      hlift_inj.eq_iff, exists_eq_right]
  refine ⟨cfg, ?_, ?_⟩
  · unfold CoordConfig.totalCovered
    change ∑ p ∈ Finset.univ.image (fun i : Fin M => lift (pts i)), cfg.hitAxes p = D * ℓ + G
    rw [Finset.sum_image (fun a _ b _ h => hpts_inj (hlift_inj h))]
    simp_rw [hhit]
    exact htot
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [hhit i]
    exact hbounds i

/-! #### Witness for `ℓ = 4` (`D = 6, M = 16, G = 25, c_max = 6, c_min = 1`) -/

def pts4 (i : Fin 16) : Fin 6 → Fin 3 :=
  if i.val = 0 then fun _ => 0
  else if i.val ≤ 7 then
    let m := i.val
    fun j =>
      if j.val = 0 then ⟨m % 2, by omega⟩
      else if j.val = 1 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 2 then ⟨(m / 4) % 2, by omega⟩
      else 0
  else if i.val ≤ 14 then
    let m := i.val - 7
    fun j =>
      if j.val = 3 then ⟨m % 2, by omega⟩
      else if j.val = 4 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 5 then ⟨(m / 4) % 2, by omega⟩
      else 0
  else
    fun j => if j.val = 0 then 2 else 0

def ch4 (j : Fin 6) (t : Fin 4) : Fin 6 → Fin 3 :=
  let b0 : Fin 3 := ⟨t.val % 2, by omega⟩
  let b1 : Fin 3 := ⟨(t.val / 2) % 2, by omega⟩
  if j.val = 0 then fun k => if k.val = 1 then b0 else if k.val = 2 then b1 else 0
  else if j.val = 1 then fun k => if k.val = 0 then b0 else if k.val = 2 then b1 else 0
  else if j.val = 2 then fun k => if k.val = 0 then b0 else if k.val = 1 then b1 else 0
  else if j.val = 3 then fun k => if k.val = 4 then b0 else if k.val = 5 then b1 else 0
  else if j.val = 4 then fun k => if k.val = 3 then b0 else if k.val = 5 then b1 else 0
  else fun k => if k.val = 3 then b0 else if k.val = 4 then b1 else 0

lemma pts4_inj : Function.Injective pts4 := by decide
lemma pts4_tot : (∑ i : Fin 16, (Finset.univ.filter fun j : Fin 6 =>
    Function.update (pts4 i) j 0 ∈ Finset.univ.image (ch4 j)).card) = 6 * 4 + 25 := by decide
lemma pts4_bounds : ∀ i : Fin 16,
    1 ≤ (Finset.univ.filter fun j : Fin 6 =>
      Function.update (pts4 i) j 0 ∈ Finset.univ.image (ch4 j)).card ∧
    (Finset.univ.filter fun j : Fin 6 =>
      Function.update (pts4 i) j 0 ∈ Finset.univ.image (ch4 j)).card ≤ 6 := by decide

/-! #### Witness for `ℓ = 5` (`D = 9, M = 25, G = 41, c_max = 9, c_min = 2`) -/

def pts5 (i : Fin 25) : Fin 9 → Fin 3 :=
  if i.val = 0 then fun _ => 0
  else if i.val ≤ 7 then
    let m := i.val
    fun j =>
      if j.val = 0 then ⟨m % 2, by omega⟩
      else if j.val = 1 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 2 then ⟨(m / 4) % 2, by omega⟩
      else 0
  else if i.val ≤ 14 then
    let m := i.val - 7
    fun j =>
      if j.val = 3 then ⟨m % 2, by omega⟩
      else if j.val = 4 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 5 then ⟨(m / 4) % 2, by omega⟩
      else 0
  else if i.val ≤ 21 then
    let m := i.val - 14
    fun j =>
      if j.val = 6 then ⟨m % 2, by omega⟩
      else if j.val = 7 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 8 then ⟨(m / 4) % 2, by omega⟩
      else 0
  else if i.val = 22 then fun j => if j.val = 0 then 2 else 0
  else if i.val = 23 then fun j => if j.val = 0 then 2 else if j.val = 1 then 1 else 0
  else fun j => if j.val = 0 then 2 else if j.val = 2 then 1 else 0

def ch5 (j : Fin 9) (t : Fin 5) : Fin 9 → Fin 3 :=
  if t.val < 4 then
    let b0 : Fin 3 := ⟨t.val % 2, by omega⟩
    let b1 : Fin 3 := ⟨(t.val / 2) % 2, by omega⟩
    if j.val = 0 then fun k => if k.val = 1 then b0 else if k.val = 2 then b1 else 0
    else if j.val = 1 then fun k => if k.val = 0 then b0 else if k.val = 2 then b1 else 0
    else if j.val = 2 then fun k => if k.val = 0 then b0 else if k.val = 1 then b1 else 0
    else if j.val = 3 then fun k => if k.val = 4 then b0 else if k.val = 5 then b1 else 0
    else if j.val = 4 then fun k => if k.val = 3 then b0 else if k.val = 5 then b1 else 0
    else if j.val = 5 then fun k => if k.val = 3 then b0 else if k.val = 4 then b1 else 0
    else if j.val = 6 then fun k => if k.val = 7 then b0 else if k.val = 8 then b1 else 0
    else if j.val = 7 then fun k => if k.val = 6 then b0 else if k.val = 8 then b1 else 0
    else fun k => if k.val = 6 then b0 else if k.val = 7 then b1 else 0
  else
    -- 5th chosen fiber on each axis:
    -- axis 0: e_3 (singleton); axes 1, 2: 2*e_0 (size 2); axes 3..8: e_1 (singleton)
    if j.val = 0 then fun k => if k.val = 3 then 1 else 0
    else if j.val = 1 ∨ j.val = 2 then fun k => if k.val = 0 then 2 else 0
    else fun k => if k.val = 1 then 1 else 0

lemma pts5_inj : Function.Injective pts5 := by decide
lemma pts5_tot : (∑ i : Fin 25, (Finset.univ.filter fun j : Fin 9 =>
    Function.update (pts5 i) j 0 ∈ Finset.univ.image (ch5 j)).card) = 9 * 5 + 41 := by decide
lemma pts5_bounds : ∀ i : Fin 25,
    2 ≤ (Finset.univ.filter fun j : Fin 9 =>
      Function.update (pts5 i) j 0 ∈ Finset.univ.image (ch5 j)).card ∧
    (Finset.univ.filter fun j : Fin 9 =>
      Function.update (pts5 i) j 0 ∈ Finset.univ.image (ch5 j)).card ≤ 9 := by decide

/-! #### Witness for `ℓ = 6` (`D = 9, M = 36, G = 62, c_max = 9, c_min = 1`) -/

def pts6 (i : Fin 36) : Fin 9 → Fin 4 :=
  if i.val = 0 then fun _ => 0
  else if h1 : i.val ≤ 11 then
    fun j =>
      if j.val = 0 then ⟨i.val % 2, by omega⟩
      else if j.val = 1 then ⟨(i.val / 2) % 2, by omega⟩
      else if j.val = 2 then ⟨i.val / 4, by omega⟩
      else 0
  else if h2 : i.val ≤ 22 then
    fun j =>
      if j.val = 3 then ⟨(i.val - 11) % 2, by omega⟩
      else if j.val = 4 then ⟨((i.val - 11) / 2) % 2, by omega⟩
      else if j.val = 5 then ⟨(i.val - 11) / 4, by omega⟩
      else 0
  else if h3 : i.val ≤ 33 then
    fun j =>
      if j.val = 6 then ⟨(i.val - 22) % 2, by omega⟩
      else if j.val = 7 then ⟨((i.val - 22) / 2) % 2, by omega⟩
      else if j.val = 8 then ⟨(i.val - 22) / 4, by omega⟩
      else 0
  else if i.val = 34 then fun j => if j.val = 0 then 2 else 0
  else fun j => if j.val = 0 then 3 else 0

def ch6 (j : Fin 9) (t : Fin 6) : Fin 9 → Fin 4 :=
  let c := j.val / 3
  let r := j.val % 3
  if r = 0 then
    let b1 : Fin 4 := ⟨t.val % 2, by omega⟩
    let b2 : Fin 4 := ⟨t.val / 2, by omega⟩
    fun k => if k.val = 3 * c + 1 then b1 else if k.val = 3 * c + 2 then b2 else 0
  else if r = 1 then
    let b0 : Fin 4 := ⟨t.val % 2, by omega⟩
    let b2 : Fin 4 := ⟨t.val / 2, by omega⟩
    fun k => if k.val = 3 * c then b0 else if k.val = 3 * c + 2 then b2 else 0
  else
    if t.val < 4 then
      let b0 : Fin 4 := ⟨t.val % 2, by omega⟩
      let b1 : Fin 4 := ⟨t.val / 2, by omega⟩
      fun k => if k.val = 3 * c then b0 else if k.val = 3 * c + 1 then b1 else 0
    else if t.val = 4 then
      if c = 0 then fun k => if k.val = 3 then 1 else 0
      else fun k => if k.val = 0 then 1 else 0
    else
      if c = 0 then fun k => if k.val = 4 then 1 else 0
      else fun k => if k.val = 1 then 1 else 0

lemma pts6_inj : Function.Injective pts6 := by decide
lemma pts6_tot : (∑ i : Fin 36, (Finset.univ.filter fun j : Fin 9 =>
    Function.update (pts6 i) j 0 ∈ Finset.univ.image (ch6 j)).card) = 9 * 6 + 62 := by decide
lemma pts6_bounds : ∀ i : Fin 36,
    1 ≤ (Finset.univ.filter fun j : Fin 9 =>
      Function.update (pts6 i) j 0 ∈ Finset.univ.image (ch6 j)).card ∧
    (Finset.univ.filter fun j : Fin 9 =>
      Function.update (pts6 i) j 0 ∈ Finset.univ.image (ch6 j)).card ≤ 9 := by decide

/-! #### Witness for `ℓ = 7` (`D = 12, M = 49, G = 87, c_max = 12, c_min = 0`) -/

def pts7 (i : Fin 49) : Fin 12 → Fin 5 :=
  if i.val = 0 then fun _ => 0
  else if i.val ≤ 15 then
    let m := i.val
    fun j =>
      if j.val = 0 then ⟨m % 2, by omega⟩
      else if j.val = 1 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 2 then ⟨(m / 4) % 2, by omega⟩
      else if j.val = 3 then ⟨(m / 8) % 2, by omega⟩
      else 0
  else if i.val ≤ 30 then
    let m := i.val - 15
    fun j =>
      if j.val = 4 then ⟨m % 2, by omega⟩
      else if j.val = 5 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 6 then ⟨(m / 4) % 2, by omega⟩
      else if j.val = 7 then ⟨(m / 8) % 2, by omega⟩
      else 0
  else if i.val ≤ 45 then
    let m := i.val - 30
    fun j =>
      if j.val = 8 then ⟨m % 2, by omega⟩
      else if j.val = 9 then ⟨(m / 2) % 2, by omega⟩
      else if j.val = 10 then ⟨(m / 4) % 2, by omega⟩
      else if j.val = 11 then ⟨(m / 8) % 2, by omega⟩
      else 0
  else if i.val = 46 then fun j => if j.val = 0 then 2 else 0
  else if i.val = 47 then fun j => if j.val = 0 then 3 else 0
  else fun j => if j.val = 0 then 4 else 0

def ch7 (j : Fin 12) (t : Fin 7) : Fin 12 → Fin 5 :=
  let c := j.val / 4
  let r := j.val % 4
  let b0 : Fin 5 := ⟨t.val % 2, by omega⟩
  let b1 : Fin 5 := ⟨(t.val / 2) % 2, by omega⟩
  let b2 : Fin 5 := ⟨(t.val / 4) % 2, by omega⟩
  if r = 0 then
    fun k => if k.val = 4 * c + 1 then b0 else if k.val = 4 * c + 2 then b1 else if k.val = 4 * c + 3 then b2 else 0
  else if r = 1 then
    fun k => if k.val = 4 * c then b0 else if k.val = 4 * c + 2 then b1 else if k.val = 4 * c + 3 then b2 else 0
  else if r = 2 then
    fun k => if k.val = 4 * c then b0 else if k.val = 4 * c + 1 then b1 else if k.val = 4 * c + 3 then b2 else 0
  else
    fun k => if k.val = 4 * c then b0 else if k.val = 4 * c + 1 then b1 else if k.val = 4 * c + 2 then b2 else 0

lemma pts7_inj : Function.Injective pts7 := by decide
lemma pts7_tot : (∑ i : Fin 49, (Finset.univ.filter fun j : Fin 12 =>
    Function.update (pts7 i) j 0 ∈ Finset.univ.image (ch7 j)).card) = 12 * 7 + 87 := by decide
lemma pts7_bounds : ∀ i : Fin 49,
    0 ≤ (Finset.univ.filter fun j : Fin 12 =>
      Function.update (pts7 i) j 0 ∈ Finset.univ.image (ch7 j)).card ∧
    (Finset.univ.filter fun j : Fin 12 =>
      Function.update (pts7 i) j 0 ∈ Finset.univ.image (ch7 j)).card ≤ 12 := by decide

end ConcreteWitnesses

noncomputable section

/-! ### Parametric Witness for All `ℓ ≥ 8` (`p` Copies of `{0, 1}⁴` + `r` Extra Points on Axis 0) -/

section LargeEllWitness

open scoped Classical

private lemma sum_filter_eq_card_filter_mem {α β : Type*} [DecidableEq β]
    (P : Finset α) (B : Finset β) (f : α → β) :
    ∑ y ∈ B, (P.filter fun x => f x = y).card = (P.filter fun x => f x ∈ B).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := P.filter fun x => f x ∈ B) (f := f) (t := B)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  rw [h]
  refine Finset.sum_congr rfl fun y hy => congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, h⟩ => ⟨⟨hx, h ▸ hy⟩, h⟩, fun ⟨⟨hx, _⟩, h⟩ => ⟨hx, h⟩⟩

set_option maxHeartbeats 800000 in
/-- For every `ℓ ≥ 8`, putting `p := (ℓ² - 1) / 15`, `r := (ℓ² - 1) % 15`, `D := 4 * p`,
`G := 32 * p + r`, and every prime `q ≥ 17`, there exists a `CoordConfig (ZMod q) D ℓ (ℓ²)`
with `totalCovered = D * ℓ + G` and `0 ≤ hitAxes x ≤ D`. -/
lemma exists_a2_coordConfig_large (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    let p := (ℓ ^ 2 - 1) / 15
    let r := (ℓ ^ 2 - 1) % 15
    let D := 4 * p
    let G := 32 * p + r
    ∀ (q : ℕ) [Fact q.Prime], 17 ≤ q →
      ∃ cfg : CoordConfig (ZMod q) D ℓ (ℓ ^ 2),
        cfg.totalCovered = D * ℓ + G ∧
        (∀ x ∈ cfg.P, 0 ≤ cfg.hitAxes x ∧ cfg.hitAxes x ≤ D) := by
  intro p r D G q hq hq17
  have hℓ2_ge : 64 ≤ ℓ ^ 2 := by nlinarith
  have hp_ge4 : 4 ≤ p := by dsimp [p]; omega
  have hr_lt : r < 15 := Nat.mod_lt _ (by omega)
  have hM_eq : ℓ ^ 2 = 1 + 15 * p + r := by
    have hdiv := Nat.div_add_mod (ℓ ^ 2 - 1) 15
    dsimp [p, r]; omega
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  -- Construct ℓ² distinct points in Fin D → ZMod q:
  -- 0, plus p copies of {0,1}⁴ \ {0} (15p points), plus (t+2) * e_0 for t < r (r points)
  let zeroVec : Fin D → ZMod q := fun _ => 0
  let cubeVec : Fin p × Fin 15 → (Fin D → ZMod q) := fun ⟨c, m⟩ j =>
    let n := m.val + 1
    if j.val = 4 * c.val then ((n % 2 : ℕ) : ZMod q)
    else if j.val = 4 * c.val + 1 then (((n / 2) % 2 : ℕ) : ZMod q)
    else if j.val = 4 * c.val + 2 then (((n / 4) % 2 : ℕ) : ZMod q)
    else if j.val = 4 * c.val + 3 then (((n / 8) % 2 : ℕ) : ZMod q)
    else 0
  let extraVec : Fin r → (Fin D → ZMod q) := fun t j =>
    if j.val = 0 then ((t.val + 2 : ℕ) : ZMod q) else 0
  let P0 : Finset (Fin D → ZMod q) := {zeroVec}
  let P1 : Finset (Fin D → ZMod q) := Finset.univ.image cubeVec
  let P2 : Finset (Fin D → ZMod q) := Finset.univ.image extraVec
  let P : Finset (Fin D → ZMod q) := P0 ∪ P1 ∪ P2
  -- Helper: small natural numbers < 17 inject into ZMod q
  have hcast_inj : ∀ a b : ℕ, a < 17 → b < 17 → (a : ZMod q) = (b : ZMod q) → a = b := by
    intro a b ha hb h
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
  have hcube_inj : Function.Injective cubeVec := by
    intro ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ h
    have hnz : ∃ o : Fin 4, cubeVec (c₁, m₁) ⟨4 * c₁.val + o.val, by omega⟩ ≠ 0 := by
      have hm : m₁.val + 1 ≠ 0 := by omega
      have hlt : m₁.val + 1 < 16 := by omega
      by_cases b0 : (m₁.val + 1) % 2 = 1
      · refine ⟨0, ?_⟩; dsimp [cubeVec]; simp [b0]
      · by_cases b1 : ((m₁.val + 1) / 2) % 2 = 1
        · refine ⟨1, ?_⟩; dsimp [cubeVec]; simp [b1]
        · by_cases b2 : ((m₁.val + 1) / 4) % 2 = 1
          · refine ⟨2, ?_⟩; dsimp [cubeVec]; simp [b2]
          · refine ⟨3, ?_⟩; have b3 : ((m₁.val + 1) / 8) % 2 = 1 := by omega
            dsimp [cubeVec]; simp [b3]
    have hc : c₁ = c₂ := by
      by_contra hne
      rcases hnz with ⟨o, ho⟩
      have h0 : cubeVec (c₂, m₂) ⟨4 * c₁.val + o.val, by omega⟩ = 0 := by
        dsimp [cubeVec]
        have hne' : c₁.val ≠ c₂.val := fun heq => hne (Fin.ext heq)
        have ho_lt : o.val < 4 := o.isLt
        split_ifs
        · omega
        · omega
        · omega
        · omega
        · rfl
      exact ho ((congrFun h ⟨4 * c₁.val + o.val, by omega⟩).trans h0)
    subst hc
    have hb0 : (m₁.val + 1) % 2 = (m₂.val + 1) % 2 := by
      have h0 := congrFun h ⟨4 * c₁.val, by omega⟩
      dsimp [cubeVec] at h0; simp only [ite_true] at h0
      exact hcast_inj _ _ (by omega) (by omega) h0
    have hb1 : ((m₁.val + 1) / 2) % 2 = ((m₂.val + 1) / 2) % 2 := by
      have h1 := congrFun h ⟨4 * c₁.val + 1, by omega⟩
      dsimp [cubeVec] at h1
      simp only [show 4 * c₁.val + 1 ≠ 4 * c₁.val by omega, ite_false, ite_true] at h1
      exact hcast_inj _ _ (by omega) (by omega) h1
    have hb2 : ((m₁.val + 1) / 4) % 2 = ((m₂.val + 1) / 4) % 2 := by
      have h2 := congrFun h ⟨4 * c₁.val + 2, by omega⟩
      dsimp [cubeVec] at h2
      simp only [show 4 * c₁.val + 2 ≠ 4 * c₁.val by omega, show 4 * c₁.val + 2 ≠ 4 * c₁.val + 1 by omega, ite_false, ite_true] at h2
      exact hcast_inj _ _ (by omega) (by omega) h2
    have hb3 : ((m₁.val + 1) / 8) % 2 = ((m₂.val + 1) / 8) % 2 := by
      have h3 := congrFun h ⟨4 * c₁.val + 3, by omega⟩
      dsimp [cubeVec] at h3
      simp only [show 4 * c₁.val + 3 ≠ 4 * c₁.val by omega, show 4 * c₁.val + 3 ≠ 4 * c₁.val + 1 by omega,
        show 4 * c₁.val + 3 ≠ 4 * c₁.val + 2 by omega, ite_false, ite_true] at h3
      exact hcast_inj _ _ (by omega) (by omega) h3
    have hbit_inj : ∀ a b : Fin 16,
        a.val % 2 = b.val % 2 → (a.val / 2) % 2 = (b.val / 2) % 2 →
        (a.val / 4) % 2 = (b.val / 4) % 2 → (a.val / 8) % 2 = (b.val / 8) % 2 → a = b := by
      decide
    have hmeq := hbit_inj ⟨m₁.val + 1, by omega⟩ ⟨m₂.val + 1, by omega⟩ hb0 hb1 hb2 hb3
    have hval : m₁.val + 1 = m₂.val + 1 := congrArg Fin.val hmeq
    exact Prod.ext rfl (Fin.ext (Nat.succ.inj hval))
  have hextra_inj : Function.Injective extraVec := by
    intro t₁ t₂ h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [extraVec, ↓reduceIte] at h0
    have ht1 : t₁.val < r := t₁.isLt
    have ht2 : t₂.val < r := t₂.isLt
    have := hcast_inj (t₁.val + 2) (t₂.val + 2) (by omega) (by omega) h0
    exact Fin.ext (by omega)
  have hdisj01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rw [Finset.mem_singleton.mp hx0] at hx1
    rcases Finset.mem_image.mp hx1 with ⟨⟨c, m⟩, _, hm⟩
    have hm_lt : m.val < 15 := m.isLt
    have h0 := congrFun hm ⟨4 * c.val, by omega⟩
    have h1 := congrFun hm ⟨4 * c.val + 1, by omega⟩
    have h2 := congrFun hm ⟨4 * c.val + 2, by omega⟩
    have h3 := congrFun hm ⟨4 * c.val + 3, by omega⟩
    dsimp [cubeVec, zeroVec] at h0 h1 h2 h3
    simp only [ite_true] at h0
    simp only [show 4 * c.val + 1 ≠ 4 * c.val by omega, ite_false, ite_true] at h1
    simp only [show 4 * c.val + 2 ≠ 4 * c.val by omega, show 4 * c.val + 2 ≠ 4 * c.val + 1 by omega, ite_false, ite_true] at h2
    simp only [show 4 * c.val + 3 ≠ 4 * c.val by omega, show 4 * c.val + 3 ≠ 4 * c.val + 1 by omega,
      show 4 * c.val + 3 ≠ 4 * c.val + 2 by omega, ite_false, ite_true] at h3
    have b0 := hcast_inj ((m.val + 1) % 2) 0 (by omega) (by omega) (by simpa using h0)
    have b1 := hcast_inj (((m.val + 1) / 2) % 2) 0 (by omega) (by omega) (by simpa using h1)
    have b2 := hcast_inj (((m.val + 1) / 4) % 2) 0 (by omega) (by omega) (by simpa using h2)
    have b3 := hcast_inj (((m.val + 1) / 8) % 2) 0 (by omega) (by omega) (by simpa using h3)
    omega
  have hdisj012 : Disjoint (P0 ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro x hx01 hx2
    rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩
    have ht_lt : t.val < r := t.isLt
    have h0_val : (extraVec t ⟨0, by omega⟩) = ((t.val + 2 : ℕ) : ZMod q) := by simp [extraVec]
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · have := congrFun (Finset.mem_singleton.mp hx0) ⟨0, by omega⟩
      rw [h0_val] at this
      have := hcast_inj (t.val + 2) 0 (by omega) (by omega) (by simpa [zeroVec] using this)
      omega
    · rcases Finset.mem_image.mp hx1 with ⟨⟨c, m⟩, _, hm⟩
      have h0 := congrFun hm ⟨0, by omega⟩
      rw [h0_val] at h0
      by_cases hc0 : c.val = 0
      · dsimp [cubeVec] at h0; simp only [hc0, mul_zero, ite_true] at h0
        have := hcast_inj ((m.val + 1) % 2) (t.val + 2) (by omega) (by omega) h0
        omega
      · dsimp [cubeVec] at h0
        simp only [show (0 : ℕ) ≠ 4 * c.val by omega, show (0 : ℕ) ≠ 4 * c.val + 1 by omega,
          show (0 : ℕ) ≠ 4 * c.val + 2 by omega, show (0 : ℕ) ≠ 4 * c.val + 3 by omega, ite_false] at h0
        have := hcast_inj 0 (t.val + 2) (by omega) (by omega) (by simpa using h0)
        omega
  have hP_card : P.card = ℓ ^ 2 := by
    dsimp [P]
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
      Finset.card_singleton, Finset.card_image_of_injective _ hcube_inj,
      Finset.card_image_of_injective _ hextra_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Finset.card_fin]
    omega
  -- On each axis j : Fin D, let base8 j be the 8 fibers of the copy c = j.val / 4 containing j.
  -- Each fiber in base8 j has size 2 (except the zero-fiber on axis 0 which has size 2 + r),
  -- and every other occupied fiber on axis j has size 1!
  let base8 : Fin D → Finset (Fin D → ZMod q) := fun j =>
    let c := j.val / 4
    let rj := j.val % 4
    (Finset.univ : Finset (Fin 8)).image fun t =>
      fun k =>
        if k = j then 0
        else if k.val = 4 * c then (if rj = 0 then 0 else ((t.val % 2 : ℕ) : ZMod q))
        else if k.val = 4 * c + 1 then (if rj = 1 then 0 else if rj = 0 then ((t.val % 2 : ℕ) : ZMod q) else (((t.val / 2) % 2 : ℕ) : ZMod q))
        else if k.val = 4 * c + 2 then (if rj = 2 then 0 else if rj ≤ 1 then (((t.val / 2) % 2 : ℕ) : ZMod q) else (((t.val / 4) % 2 : ℕ) : ZMod q))
        else if k.val = 4 * c + 3 then (if rj = 3 then 0 else (((t.val / 4) % 2 : ℕ) : ZMod q))
        else 0
  -- Even simpler: base8 j = (copy_c_pts).image (dropCoord j)!
  -- Where copy_c_pts = {zeroVec} ∪ {cubeVec (c, m) | m : Fin 15} (16 points, exactly 8 fibers of size 2 on axis j)!
  let copyPts : Fin p → Finset (Fin D → ZMod q) := fun c =>
    P0 ∪ (Finset.univ : Finset (Fin 15)).image (fun m => cubeVec (c, m))
  let B8 : Fin D → Finset (Fin D → ZMod q) := fun j =>
    (copyPts ⟨j.val / 4, by omega⟩).image (dropCoord j)
  have hcopy_sub : ∀ c : Fin p, copyPts c ⊆ P := by
    intro c x hx
    rcases Finset.mem_union.mp hx with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
    · rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (c, m))))
  have hcopy_card : ∀ c : Fin p, (copyPts c).card = 16 := by
    intro c
    have hd : Disjoint P0 ((Finset.univ : Finset (Fin 15)).image (fun m => cubeVec (c, m))) :=
      hdisj01.mono_right fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (c, m))
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun m₁ m₂ h => (Prod.mk.inj (hcube_inj h)).2), Finset.card_fin]
  -- On axis j (in copy c = j.val / 4), toggling coordinate j (0 ↔ 1) pairs up copyPts c into 8 pairs!
  have hB8_card : ∀ j : Fin D, (B8 j).card = 8 := by
    intro j
    let c : Fin p := ⟨j.val / 4, by omega⟩
    -- Every x ∈ copyPts c has x j ∈ {0, 1}, and flipping x j gives another point in copyPts c with the same dropCoord j!
    have hbit : ∀ x ∈ copyPts c, x j = 0 ∨ x j = 1 := by
      intro x hx; rcases Finset.mem_union.mp hx with h0 | h1
      · left; rw [Finset.mem_singleton.mp h0]
      · rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
        dsimp [cubeVec]
        split_ifs
        · rcases Nat.mod_two_eq_zero_or_one (m.val + 1) with hb | hb <;> simp [hb]
        · rcases Nat.mod_two_eq_zero_or_one ((m.val + 1) / 2) with hb | hb <;> simp [hb]
        · rcases Nat.mod_two_eq_zero_or_one ((m.val + 1) / 4) with hb | hb <;> simp [hb]
        · rcases Nat.mod_two_eq_zero_or_one ((m.val + 1) / 8) with hb | hb <;> simp [hb]
        · left; rfl
    have hflip : ∀ x ∈ copyPts c, Function.update x j (1 - x j) ∈ copyPts c := by
      intro x hx
      let mkVec : ℕ → (Fin D → ZMod q) := fun n k =>
        if k.val = 4 * c.val then ((n % 2 : ℕ) : ZMod q)
        else if k.val = 4 * c.val + 1 then (((n / 2) % 2 : ℕ) : ZMod q)
        else if k.val = 4 * c.val + 2 then (((n / 4) % 2 : ℕ) : ZMod q)
        else if k.val = 4 * c.val + 3 then (((n / 8) % 2 : ℕ) : ZMod q)
        else 0
      have hx_eq : ∃ n < 16, x = mkVec n := by
        rcases Finset.mem_union.mp hx with h0 | h1
        · refine ⟨0, by omega, ?_⟩; rw [Finset.mem_singleton.mp h0]; funext k; simp [zeroVec, mkVec]
        · rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
          exact ⟨m.val + 1, by omega, rfl⟩
      rcases hx_eq with ⟨n, hn16, rfl⟩
      have hflip_nat : ∀ (n' : ℕ), n' < 16 →
          (∀ o < 4, ((n' / 2 ^ o) % 2) = if o = j.val % 4 then 1 - ((n / 2 ^ o) % 2) else (n / 2 ^ o) % 2) →
          Function.update (mkVec n) j (1 - mkVec n j) = mkVec n' := by
        intro n' _ hbits
        have hj4 : j.val = 4 * c.val + j.val % 4 := by dsimp [c]; omega
        have hcast_flip : ∀ b : ℕ, b = 0 ∨ b = 1 → (1 : ZMod q) - (b : ZMod q) = (((1 - b : ℕ) : ZMod q)) := by
          rintro b (rfl | rfl) <;> simp
        funext k
        by_cases hkj : k = j
        · rw [hkj, Function.update_self]
          dsimp [mkVec]
          have ho : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
          rcases ho with h0 | h1 | h2 | h3
          · have hj' : j.val = 4 * c.val := by omega
            have hb := hbits 0 (by omega); rw [if_pos h0.symm] at hb
            simp only [pow_zero, Nat.div_one] at hb
            rw [if_pos hj', if_pos hj', hb, hcast_flip _ (Nat.mod_two_eq_zero_or_one _)]
          · have hj' : j.val = 4 * c.val + 1 := by omega
            have hb := hbits 1 (by omega); rw [if_pos h1.symm] at hb
            simp only [pow_one] at hb
            rw [if_neg (by omega), if_pos hj', if_neg (by omega), if_pos hj', hb, hcast_flip _ (Nat.mod_two_eq_zero_or_one _)]
          · have hj' : j.val = 4 * c.val + 2 := by omega
            have hb := hbits 2 (by omega); rw [if_pos h2.symm] at hb
            change (n' / 4) % 2 = 1 - (n / 4) % 2 at hb
            rw [if_neg (by omega), if_neg (by omega), if_pos hj',
                if_neg (by omega), if_neg (by omega), if_pos hj', hb, hcast_flip _ (Nat.mod_two_eq_zero_or_one _)]
          · have hj' : j.val = 4 * c.val + 3 := by omega
            have hb := hbits 3 (by omega); rw [if_pos h3.symm] at hb
            change (n' / 8) % 2 = 1 - (n / 8) % 2 at hb
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hj',
                if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hj', hb, hcast_flip _ (Nat.mod_two_eq_zero_or_one _)]
        · rw [Function.update_of_ne hkj]
          have hkv : k.val ≠ 4 * c.val + j.val % 4 := fun heq => hkj (Fin.ext (heq.trans hj4.symm))
          dsimp [mkVec]
          by_cases hk0 : k.val = 4 * c.val
          · have hb := hbits 0 (by omega); rw [if_neg (by omega)] at hb
            simp only [pow_zero, Nat.div_one] at hb
            rw [if_pos hk0, if_pos hk0, hb]
          · by_cases hk1 : k.val = 4 * c.val + 1
            · have hb := hbits 1 (by omega); rw [if_neg (by omega)] at hb
              simp only [pow_one] at hb
              rw [if_neg hk0, if_pos hk1, if_neg hk0, if_pos hk1, hb]
            · by_cases hk2 : k.val = 4 * c.val + 2
              · have hb := hbits 2 (by omega); rw [if_neg (by omega)] at hb
                change (n' / 4) % 2 = (n / 4) % 2 at hb
                rw [if_neg hk0, if_neg hk1, if_pos hk2, if_neg hk0, if_neg hk1, if_pos hk2, hb]
              · by_cases hk3 : k.val = 4 * c.val + 3
                · have hb := hbits 3 (by omega); rw [if_neg (by omega)] at hb
                  change (n' / 8) % 2 = (n / 8) % 2 at hb
                  rw [if_neg hk0, if_neg hk1, if_neg hk2, if_pos hk3,
                      if_neg hk0, if_neg hk1, if_neg hk2, if_pos hk3, hb]
                · rw [if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3,
                      if_neg hk0, if_neg hk1, if_neg hk2, if_neg hk3]
      have hex_n' : ∃ n' < 16,
          ∀ o < 4, ((n' / 2 ^ o) % 2) = if o = j.val % 4 then 1 - ((n / 2 ^ o) % 2) else (n / 2 ^ o) % 2 := by
        have hstep : ∀ (a : Fin 16) (b : Fin 4), (a.val ^^^ 2 ^ b.val) < 16 ∧
            ∀ (o : Fin 4), (((a.val ^^^ 2 ^ b.val) / 2 ^ o.val) % 2) =
              if o.val = b.val then 1 - ((a.val / 2 ^ o.val) % 2) else (a.val / 2 ^ o.val) % 2 := by
          decide
        have hs := hstep ⟨n, hn16⟩ ⟨j.val % 4, by omega⟩
        exact ⟨n ^^^ 2 ^ (j.val % 4), hs.1, fun o ho => hs.2 ⟨o, ho⟩⟩
      rcases hex_n' with ⟨n', hn'16, hbits⟩
      rw [hflip_nat n' hn'16 hbits]
      by_cases hn'0 : n' = 0
      · rw [hn'0]; exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (by funext k; simp [zeroVec, mkVec]))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨n' - 1, by omega⟩, Finset.mem_univ _, by
          funext k; dsimp only [cubeVec, mkVec]; rw [Nat.sub_add_cancel (by omega : 1 ≤ n')]⟩)
    -- Every fiber of copyPts c mod dropCoord j has size exactly 2, so (B8 j).card = 16 / 2 = 8!
    have hfib2 : ∀ y ∈ B8 j, ((copyPts c).filter fun x => dropCoord j x = y).card = 2 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      let x' := Function.update x j (1 - x j)
      have hx' : x' ∈ copyPts c := hflip x hx
      have hxx' : x' ≠ x := fun h => by
        have h0 := congrFun h j; dsimp [x'] at h0; rw [Function.update_self] at h0
        rcases hbit x hx with hx0 | hx1
        · rw [hx0, sub_zero] at h0; exact one_ne_zero h0
        · rw [hx1, sub_self] at h0; exact zero_ne_one h0
      have hfeq : ((copyPts c).filter fun z => dropCoord j z = dropCoord j x) = {x, x'} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hdz⟩
          by_cases hzj : z j = x j
          · left; funext k
            by_cases hkj : k = j
            · subst hkj; exact hzj
            · have := congrFun hdz k; simpa [dropCoord, hkj] using this
          · right; funext k
            by_cases hkj : k = j
            · subst hkj; dsimp [x']; rw [Function.update_self]
              rcases hbit x hx with hx0 | hx1 <;> rcases hbit z hz with hz0 | hz1 <;>
                simp_all
            · have := congrFun hdz k; dsimp [x']; rw [Function.update_of_ne hkj]; simpa [dropCoord, hkj] using this
        · rintro (rfl | rfl)
          · exact ⟨hx, rfl⟩
          · exact ⟨hx', by funext k; unfold dropCoord; by_cases hkj : k = j <;> simp [x', hkj]⟩
      rw [hfeq, Finset.card_pair hxx'.symm]
    have hsum := Finset.card_eq_sum_card_fiberwise (s := copyPts c) (f := dropCoord j)
      (t := B8 j) (fun _ hx => Finset.mem_image_of_mem _ hx)
    rw [hcopy_card c, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul] at hsum
    omega
  -- Now compute fiber sizes of P on each axis j:
  -- For y ∈ B8 j: if j = 0 ∧ y = zeroVec then fiber size in P is 2 + r, else 2!
  -- For y ∈ P.image (dropCoord j) \ B8 j: fiber size in P is 1!
  have hfib_P : ∀ (j : Fin D),
      (∑ y ∈ B8 j, (P.filter fun x => dropCoord j x = y).card) = if j.val = 0 then 16 + r else 16 := by
    intro j
    let c : Fin p := ⟨j.val / 4, by omega⟩
    -- Which points of P map under dropCoord j into B8 j?
    -- Exactly copyPts c, PLUS P2 when j.val = 0!
    have hpre : (P.filter fun x => dropCoord j x ∈ B8 j) =
        if j.val = 0 then copyPts c ∪ P2 else copyPts c := by
      ext x; simp only [Finset.mem_filter]
      have hdrop_mem : ∀ y ∈ copyPts c, dropCoord j y ∈ B8 j := fun y hy => Finset.mem_image_of_mem _ hy
      constructor
      · rintro ⟨hxP, hdx⟩
        rcases Finset.mem_image.mp hdx with ⟨y, hy, hdy⟩
        have hy_zero_out : ∀ k : Fin D, k.val / 4 ≠ c.val → y k = 0 := by
          intro k hk
          have hcval : c.val = j.val / 4 := rfl
          rw [hcval] at hk
          rcases Finset.mem_union.mp hy with h0 | h1
          · rw [Finset.mem_singleton.mp h0]
          · rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
            dsimp [cubeVec]
            split_ifs with h0 h1 h2 h3
            · omega
            · omega
            · omega
            · omega
            · rfl
        -- Check x ∈ P = P0 ∪ P1 ∪ P2
        rcases Finset.mem_union.mp hxP with hx01 | hx2
        · rcases Finset.mem_union.mp hx01 with hx0 | hx1
          · split_ifs
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0)
            · exact Finset.mem_union_left _ hx0
          · rcases Finset.mem_image.mp hx1 with ⟨⟨c', m⟩, _, rfl⟩
            have hc_eq : c' = c := by
              by_contra hne
              -- cubeVec (c', m) has a nonzero entry at some k in block c' ≠ c (so k ≠ j!), contradicting hdy!
              have hnz : ∃ o : Fin 4, cubeVec (c', m) ⟨4 * c'.val + o.val, by omega⟩ ≠ 0 := by
                have hm : m.val + 1 < 16 := by omega
                by_cases b0 : (m.val + 1) % 2 = 1
                · refine ⟨0, ?_⟩; dsimp [cubeVec]; simp [b0]
                · by_cases b1 : ((m.val + 1) / 2) % 2 = 1
                  · refine ⟨1, ?_⟩; dsimp [cubeVec]; simp [b1]
                  · by_cases b2 : ((m.val + 1) / 4) % 2 = 1
                    · refine ⟨2, ?_⟩; dsimp [cubeVec]; simp [b2]
                    · refine ⟨3, ?_⟩; have b3 : ((m.val + 1) / 8) % 2 = 1 := by omega
                      dsimp [cubeVec]; simp [b3]
              rcases hnz with ⟨o, ho⟩
              let k : Fin D := ⟨4 * c'.val + o.val, by have := c'.isLt; have := o.isLt; omega⟩
              have hcval : c.val = j.val / 4 := rfl
              have hkj : k ≠ j := fun heq => hne (Fin.ext (by
                have hk_eq : 4 * c'.val + o.val = j.val := congrArg Fin.val heq
                have := o.isLt; omega))
              have hkc : k.val / 4 ≠ c.val := fun heq => hne (Fin.ext (by
                have hk_div : (4 * c'.val + o.val) / 4 = c.val := heq
                have := o.isLt; omega))
              have h1 := congrFun hdy k
              rw [dropCoord, dropCoord, Function.update_of_ne hkj, Function.update_of_ne hkj, hy_zero_out k hkc] at h1
              exact ho h1.symm
            subst hc_eq
            have hmem : cubeVec (c, m) ∈ copyPts c :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
            split_ifs
            · exact Finset.mem_union_left _ hmem
            · exact hmem
        · -- x ∈ P2: extraVec t has entry t+2 at coord 0; if j.val ≠ 0, coord 0 is preserved by dropCoord j,
          -- so y ⟨0, _⟩ = t + 2 ≥ 2, impossible since y ∈ copyPts c has entries in {0, 1}!
          rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩
          split_ifs with hj0
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
          · exfalso
            have h0j : (⟨0, by omega⟩ : Fin D) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            have h1 := congrFun hdy ⟨0, by omega⟩
            rw [dropCoord, dropCoord, Function.update_of_ne h0j, Function.update_of_ne h0j] at h1
            have he0 : extraVec t ⟨0, by omega⟩ = ((t.val + 2 : ℕ) : ZMod q) := by simp [extraVec]
            rw [he0] at h1
            have hy0 : y ⟨0, by omega⟩ = 0 ∨ y ⟨0, by omega⟩ = 1 := by
              rcases Finset.mem_union.mp hy with h0 | h1'
              · left; rw [Finset.mem_singleton.mp h0]
              · rcases Finset.mem_image.mp h1' with ⟨m, _, rfl⟩
                dsimp [cubeVec]
                split_ifs
                · rcases Nat.mod_two_eq_zero_or_one (m.val + 1) with hb | hb <;> simp [hb]
                · left; rfl
            have ht_lt : t.val < r := t.isLt
            rcases hy0 with hy0 | hy0
            · have := hcast_inj 0 (t.val + 2) (by omega) (by omega) (by simpa [hy0] using h1)
              omega
            · have := hcast_inj 1 (t.val + 2) (by omega) (by omega) (by simpa [hy0] using h1)
              omega
      · intro hx
        split_ifs at hx with hj0
        · rcases Finset.mem_union.mp hx with h1 | h2
          · exact ⟨hcopy_sub c h1, hdrop_mem x h1⟩
          · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
            refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), ?_⟩
            have hdz : dropCoord j (extraVec t) = dropCoord j zeroVec := by
              funext k; unfold dropCoord
              by_cases hkj : k = j
              · subst hkj; simp
              · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
                have hk0 : k.val ≠ 0 := fun h => hkj (Fin.ext (h.trans hj0.symm))
                simp [extraVec, zeroVec, hk0]
            rw [hdz]; exact hdrop_mem zeroVec (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        · exact ⟨hcopy_sub c hx, hdrop_mem x hx⟩
    have hsum_eq : ∑ y ∈ B8 j, (P.filter fun x => dropCoord j x = y).card =
        (P.filter fun x => dropCoord j x ∈ B8 j).card :=
      sum_filter_eq_card_filter_mem P (B8 j) (dropCoord j)
    rw [hsum_eq, hpre]
    split_ifs with hj0
    · have hd : Disjoint (copyPts c) P2 := hdisj012.mono_left fun x hx => by
        rcases Finset.mem_union.mp hx with h0 | h1
        · exact Finset.mem_union_left _ h0
        · rcases Finset.mem_image.mp h1 with ⟨m, _, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (c, m)))
      rw [Finset.card_union_of_disjoint hd, hcopy_card c,
        Finset.card_image_of_injective _ hextra_inj, Finset.card_fin]
    · exact hcopy_card c
  -- Every fiber outside B8 j has size 1 (since all points outside copyPts c ∪ P2 are in other blocks c' ≠ c,
  -- so coordinate j is 0 on them, hence dropCoord j is the identity on them!)
  have houtside_card : ∀ j : Fin D, ((P.image (dropCoord j)) \ B8 j).card =
      P.card - (if j.val = 0 then 16 + r else 16) := by
    intro j
    let T_out := P.filter fun x => dropCoord j x ∉ B8 j
    have himg_eq : (P.image (dropCoord j)) \ B8 j = T_out.image (dropCoord j) := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_image, T_out, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
    have hzero_out : ∀ x ∈ P, dropCoord j x ∉ B8 j → x j = 0 := by
      intro x hxP hxnot
      rcases Finset.mem_union.mp hxP with hx01 | hx2
      · rcases Finset.mem_union.mp hx01 with hx0 | hx1
        · rw [Finset.mem_singleton.mp hx0]
        · rcases Finset.mem_image.mp hx1 with ⟨⟨c', m⟩, _, rfl⟩
          have hcne : c'.val ≠ j.val / 4 := fun h => hxnot (Finset.mem_image_of_mem _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by
              have hc' : (⟨j.val / 4, by omega⟩ : Fin p) = c' := Fin.ext h.symm
              rw [hc']⟩)))
          dsimp [cubeVec]; split_ifs with h0 h1 h2 h3
          · omega
          · omega
          · omega
          · omega
          · rfl
      · rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩
        have hjne : j.val ≠ 0 := fun h => hxnot (by
          have hdz : dropCoord j (extraVec t) = dropCoord j zeroVec := by
            funext k; unfold dropCoord; by_cases hkj : k = j
            · subst hkj; simp
            · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
              simp [extraVec, zeroVec, show k.val ≠ 0 from fun hk0 => hkj (Fin.ext (hk0.trans h.symm))]
          rw [hdz]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        simp [extraVec, hjne]
    have hinj_out : Set.InjOn (dropCoord j) (↑T_out : Set (Fin D → ZMod q)) := by
      intro x hx y hy hxy
      have hx0 : x j = 0 := hzero_out x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1 (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy0 : y j = 0 := hzero_out y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      funext k; by_cases hkj : k = j
      · subst hkj; exact hx0.trans hy0.symm
      · have := congrFun hxy k; simpa [dropCoord, hkj] using this
    rw [himg_eq, Finset.card_image_of_injOn hinj_out]
    have hsplit := Finset.card_filter_add_card_filter_not (s := P) (p := fun x => dropCoord j x ∈ B8 j)
    have hsum_in : (P.filter fun x => dropCoord j x ∈ B8 j).card = if j.val = 0 then 16 + r else 16 := by
      rw [← sum_filter_eq_card_filter_mem P (B8 j) (dropCoord j), hfib_P j]
    dsimp [T_out]; omega
  -- Since ℓ - 8 ≤ ℓ² - 16 - r, pick ℓ - 8 additional singleton fibers from (P.image (dropCoord j)) \ B8 j!
  have hex_extra : ∀ j : Fin D, ∃ E : Finset (Fin D → ZMod q),
      E ⊆ (P.image (dropCoord j)) \ B8 j ∧ E.card = ℓ - 8 := fun j => by
    apply Finset.exists_subset_card_eq
    rw [houtside_card j, hP_card]
    have hℓ_le : ℓ + 8 + r ≤ ℓ ^ 2 := by nlinarith
    split_ifs <;> omega
  choose E hE_sub hE_card using hex_extra
  let cfg : CoordConfig (ZMod q) D ℓ (ℓ ^ 2) := {
    P := P
    hP_card := hP_card
    chosen := fun j => B8 j ∪ E j
    hchosen_card := fun j => by
      have hd : Disjoint (B8 j) (E j) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        exact (Finset.mem_sdiff.mp (hE_sub j hy2)).2 hy1
      rw [Finset.card_union_of_disjoint hd, hB8_card j, hE_card j]; omega
  }
  refine ⟨cfg, ?_, fun x _ => ⟨Nat.zero_le _, le_trans (Finset.card_filter_le _ _) (by simp)⟩⟩
  -- Compute cfg.totalCovered = ∑ j, (P.filter (dropCoord j x ∈ B8 j ∪ E j)).card = D * ℓ + G
  unfold CoordConfig.totalCovered CoordConfig.hitAxes
  have hswap : ∑ x ∈ P, (Finset.univ.filter fun j : Fin D => dropCoord j x ∈ cfg.chosen j).card =
      ∑ j : Fin D, (P.filter fun x => dropCoord j x ∈ cfg.chosen j).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  change ∑ x ∈ P, (Finset.univ.filter fun j : Fin D => dropCoord j x ∈ cfg.chosen j).card = D * ℓ + G
  rw [hswap]
  have hper_j : ∀ j : Fin D, (P.filter fun x => dropCoord j x ∈ cfg.chosen j).card =
      (if j.val = 0 then 16 + r else 16) + (ℓ - 8) := by
    intro j
    have hdisj_f : Disjoint (P.filter fun x => dropCoord j x ∈ B8 j) (P.filter fun x => dropCoord j x ∈ E j) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hE_sub j (Finset.mem_filter.mp hx2).2)).2 (Finset.mem_filter.mp hx1).2
    have hunion : (P.filter fun x => dropCoord j x ∈ cfg.chosen j) =
        (P.filter fun x => dropCoord j x ∈ B8 j) ∪ (P.filter fun x => dropCoord j x ∈ E j) := by
      ext x; simp [cfg, Finset.mem_filter, Finset.mem_union, and_or_left]
    rw [hunion, Finset.card_union_of_disjoint hdisj_f]
    have h1 : (P.filter fun x => dropCoord j x ∈ B8 j).card = if j.val = 0 then 16 + r else 16 := by
      rw [← hfib_P j]
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := P.filter fun x => dropCoord j x ∈ B8 j) (f := dropCoord j) (t := B8 j)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
      rw [hcard]; apply Finset.sum_congr rfl; intro y hy; congr 1; ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hx, _⟩, hdy⟩ => ⟨hx, hdy⟩, fun ⟨hx, hdy⟩ => ⟨⟨hx, hdy ▸ hy⟩, hdy⟩⟩
    have h2 : (P.filter fun x => dropCoord j x ∈ E j).card = ℓ - 8 := by
      -- dropCoord j maps (P.filter (dropCoord j x ∈ E j)) bijectively onto E j!
      have himg : (P.filter fun x => dropCoord j x ∈ E j).image (dropCoord j) = E j := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hye⟩, rfl⟩; exact hye
        · intro hyE
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (hE_sub j hyE)).1 with ⟨x, hxP, rfl⟩
          exact ⟨x, ⟨hxP, hyE⟩, rfl⟩
      have hinj : Set.InjOn (dropCoord j) (↑(P.filter fun x => dropCoord j x ∈ E j) : Set (Fin D → ZMod q)) := by
        intro x hx y hy hxy
        have hnot1 : dropCoord j x ∉ B8 j := (Finset.mem_sdiff.mp (hE_sub j (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)).2
        have hnot2 : dropCoord j y ∉ B8 j := (Finset.mem_sdiff.mp (hE_sub j (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)).2
        have hzero_out2 : ∀ x ∈ P, dropCoord j x ∉ B8 j → x j = 0 := by
          intro x hxP hxnot
          rcases Finset.mem_union.mp hxP with hx01 | hx2
          · rcases Finset.mem_union.mp hx01 with hx0 | hx1
            · rw [Finset.mem_singleton.mp hx0]
            · rcases Finset.mem_image.mp hx1 with ⟨⟨c', m⟩, _, rfl⟩
              have hcne : c'.val ≠ j.val / 4 := fun h => hxnot (Finset.mem_image_of_mem _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by
                  have hc' : (⟨j.val / 4, by omega⟩ : Fin p) = c' := Fin.ext h.symm
                  rw [hc']⟩)))
              dsimp [cubeVec]; split_ifs with h0 h1 h2 h3
              · omega
              · omega
              · omega
              · omega
              · rfl
          · rcases Finset.mem_image.mp hx2 with ⟨t, _, rfl⟩
            have hjne : j.val ≠ 0 := fun h => hxnot (by
              have hdz : dropCoord j (extraVec t) = dropCoord j zeroVec := by
                funext k; unfold dropCoord; by_cases hkj : k = j
                · subst hkj; simp
                · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
                  simp [extraVec, zeroVec, show k.val ≠ 0 from fun hk0 => hkj (Fin.ext (hk0.trans h.symm))]
              rw [hdz]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
            simp [extraVec, hjne]
        have hx0 : x j = 0 := hzero_out2 x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1 hnot1
        have hy0 : y j = 0 := hzero_out2 y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hnot2
        funext k; by_cases hkj : k = j
        · subst hkj; exact hx0.trans hy0.symm
        · have := congrFun hxy k; simpa [dropCoord, hkj] using this
      rw [← Finset.card_image_of_injOn hinj, himg, hE_card j]
    rw [h1, h2]
  rw [Finset.sum_congr rfl (fun j _ => hper_j j), Finset.sum_add_distrib]
  have hsum1 : (∑ j : Fin D, if j.val = 0 then 16 + r else 16) = 16 * D + r := by
    have hsplit : ∀ j : Fin D, (if j.val = 0 then 16 + r else 16) = 16 + (if j = ⟨0, by omega⟩ then r else 0) := by
      intro j; by_cases h : j.val = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext h
        simp [h, hj]
      · have hj : j ≠ ⟨0, by omega⟩ := fun heq => h (congrArg Fin.val heq)
        simp [h, hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp [D, G]
  have hmul : 4 * p * ℓ = 4 * p * (ℓ - 8) + 32 * p := by
    have : ℓ = (ℓ - 8) + 8 := by omega
    conv_lhs => rw [this]
    ring
  omega

end LargeEllWitness

/-! ### Theorem 1 (`thm:a2-dichotomy`): Complete Statement -/

section Theorem1

/-- **Theorem 1 (`thm:a2-dichotomy`), Part 1 (`ℓ = 3, a = 2`)**:
For every `0 < R < 1/2`, `rhoStar R 3 2 = Phi 3 2 R = 2/3 - 4/3 * R`, and for every
`0 < ε < Phi 3 2 R`, `s ≥ max 15 (3 + ⌈4R / ε⌉)` guarantees `(Phi 3 2 R - ε, 3, 8)`-list-recoverability. -/
theorem theorem_a2_dichotomy_part1 {R : ℝ} (hR0 : 0 < R) (hR : R < 1 / 2) :
    rhoStar R 3 2 = Phi 3 2 R ∧ Phi 3 2 R = 2 / 3 - 4 / 3 * R ∧
    (∀ (ε : ℝ), 0 < ε → ε < Phi 3 2 R →
      ∀ (s n : ℕ), 15 ≤ s → (3 : ℝ) + 4 * R / ε ≤ (s : ℝ) →
        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
          ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α →
          IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α (Phi 3 2 R - ε) 3 8) :=
  ⟨rhoStar_3_2_eq_Phi hR0 hR, by unfold Phi; ring,
    fun ε hε0 hε s n hs15 hs_eps F _ _ _ γ α hV =>
      theorem_redundancy_dual_fold_32 hR0 hR hε0 hε hs15 hs_eps hV⟩

/-- **Theorem 1 (`thm:a2-dichotomy`), Part 2 (`ℓ = 4, 5, 6, 7`)**:
Explicit coordinate-axis converses strictly below `Phi ℓ 2 R` for `ℓ ∈ {4, 5, 6, 7}`
(plus the `(4, 2)` extension to `(0, 1/6)` from Theorem 6). -/
theorem theorem_a2_dichotomy_part2_small :
    (∀ R : ℝ, 0 < R → R < 4 / 71 →
      rhoStar R 4 2 ≤ 3 / 4 - 25 / 16 * R ∧ 3 / 4 - 25 / 16 * R = Phi 4 2 R - 1 / 16 * R) ∧
    (∀ R : ℝ, 0 < R → R < 1 / 6 → rhoStar R 4 2 < Phi 4 2 R) ∧
    (∀ R : ℝ, 0 < R → R < 5 / 184 →
      rhoStar R 5 2 ≤ 4 / 5 - 41 / 25 * R ∧ 4 / 5 - 41 / 25 * R = Phi 5 2 R - 1 / 25 * R) ∧
    (∀ R : ℝ, 0 < R → R < 3 / 131 →
      rhoStar R 6 2 ≤ 5 / 6 - 31 / 18 * R ∧ 5 / 6 - 31 / 18 * R = Phi 6 2 R - 1 / 18 * R) ∧
    (∀ R : ℝ, 0 < R → R < 7 / 501 →
      rhoStar R 7 2 ≤ 6 / 7 - 87 / 49 * R ∧ 6 / 7 - 87 / 49 * R = Phi 7 2 R - 3 / 49 * R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR0 hR
    have h := lemma_coord_converse_asymp 6 4 2 25 6 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) R hR0 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) ⟨3, coordConfig_of_fin (by omega) pts4 pts4_inj ch4 pts4_tot pts4_bounds⟩
    refine ⟨by norm_num at h; linarith, by unfold Phi; ring⟩
  · intro R hR0 hR; exact (theorem_converses_42 R hR0 hR).2.2
  · intro R hR0 hR
    have h := lemma_coord_converse_asymp 9 5 2 41 9 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) R hR0 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) ⟨3, coordConfig_of_fin (by omega) pts5 pts5_inj ch5 pts5_tot pts5_bounds⟩
    refine ⟨by norm_num at h; linarith, by unfold Phi; ring⟩
  · intro R hR0 hR
    have h := lemma_coord_converse_asymp 9 6 2 62 9 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) R hR0 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) ⟨4, coordConfig_of_fin (by omega) pts6 pts6_inj ch6 pts6_tot pts6_bounds⟩
    refine ⟨by norm_num at h; linarith, by unfold Phi; ring⟩
  · intro R hR0 hR
    have h := lemma_coord_converse_asymp 12 7 2 87 12 0 (by omega) (by omega) (by omega)
      (by omega) (by omega) R hR0 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) ⟨5, coordConfig_of_fin (by omega) pts7 pts7_inj ch7 pts7_tot pts7_bounds⟩
    refine ⟨by norm_num at h; linarith, by unfold Phi; ring⟩

/-- **Theorem 1 (`thm:a2-dichotomy`), Part 2 (general `ℓ ≥ 8`)**:
For every `ℓ ≥ 8`, there exists `R₀(ℓ) > 0` such that for all `0 < R < R₀(ℓ)`,
`rhoStar R ℓ 2 ≤ 1 - 1/ℓ - (32ℓ² - 270)/(15ℓ²) * R < Phi ℓ 2 R`. -/
theorem theorem_a2_dichotomy_part2_large (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, 0 < R → R < R₀ →
      rhoStar R ℓ 2 ≤ 1 - 1 / (ℓ : ℝ) - (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) * R ∧
      1 - 1 / (ℓ : ℝ) - (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) * R < Phi ℓ 2 R := by
  let p := (ℓ ^ 2 - 1) / 15
  let r := (ℓ ^ 2 - 1) % 15
  let D := 4 * p
  let G := 32 * p + r
  have hℓ2_ge : 64 ≤ ℓ ^ 2 := by nlinarith
  have hp_ge4 : 4 ≤ p := by dsimp [p]; omega
  have hr_lt : r < 15 := Nat.mod_lt _ (by omega)
  have hM_eq : ℓ ^ 2 = 1 + 15 * p + r := by
    have := Nat.div_add_mod (ℓ ^ 2 - 1) 15; dsimp [p, r]; omega
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  have hmax : D * ℓ + G ≤ ℓ ^ 2 * D := by
    have hℓ_sq : ℓ + 9 ≤ ℓ ^ 2 := by nlinarith
    have hr_le : r ≤ 4 * p := by omega
    have hmul : 4 * p * (ℓ + 9) ≤ 4 * p * ℓ ^ 2 := Nat.mul_le_mul_left _ hℓ_sq
    dsimp [D, G]; nlinarith
  have hden1_pos : (0 : ℝ) < ((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) - (G : ℝ) := by
    have hlt : G < ℓ ^ 2 * D := by
      have : 1 ≤ D * ℓ := by nlinarith
      omega
    have hlt_r : (G : ℝ) < ((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hlt
    linarith
  have hden2_pos : (0 : ℝ) < ((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) + (G : ℝ) := by positivity
  let R₀ := min ((ℓ : ℝ) / (((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) - (G : ℝ)))
    (min (((ℓ ^ 2 - ℓ : ℕ) : ℝ) / (((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) + (G : ℝ)))
      (((ℓ ^ 2 - ℓ : ℕ) : ℝ) / ((G : ℝ) + 1)))
  have hR₀_pos : 0 < R₀ := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have h2 : (0 : ℝ) < ((ℓ ^ 2 - ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (by nlinarith : ℓ < ℓ ^ 2)
    dsimp [R₀]
    exact lt_min (div_pos h1 hden1_pos) (lt_min (div_pos h2 hden2_pos) (div_pos h2 (by positivity)))
  refine ⟨R₀, hR₀_pos, fun R hR0 hR => ?_⟩
  have hR1 : R < (ℓ : ℝ) / (((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) - (G : ℝ)) := lt_of_lt_of_le hR (min_le_left _ _)
  have hR2 : R < ((ℓ ^ 2 - ℓ : ℕ) : ℝ) / (((ℓ ^ 2 : ℕ) : ℝ) * (D : ℝ) + (G : ℝ) - ((ℓ ^ 2 : ℕ) : ℝ) * ((0 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using lt_of_lt_of_le hR (le_trans (min_le_right _ _) (min_le_left _ _))
  have hR3 : R < ((ℓ ^ 2 - ℓ : ℕ) : ℝ) / ((G : ℝ) + 1) :=
    lt_of_lt_of_le hR (le_trans (min_le_right _ _) (min_le_right _ _))
  have hU_nn : 0 ≤ 1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ 2 : ℕ) : ℝ) := by
    have hGR : (G : ℝ) * R < ((ℓ ^ 2 - ℓ : ℕ) : ℝ) := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (G : ℝ) + 1)).mp hR3
      nlinarith
    have hcast : ((ℓ ^ 2 - ℓ : ℕ) : ℝ) = ((ℓ ^ 2 : ℕ) : ℝ) - (ℓ : ℝ) := by
      rw [Nat.cast_sub (by nlinarith : ℓ ≤ ℓ ^ 2)]
    rw [sub_nonneg, div_le_one (by exact_mod_cast (by omega : 0 < ℓ ^ 2))]
    linarith
  have hcc := lemma_coord_converse_asymp D ℓ 2 G D 0 hD_pos (by omega) (by omega)
    hmax (by simp) R hR0 hR1 hR2 hU_nn ⟨17, exists_a2_coordConfig_large ℓ hℓ⟩
  -- Compare G / ℓ² ≥ (32ℓ² - 270) / (15ℓ²) > 2(ℓ - 1)/ℓ
  have hG_lb : 32 * (ℓ : ℝ) ^ 2 - 270 ≤ 15 * (G : ℝ) := by
    have hnat : 32 * ℓ ^ 2 ≤ 15 * G + 270 := by
      dsimp [G]; omega
    have hreal : (32 : ℝ) * (ℓ : ℝ) ^ 2 ≤ 15 * (G : ℝ) + 270 := by exact_mod_cast hnat
    linarith
  have hℓ_r : (8 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
  have h1 : 1 - ((ℓ : ℝ) + (G : ℝ) * R) / ((ℓ ^ 2 : ℕ) : ℝ) ≤
      1 - 1 / (ℓ : ℝ) - (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) * R := by
    push_cast
    have hsplit : 1 - ((ℓ : ℝ) + (G : ℝ) * R) / (ℓ : ℝ) ^ 2 = 1 - 1 / (ℓ : ℝ) - (G : ℝ) / (ℓ : ℝ) ^ 2 * R := by
      field_simp; ring
    rw [hsplit]
    have hdiv : (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) ≤ (G : ℝ) / (ℓ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hℓ2_pos]; nlinarith
    nlinarith
  have h2 : 1 - 1 / (ℓ : ℝ) - (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) * R < Phi ℓ 2 R := by
    have hPhi_eq : Phi ℓ 2 R = 1 - 1 / (ℓ : ℝ) - (2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) / (ℓ : ℝ) ^ 2 * R := by
      unfold Phi; push_cast; field_simp; ring
    rw [hPhi_eq]
    have hgt : (2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) / (ℓ : ℝ) ^ 2 < (32 * (ℓ : ℝ) ^ 2 - 270) / (15 * (ℓ : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ hℓ2_pos (by positivity)]
      have hsub : (2 * (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) * 15 < 32 * (ℓ : ℝ) ^ 2 - 270 := by nlinarith
      nlinarith
    nlinarith
  exact ⟨le_trans hcc h1, h2⟩

end Theorem1

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
