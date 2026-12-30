import InfoTheory.PaperProofs.StationarySecretKeySupport.Refresh

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! A snapshot of a batch. No target is ever read by a terminal. -/
variable {J : Source} {n b : ℕ} (B : Block J n)

abbrev Raw := (Fin n → Letter J) × Vec J B.r
abbrev Input := Letter J × Vec J B.r
abbrev Deck (b : ℕ) := (Fin b → Raw B) × (Fin B.rounds → Letter J)
abbrev Snapshot (b : ℕ) := (Fin b → Sample B) × (Fin B.rounds → Letter J)
abbrev Phase (b : ℕ) := Fin (n*b+B.rounds+1)
abbrev Point (b : ℕ) := Phase B b × Deck B b

def trim (w : Snapshot B b) : Deck B b := (fun a => (w.1 a).1,w.2)
def stamp (d : Raw B) : Sample B := (d,⟨0,B.hk⟩)
def coinsLaw := piProdDist B.coins
def innovation := J.P.prod (coinsLaw B)
def rawLaw := (iidDist J.P n).prod (coinsLaw B)
def drawDeck (b : ℕ) := (iidDist (rawLaw B) b).prod (iidDist J.P B.rounds)
def snapshots (b : ℕ) := (iidDist B.trial b).prod (iidDist J.P B.rounds)

theorem trim_law (b : ℕ) : (snapshots B b).map (trim B) = drawDeck B b := by
  change ((iidDist B.trial b).prod _).map (fun w => (copies b Prod.fst w.1,w.2)) = _
  rw [push_fresh,copies_map,B.marginal]
  rfl

def whenRead (a : Fin b) (j : Fin n) : ℕ := (finProdFinEquiv (j,a)).val
theorem read_lt (a : Fin b) (j : Fin n) : whenRead a j < n*b := (finProdFinEquiv (j,a)).isLt

def pickCoin (j : Fin n) : Exchange (coinsLaw B) (coinsLaw B) :=
  if j.val = 0 then exchange _ else idle _ _

def replaceInput (b : ℕ) (k : ℕ) : Exchange (drawDeck B b) (innovation B) :=
  if h : k < n*b then
    let d := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*b))
    exLeft (exIndex d.2 (exProd (exIndex d.1 (exchange J.P)) (pickCoin B d.1))) _
  else if g : k - n*b < B.rounds then
    exRight _ (exInput (exIndex ⟨k-n*b,g⟩ (exchange J.P)) _)
  else idle _ _

def freshDeck (k : ℕ) (w : Deck B b) (u : Input B) : Deck B b :=
  ((replaceInput B b k).run (w,u)).1

theorem replace_law (b k : ℕ) :
    ((drawDeck B b).prod (innovation B)).map
      (fun w => freshDeck B k w.1 w.2) = drawDeck B b :=
  exchange_law (replaceInput B b k)

theorem at_read (w : Deck B b) (u : Input B) (k : ℕ) (a : Fin b) (j : Fin n) :
    ((freshDeck B k w u).1 a).1 j =
      if whenRead a j = k then u.1 else (w.1 a).1 j := by
  by_cases h : k < n*b
  · let d := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*b))
    have e : whenRead a j = k ↔ j = d.1 ∧ a = d.2 := by
      change (finProdFinEquiv (j,a)).val = k ↔ _
      have t : (finProdFinEquiv (j,a)).val = k ↔ (j,a) = d := by
        rw [← finProdFinEquiv.apply_eq_iff_eq]
        simp only [d,Equiv.apply_symm_apply,Fin.ext_iff]
      rw [t, Prod.ext_iff]
    simp only [e]
    simp only [freshDeck, replaceInput, h, ↓reduceDIte, exLeft, exIndex, exProd, exchange]
    by_cases g : a = d.2
    · subst a
      simp [d,Function.update_apply]
    · simp [d] at g; simp [g,d]
  · have t : whenRead a j ≠ k := by have := read_lt a j; omega
    simp only [freshDeck, replaceInput, h, ↓reduceDIte, t, ↓reduceIte]
    by_cases v : k - n*b < B.rounds <;> simp only [v,↓reduceDIte] <;> rfl

theorem at_coin (w : Deck B b) (u : Input B) (k : ℕ) (a : Fin b) (j : Fin n) (hj : j.val = 0) :
    ((freshDeck B k w u).1 a).2 =
      if whenRead a j = k then u.2 else (w.1 a).2 := by
  by_cases h : k < n*b
  · let d := finProdFinEquiv.symm (⟨k,h⟩ : Fin (n*b))
    have e : whenRead a j = k ↔ d.1.val = 0 ∧ a = d.2 := by
      have t : (finProdFinEquiv (j,a)).val = k ↔ (j,a) = d := by
        rw [← finProdFinEquiv.apply_eq_iff_eq]
        simp only [d,Equiv.apply_symm_apply,Fin.ext_iff]
      rw [whenRead,t,Prod.ext_iff]
      simp [Fin.ext_iff,hj,eq_comm]
    simp only [e]
    simp only [freshDeck, replaceInput, h, ↓reduceDIte, exLeft, exIndex, exProd, exchange]
    by_cases g : a = d.2
    · subst a
      by_cases v : d.1.val = 0
      · simp [d] at v ⊢; simp [pickCoin,v,exchange]
      · simp [d] at v ⊢; simp [pickCoin,not_lt.mpr v.2,v.1,idle]
    · simp [d] at g; simp [g,d]
  · have t : whenRead a j ≠ k := by have := read_lt a j; omega
    simp only [freshDeck, replaceInput, h, ↓reduceDIte, t, ↓reduceIte]
    by_cases v : k - n*b < B.rounds <;> simp only [v,↓reduceDIte] <;> rfl

theorem past_collection (w : Deck B b) (u : Input B) (k : ℕ) (h : n*b ≤ k) :
    (freshDeck B k w u).1 = w.1 := by
  simp only [freshDeck, replaceInput, not_lt.mpr h, ↓reduceDIte]
  by_cases v : k - n*b < B.rounds <;> simp only [v,↓reduceDIte] <;> rfl

theorem at_extra (w : Deck B b) (u : Input B) (k : ℕ) (t : Fin B.rounds) (h : n*b ≤ k) :
    (freshDeck B k w u).2 t = if n*b+t.val = k then u.1 else w.2 t := by
  simp only [freshDeck, replaceInput, not_lt.mpr h, ↓reduceDIte]
  by_cases ht : k - n*b < B.rounds
  · simp only [ht,↓reduceDIte,exRight,exInput,exIndex,exchange,Function.update_apply,Fin.ext_iff]
    split <;> split <;> first | rfl | omega
  · simp [ht,idle,show n*b+t.val ≠ k by omega]

theorem sample_prefix (w : Sample B) (i : ℕ) (j : ℕ) (h : i ≤ j) (a : Fin i) :
    transcript B w j (Fin.castLE h a) = transcript B w i a := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [transcript]
    simp only [Fin.val_castLE,show a.val < j from a.isLt.trans_le h, ↓reduceDIte]
    exact ih

theorem sample_send (w : Sample B) (t : Fin B.rounds) (i : Fin J.m) :
    transcript B w B.rounds t i =
      B.send t.val i (data B i w) (w.1.2 i) (transcript B w t.val) := by
  have e := sample_prefix B w (t.val+1) B.rounds t.isLt (Fin.last t.val)
  have h : Fin.castLE t.isLt (Fin.last t.val) = t := rfl
  rw [h] at e
  rw [e,transcript]
  simp

theorem sample_same (x : Sample B) (t : ℕ) :
    transcript B (stamp B x.1) t = transcript B x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [transcript,transcript,ih]
    rfl

theorem estimate_same (x : Sample B) (i : Fin J.m) :
    estimate B i (stamp B x.1) = estimate B i x := by
  unfold estimate
  rw [sample_same]
  rfl

def wires (w : Deck B b) (t : Fin B.rounds) (a : Fin b) :=
  transcript B (stamp B (w.1 a)) B.rounds t

def talk (k : ℕ) (w : Deck B b) (i : Fin J.m) : Fin b → Option (Fin B.f) :=
  if h : n*b ≤ k ∧ k < n*b+B.rounds then
    fun a => some (wires B w ⟨k-n*b,by omega⟩ a i)
  else fun _ => none

theorem talk_at (w : Deck B b) (t : Fin B.rounds) (i : Fin J.m) (a : Fin b) :
    talk B (n*b+t.val) w i a = some (wires B w t a i) := by
  simp [talk,t.isLt]

theorem talk_agree (k : ℕ) (w v : Deck B b)
    (h : ∀ t : Fin B.rounds, n*b+t.val = k → wires B w t = wires B v t) :
    talk B k w = talk B k v := by
  unfold talk
  by_cases g : n*b ≤ k ∧ k < n*b+B.rounds
  · have t := h ⟨k-n*b,by omega⟩ (by simp; omega)
    simp only [g,t]
  · simp [g]

theorem fresh_wires (w : Deck B b) (u : Input B) (k : ℕ) (h : n*b ≤ k) :
    wires B (freshDeck B k w u) = wires B w := by
  unfold wires
  rw [past_collection _ _ _ _ h]

run_cmd do
  for result in #[``trim_law,
      ``read_lt,
      ``replace_law,
      ``at_read,
      ``at_coin,
      ``past_collection,
      ``at_extra,
      ``sample_prefix,
      ``sample_send,
      ``sample_same,
      ``estimate_same,
      ``talk_at,
      ``talk_agree,
      ``fresh_wires] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
