import InfoTheory.PaperProofs.StationarySecretKeySupport.Refresh

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey


/-! A uniform upper bound, needed to take real suprema and real liminfs.
Give both sides of a cut the entire source block. Only the private seeds
are separate. Discussion cannot increase conditional mutual information. -/
variable {Ω A B C D V : Type} [Fintype Ω] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [Fintype V] (p : ProbDist Ω)

def cut (x : Ω → A) (y : Ω → B) (z : Ω → C) :=
  HC p x z - HC p x (y ⊙ z)

theorem HC_same (x : Ω → A) {y : Ω → B} {z : Ω → C} (h : Knows y z) (g : Knows z y) :
    HC p x y = HC p x z := le_antisymm (HC_mono p x h) (HC_mono p x g)

theorem cut_swap (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    cut p x y z = cut p y x z := by
  have e : H p (x ⊙ y ⊙ z) = H p (y ⊙ x ⊙ z) := by
    apply H_eq
    intro i j
    simp only [pair,Prod.mk.injEq]
    tauto
  unfold cut HC
  rw [e]
  ring

theorem cut_view (x : Ω → A) (y : Ω → B) {z : Ω → C} {w : Ω → D}
    (h : Knows z w) (g : Knows w z) : cut p x y z = cut p x y w := by
  unfold cut
  rw [HC_same p x h g]
  congr 1
  apply HC_same <;> intro i j e
  · exact Prod.ext (Prod.mk.inj e).1 (h i j (Prod.mk.inj e).2)
  · exact Prod.ext (Prod.mk.inj e).1 (g i j (Prod.mk.inj e).2)

theorem cut_local (x : Ω → A) (y : Ω → B) (z : Ω → C) (w : Ω → D)
    (h : Knows (y ⊙ z) w) : cut p x w z ≤ cut p x y z := by
  apply sub_le_sub_left
  exact HC_mono _ _ fun i j e => Prod.ext (h i j e) (Prod.mk.inj e).2

theorem cut_publish (x : Ω → A) (y : Ω → B) (z : Ω → C) (w : Ω → D)
    (h : Knows (y ⊙ z) w) : cut p x y (w ⊙ z) ≤ cut p x y z := by
  apply sub_le_sub (HC_more _ _ _ _)
  apply HC_mono
  intro i j e
  exact Prod.ext (Prod.mk.inj e).1 (Prod.ext (h i j e) (Prod.mk.inj e).2)

theorem cut_round (x : Ω → A) (y : Ω → B) (z : Ω → C) (a : Ω → D) (b : Ω → V)
    (ha : Knows (x ⊙ z) a) (hb : Knows (y ⊙ z) b) :
    cut p x y (b ⊙ a ⊙ z) ≤ cut p x y z := by
  have g : Knows (y ⊙ a ⊙ z) b := by
    intro i j e
    exact hb i j (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2)
  refine (cut_publish p x y _ _ g).trans ?_
  rw [cut_swap,cut_swap p x y z]
  exact cut_publish p y x z a ha

theorem cut_output (x : Ω → A) (y : Ω → B) (z : Ω → C) (a b : Ω → D) (w : Ω → V)
    (ha : Knows (x ⊙ z) a) (hb : Knows (y ⊙ z) b) (hw : Knows w z) :
    HC p a w - HC p a b ≤ cut p x y z := by
  have t : HC p a w - HC p a b ≤ cut p a b z :=
    sub_le_sub (HC_mono _ _ hw) (HC_mono _ _ fun _ _ h => congrArg Prod.fst h)
  refine (t.trans (cut_local p a y z b hb)).trans ?_
  rw [cut_swap,cut_swap p x y z]
  exact cut_local p y x z a ha

def exchangeCoin {m : ℕ} (c : Fin m → ProbDist A) (j : Fin m) :
    Exchange (piProdDist c) (c j) where
  run x := (Function.update x.1 j x.2, x.1 j)
  undo := by
    rintro ⟨a,b⟩
    simp
  weight := by
    rintro ⟨a,b⟩
    simp only [piProdDist]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => (c i).pmf (a i)) (Finset.mem_univ j),
      Function.update_self,mul_right_comm,mul_comm ((c j).pmf b),mul_right_comm]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

def others {m : ℕ} (j : Fin m) (c : Fin m → A) (i : Fin m) : Option A :=
  if i = j then none else some (c i)

omit [Fintype A] in
theorem others_eq {m : ℕ} (j : Fin m) (c d : Fin m → A) :
    others j c = others j d ↔ ∀ i, i ≠ j → c i = d i := by
  constructor
  · intro h i e
    simpa [others,e] using congrFun h i
  · intro h
    funext i
    by_cases e : i = j <;> simp [others,e,h]


theorem plus_coin {m : ℕ} (c : Fin m → ProbDist A) (j : Fin m)
    (x : Ω × (Fin m → A) → B)
    (h : ∀ v u a, x (v,Function.update u j a) = x (v,u)) :
    H (p.prod (piProdDist c)) (x ⊙ fun w => w.2 j) =
       H (p.prod (piProdDist c)) x + shannonEntropy (c j) := by
  let g := exRight p (exchangeCoin c j)
  have t : (x ⊙ fun w => w.2 j) ∘ (Prod.fst ∘ g.run) = (liftPast x ⊙ Prod.snd) := by
    funext w
    simp [g,exRight,exchangeCoin,h,pair,liftPast]
  rw [← H_fresh,← t,H_transport,exchange_law]

def leftData {m : ℕ} (j : Fin m) (w : Ω × (Fin m → A)) := (w.1, w.2 j)
def rightData {m : ℕ} (j : Fin m) (w : Ω × (Fin m → A)) := (w.1, others j w.2)

theorem initial_info {m : ℕ} (c : Fin m → ProbDist A) (j : Fin m) :
    H (p.prod (piProdDist c)) (leftData j) -
    HC (p.prod (piProdDist c)) (leftData j) (rightData j) = shannonEntropy p := by
  have e := plus_coin p c j Prod.fst (fun _ _ _ => rfl)
  change H (p.prod (piProdDist c)) (leftData j) = _ at e
  have g := plus_coin p c j (rightData j) (by
    intro v u a
    exact Prod.ext rfl ((others_eq _ _ _).mpr fun i hi => Function.update_of_ne hi _ _))
  have t : H (p.prod (piProdDist c)) (leftData j ⊙ rightData j) =
      H (p.prod (piProdDist c)) (rightData j ⊙ fun w => w.2 j) := by
    apply H_eq
    intro v w
    simp only [pair,leftData,rightData,Prod.mk.injEq]
    tauto
  rw [HC,t,g,e,H,push_fst]
  ring

variable {J : Source} {n : ℕ} (B₀ : Block J n)

def west := leftData J.ref ∘ (Prod.fst : Sample B₀ → _)
def east := rightData J.ref ∘ (Prod.fst : Sample B₀ → _)
def cutHistory (t : ℕ) (w : Sample B₀) := transcript B₀ w t
def speech (t : ℕ) (w : Sample B₀) (i : Fin J.m) :=
  B₀.send t i (data B₀ i w) (w.1.2 i) (cutHistory B₀ t w)

theorem start_cut : cut B₀.trial (west B₀) (east B₀) (cutHistory B₀ 0) =
    (n:ℝ)*shannonEntropy J.P := by
  have h : ∀ x y, cutHistory B₀ 0 x = cutHistory B₀ 0 y := fun x y => funext fun i => Fin.elim0 i
  have zero : H B₀.trial (cutHistory B₀ 0) = 0 := by
    apply le_antisymm _ (shannonEntropy_nonneg _)
    simpa [log2] using shannonEntropy_le_log2_card (B₀.trial.map (cutHistory B₀ 0))
  have e : HC B₀.trial (west B₀) (cutHistory B₀ 0) = H B₀.trial (west B₀) := by
    rw [HC,zero,sub_zero]
    apply H_eq
    exact fun x y => ⟨fun g => (Prod.mk.inj g).1,fun g => Prod.ext g (h x y)⟩
  have t : HC B₀.trial (west B₀) (east B₀ ⊙ cutHistory B₀ 0) =
      HC B₀.trial (west B₀) (east B₀) :=
    HC_same _ _ (fun _ _ g => (Prod.mk.inj g).1) fun x y g => Prod.ext g (h x y)
  rw [cut,e,t,west,east,HC_transport,H_transport,B₀.marginal,initial_info]
  change shannonEntropy (piProdDist (fun _ : Fin n => J.P)) = _
  rw [shannonEntropy_piProdDist]
  simp


def splitRound (t : ℕ) :=
  (others J.ref ∘ speech B₀ t) ⊙ (fun w => speech B₀ t w J.ref) ⊙ cutHistory B₀ t

theorem split_round (t : ℕ) (x y : Sample B₀) :
    cutHistory B₀ (t+1) x = cutHistory B₀ (t+1) y ↔ splitRound B₀ t x = splitRound B₀ t y := by
  simp only [splitRound,pair,Function.comp_apply,Prod.mk.injEq,others_eq]
  constructor
  · intro e
    have f : speech B₀ t x = speech B₀ t y := by
      simpa [cutHistory,transcript] using! congrFun e (Fin.last t)
    refine ⟨fun i _ => congrFun f i,congrFun f _,?_⟩
    funext i
    simpa [cutHistory,transcript,i.isLt] using congrFun e i.castSucc
  · rintro ⟨h,g,k⟩
    have f : speech B₀ t x = speech B₀ t y := by
      funext i
      by_cases a : i = J.ref
      · rwa [a]
      · exact h i a
    funext i
    unfold cutHistory
    rw [transcript,transcript]
    by_cases a : i.val < t
    · simpa only [a,↓reduceDIte] using! congrFun k ⟨i.val,a⟩
    · simpa only [a,↓reduceDIte] using! f

theorem west_input {x y : Sample B₀} (e : west B₀ x = west B₀ y) :
    data B₀ J.ref x = data B₀ J.ref y ∧ x.1.2 J.ref = y.1.2 J.ref := by
  simp only [west,Function.comp_apply,leftData,Prod.mk.injEq] at e
  exact ⟨by funext i; simp [data,e.1],e.2⟩

theorem east_input {x y : Sample B₀} (e : east B₀ x = east B₀ y) (i : Fin J.m) (hi : i ≠ J.ref) :
    data B₀ i x = data B₀ i y ∧ x.1.2 i = y.1.2 i := by
  simp only [east,Function.comp_apply,rightData,Prod.mk.injEq,others_eq] at e
  exact ⟨by funext i; simp [data,e.1],e.2 i hi⟩

theorem interactive_bound (t : ℕ) :
    cut B₀.trial (west B₀) (east B₀) (cutHistory B₀ t) ≤ (n:ℝ)*shannonEntropy J.P := by
  induction t with
  | zero => exact (start_cut B₀).le
  | succ t ih =>
    rw [cut_view _ _ _ (fun x y => (split_round B₀ t x y).mp)
      (fun x y => (split_round B₀ t x y).mpr)]
    apply le_trans _ ih
    apply cut_round
    · intro x y e
      obtain ⟨l,h⟩ := Prod.mk.inj e
      obtain ⟨a,b⟩ := west_input B₀ l
      simp only [speech,a,b,h]
    · intro x y e
      obtain ⟨l,h⟩ := Prod.mk.inj e
      apply (others_eq _ _ _).mpr
      intro i hi
      obtain ⟨a,b⟩ := east_input B₀ l i hi
      simp only [speech,a,b,h]

theorem gap_bound (i : Fin J.m) (hi : i ≠ J.ref) :
    blockGap B₀ i ≤ (n:ℝ)*shannonEntropy J.P := by
  apply le_trans _ (interactive_bound B₀ B₀.rounds)
  apply cut_output
  · intro x y e
    obtain ⟨l,h⟩ := Prod.mk.inj e
    obtain ⟨a,b⟩ := west_input B₀ l
    unfold cutHistory at h
    simp only [estimate,a,b,h]
  · intro x y e
    obtain ⟨l,h⟩ := Prod.mk.inj e
    obtain ⟨a,b⟩ := east_input B₀ l i hi
    unfold cutHistory at h
    simp only [estimate,a,b,h]
  · exact fun _ _ e => (Prod.mk.inj e).2

run_cmd do
  for result in #[``HC_same,
      ``cut_swap,
      ``cut_view,
      ``cut_local,
      ``cut_publish,
      ``cut_round,
      ``cut_output,
      ``others_eq,
      ``plus_coin,
      ``initial_info,
      ``start_cut,
      ``split_round,
      ``west_input,
      ``east_input,
      ``interactive_bound,
      ``gap_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
