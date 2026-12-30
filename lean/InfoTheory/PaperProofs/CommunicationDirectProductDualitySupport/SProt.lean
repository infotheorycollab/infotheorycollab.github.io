import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Theorem1

/-! Building public-coin protocols for the achievability half of Theorem 1: relabelling and
sequential composition of protocol trees, trees that send an `ℓ`-bit message, seeded protocols
with an arbitrary finite seed space, their composition, mixtures, and the conversion to the
finite-seed representation `PCProtocol` of Section II. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

namespace DTree

variable {α β Z α' β' S : Type}

/-- Relabel the inputs of a tree. -/
def comap (fa : α' → α) (fb : β' → β) : DTree α β Z → DTree α' β' Z
  | leaf zA zB => leaf (fun x => zA (fa x)) (fun y => zB (fb y))
  | alice msg next => alice (fun x => msg (fa x)) (fun b => comap fa fb (next b))
  | bob msg next => bob (fun y => msg (fb y)) (fun b => comap fa fb (next b))

lemma run_comap (fa : α' → α) (fb : β' → β) (T : DTree α β Z) (x : α') (y : β') :
    (T.comap fa fb).run x y = T.run (fa x) (fb y) := by
  induction T with
  | leaf zA zB => rfl
  | alice msg next ih => exact ih _
  | bob msg next ih => exact ih _

lemma depth_comap (fa : α' → α) (fb : β' → β) (T : DTree α β Z) :
    (T.comap fa fb).depth = T.depth := by
  induction T with
  | leaf zA zB => rfl
  | alice msg next ih => simp only [comap, depth, ih]
  | bob msg next ih => simp only [comap, depth, ih]

/-- Sequential composition: at each leaf, continue with `T2`, Alice holding her leaf output and
Bob his. -/
def seq (T2 : DTree (α × S) (β × S) Z) : DTree α β S → DTree α β Z
  | leaf zA zB => T2.comap (fun x => (x, zA x)) (fun y => (y, zB y))
  | alice msg next => alice msg (fun b => seq T2 (next b))
  | bob msg next => bob msg (fun b => seq T2 (next b))

lemma run_seq (T2 : DTree (α × S) (β × S) Z) (T : DTree α β S) (x : α) (y : β) :
    (seq T2 T).run x y = T2.run (x, (T.run x y).1) (y, (T.run x y).2) := by
  induction T with
  | leaf zA zB => exact run_comap _ _ _ _ _
  | alice msg next ih => exact ih _
  | bob msg next ih => exact ih _

lemma depth_seq (T2 : DTree (α × S) (β × S) Z) (T : DTree α β S) :
    (seq T2 T).depth ≤ T.depth + T2.depth := by
  induction T with
  | leaf zA zB => simp [seq, depth, depth_comap]
  | alice msg next ih =>
    simp only [seq, depth]
    have h1 := ih false; have h2 := ih true
    omega
  | bob msg next ih =>
    simp only [seq, depth]
    have h1 := ih false; have h2 := ih true
    omega

/-- Alice sends the `ℓ` bits `g x`, then the tree continues with `cont`. -/
def sendA : (ℓ : ℕ) → (α → Fin ℓ → Bool) → ((Fin ℓ → Bool) → DTree α β Z) → DTree α β Z
  | 0, _, cont => cont Fin.elim0
  | ℓ + 1, g, cont => alice (fun x => g x 0)
      (fun b => sendA ℓ (fun x => Fin.tail (g x)) (fun m => cont (Fin.cons b m)))

/-- Bob sends the `ℓ` bits `g y`, then the tree continues with `cont`. -/
def sendB : (ℓ : ℕ) → (β → Fin ℓ → Bool) → ((Fin ℓ → Bool) → DTree α β Z) → DTree α β Z
  | 0, _, cont => cont Fin.elim0
  | ℓ + 1, g, cont => bob (fun y => g y 0)
      (fun b => sendB ℓ (fun y => Fin.tail (g y)) (fun m => cont (Fin.cons b m)))

lemma run_sendA (ℓ : ℕ) (g : α → Fin ℓ → Bool) (cont : (Fin ℓ → Bool) → DTree α β Z)
    (x : α) (y : β) : (sendA ℓ g cont).run x y = (cont (g x)).run x y := by
  induction ℓ with
  | zero =>
    simp only [sendA]
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → Bool) (g x)]
  | succ ℓ ih =>
    show (sendA ℓ (fun x => Fin.tail (g x)) (fun m => cont (Fin.cons (g x 0) m))).run x y = _
    rw [ih, Fin.cons_self_tail]

lemma run_sendB (ℓ : ℕ) (g : β → Fin ℓ → Bool) (cont : (Fin ℓ → Bool) → DTree α β Z)
    (x : α) (y : β) : (sendB ℓ g cont).run x y = (cont (g y)).run x y := by
  induction ℓ with
  | zero =>
    simp only [sendB]
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → Bool) (g y)]
  | succ ℓ ih =>
    show (sendB ℓ (fun y => Fin.tail (g y)) (fun m => cont (Fin.cons (g y 0) m))).run x y = _
    rw [ih, Fin.cons_self_tail]

lemma depth_sendA (ℓ : ℕ) (g : α → Fin ℓ → Bool) (cont : (Fin ℓ → Bool) → DTree α β Z) (D : ℕ)
    (h : ∀ m, (cont m).depth ≤ D) : (sendA ℓ g cont).depth ≤ ℓ + D := by
  induction ℓ generalizing D with
  | zero => simpa [sendA] using h _
  | succ ℓ ih =>
    simp only [sendA, depth]
    have h1 := ih (fun x => Fin.tail (g x)) (fun m => cont (Fin.cons false m)) D (fun m => h _)
    have h2 := ih (fun x => Fin.tail (g x)) (fun m => cont (Fin.cons true m)) D (fun m => h _)
    omega

lemma depth_sendB (ℓ : ℕ) (g : β → Fin ℓ → Bool) (cont : (Fin ℓ → Bool) → DTree α β Z) (D : ℕ)
    (h : ∀ m, (cont m).depth ≤ D) : (sendB ℓ g cont).depth ≤ ℓ + D := by
  induction ℓ generalizing D with
  | zero => simpa [sendB] using h _
  | succ ℓ ih =>
    simp only [sendB, depth]
    have h1 := ih (fun y => Fin.tail (g y)) (fun m => cont (Fin.cons false m)) D (fun m => h _)
    have h2 := ih (fun y => Fin.tail (g y)) (fun m => cont (Fin.cons true m)) D (fun m => h _)
    omega

end DTree

/-- A public-coin protocol with an arbitrary finite seed space, producing a pair of local outputs
(Alice's, Bob's) of type `S`. -/
structure SProt (α β S : Type) where
  σ : Type
  [inst : Fintype σ]
  law : ProbDist σ
  tree : σ → DTree α β S

attribute [instance] SProt.inst

namespace SProt

variable {α β S S' : Type}

/-- Probability that the output pair satisfies `E` on input `(x, y)`. -/
def prob (p : SProt α β S) (x : α) (y : β) (E : S × S → Prop) : ℝ := by
  classical exact ∑ i, if E ((p.tree i).run x y) then p.law.pmf i else 0

lemma prob_nonneg (p : SProt α β S) (x : α) (y : β) (E : S × S → Prop) : 0 ≤ p.prob x y E := by
  unfold prob
  exact Finset.sum_nonneg fun i _ => by split_ifs; exact p.law.nonneg i; exact le_rfl

lemma prob_mono (p : SProt α β S) (x : α) (y : β) {E E' : S × S → Prop}
    (h : ∀ s, E s → E' s) : p.prob x y E ≤ p.prob x y E' := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hE : E ((p.tree i).run x y)
  · simp [hE, h _ hE]
  · simp only [hE, if_false]; split_ifs; exact p.law.nonneg i; exact le_rfl

open Classical in
/-- Uniform seeds: the probability is a proportion of seeds. -/
lemma prob_uniform {σ : Type} [Fintype σ] [Nonempty σ] (T : σ → DTree α β S) (x : α) (y : β)
    (E : S × S → Prop) :
    (⟨σ, ProbDist.uniform, T⟩ : SProt α β S).prob x y E =
      ((Finset.univ.filter fun i => E ((T i).run x y)).card : ℝ) / Fintype.card σ := by
  unfold prob
  simp only [ProbDist.uniform]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]

/-- Sequential composition with independent seeds. -/
def seq (p : SProt α β S) (q : SProt (α × S) (β × S) S') : SProt α β S' where
  σ := p.σ × q.σ
  law := p.law.prod q.law
  tree := fun ij => DTree.seq (q.tree ij.2) (p.tree ij.1)

/-- Success probabilities multiply along a composition. -/
lemma prob_seq_ge (p : SProt α β S) (q : SProt (α × S) (β × S) S') (x : α) (y : β)
    (E1 : S × S → Prop) (E2 : S' × S' → Prop) {p1 p2 : ℝ} (hp2 : 0 ≤ p2)
    (h1 : p1 ≤ p.prob x y E1) (h2 : ∀ s, E1 s → p2 ≤ q.prob (x, s.1) (y, s.2) E2) :
    p1 * p2 ≤ (p.seq q).prob x y E2 := by
  classical
  have key : (p.seq q).prob x y E2 =
      ∑ i, p.law.pmf i * q.prob (x, ((p.tree i).run x y).1) (y, ((p.tree i).run x y).2) E2 := by
    unfold prob seq
    simp only [DTree.run_seq, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [key]
  calc p1 * p2 ≤ p.prob x y E1 * p2 := mul_le_mul_of_nonneg_right h1 hp2
    _ = ∑ i, (if E1 ((p.tree i).run x y) then p.law.pmf i else 0) * p2 := by
        unfold prob; rw [Finset.sum_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hE
        · exact mul_le_mul_of_nonneg_left (h2 _ hE) (p.law.nonneg i)
        · rw [zero_mul]
          exact mul_nonneg (p.law.nonneg i) (prob_nonneg _ _ _ _)

/-- Uniform mixture of a finite family of protocols (a public coin picks the member). -/
def mix {ι : Type} [Fintype ι] [Nonempty ι] (ps : ι → SProt α β S) : SProt α β S where
  σ := Σ j, (ps j).σ
  law :=
    { pmf := fun ji => (1 / Fintype.card ι : ℝ) * (ps ji.1).law.pmf ji.2
      nonneg := fun ji => mul_nonneg (by positivity) ((ps ji.1).law.nonneg _)
      sum_one := by
        rw [Fintype.sum_sigma]
        have hs : ∀ j, ∑ i, (1 / Fintype.card ι : ℝ) * (ps j).law.pmf i = 1 / Fintype.card ι :=
          fun j => by rw [← Finset.mul_sum, (ps j).law.sum_one, mul_one]
        refine (Finset.sum_congr rfl fun j _ => hs j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
        field_simp }
  tree := fun ji => (ps ji.1).tree ji.2

lemma prob_mix_ge {ι : Type} [Fintype ι] [Nonempty ι] (ps : ι → SProt α β S) (j : ι) (x : α)
    (y : β) (E : S × S → Prop) :
    (1 / Fintype.card ι : ℝ) * (ps j).prob x y E ≤ (mix ps).prob x y E := by
  classical
  unfold prob mix
  simp only
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j' => ∑ i : (ps j').σ,
    if E (((ps j').tree i).run x y) then 1 / (Fintype.card ι : ℝ) * (ps j').law.pmf i else 0)
    (fun j' _ => Finset.sum_nonneg fun i _ => by
      split_ifs; exact mul_nonneg (by positivity) ((ps j').law.nonneg i); exact le_rfl)
    (Finset.mem_univ j))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  split_ifs <;> simp

/-- Depth bound for all seeds. -/
def DepthLe (p : SProt α β S) (C : ℕ) : Prop := ∀ i, (p.tree i).depth ≤ C

lemma depthLe_seq {p : SProt α β S} {q : SProt (α × S) (β × S) S'} {C1 C2 : ℕ}
    (h1 : p.DepthLe C1) (h2 : q.DepthLe C2) : (p.seq q).DepthLe (C1 + C2) := fun (ij : p.σ × q.σ) =>
  (DTree.depth_seq (q.tree ij.2) (p.tree ij.1)).trans (Nat.add_le_add (h1 ij.1) (h2 ij.2))

lemma depthLe_mix {ι : Type} [Fintype ι] [Nonempty ι] {ps : ι → SProt α β S} {C : ℕ}
    (h : ∀ j, (ps j).DepthLe C) : (mix ps).DepthLe C := fun ji => h ji.1 ji.2

lemma DepthLe.mono {p : SProt α β S} {C C' : ℕ} (h : p.DepthLe C) (hC : C ≤ C') :
    p.DepthLe C' := fun i => (h i).trans hC

/-- Conversion to the finite-seed representation `PCProtocol`. -/
def toPC (p : SProt α β S) (C : ℕ) (h : p.DepthLe C) : PCProtocol α β S C where
  s := Fintype.card p.σ
  law :=
    { pmf := fun n => p.law.pmf ((Fintype.equivFin p.σ).symm n)
      nonneg := fun n => p.law.nonneg _
      sum_one := by rw [Equiv.sum_comp (Fintype.equivFin p.σ).symm (p.law.pmf), p.law.sum_one] }
  tree := fun n => p.tree ((Fintype.equivFin p.σ).symm n)
  depth_le := fun n => h _

/-- Success event on an output pair. -/
def SuccOut {Z : Type} (c : OutConv) (s : Z × Z) (z : Z) : Prop :=
  match c with
  | .bobOnly => s.2 = z
  | .bothLocal => s.1 = z ∧ s.2 = z

lemma succProb_toPC (p : SProt α β S) (C : ℕ) (h : p.DepthLe C) (c : OutConv) (x : α) (y : β)
    (z : S) : (p.toPC C h).succProb c x y z = p.prob x y (fun s => SuccOut c s z) := by
  classical
  unfold PCProtocol.succProb prob toPC
  simp only
  rw [← Equiv.sum_comp (Fintype.equivFin p.σ).symm
    (fun i => if SuccOut c ((p.tree i).run x y) z then p.law.pmf i else 0)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have : Succeeds c (p.tree ((Fintype.equivFin p.σ).symm n)) x y z ↔
      SuccOut c ((p.tree ((Fintype.equivFin p.σ).symm n)).run x y) z := by
    cases c <;> rfl
  by_cases hs : SuccOut c ((p.tree ((Fintype.equivFin p.σ).symm n)).run x y) z
  · rw [if_pos (this.mpr hs), if_pos hs]
  · rw [if_neg (fun h' => hs (this.mp h')), if_neg hs]

/-- A protocol whose success probability is at least `q` on every input witnesses
`p_k(C) ≥ q`. -/
lemma le_pk {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {k C : ℕ}
    (p : SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool)) (h : p.DepthLe C) (q : ℝ)
    (hq : ∀ x y, q ≤ p.prob x y (fun s => SuccOut c s (fk f x y))) [Nonempty 𝒳] [Nonempty 𝒴] :
    q ≤ pk f c k C := by
  have hb : BddAbove (Set.range fun pc : KProt 𝒳 𝒴 k C => worst f c pc) :=
    ⟨1, by rintro _ ⟨pc, rfl⟩; exact worst_le_one f c pc⟩
  refine le_trans ?_ (le_csSup hb ⟨p.toPC C h, rfl⟩)
  refine le_ciInf fun xy => ?_
  rw [succProb_toPC]
  exact hq xy.1 xy.2

end SProt

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
