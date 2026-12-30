module
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-! Cyclic reads and systematic encoders. The window predicate agrees with modular reads. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Windows

def starts (n b : ℕ) (D : ℕ → Prop) : Finset ℕ :=
  (range n).filter fun i => ∃ j, j < n ∧ D j ∧ ((i ≤ j ∧ j < i+b) ∨ n+j < i+b)

theorem mem_starts {n b i : ℕ} {D : ℕ → Prop} :
    i ∈ starts n b D ↔ i < n ∧ ∃ j, j < n ∧ D j ∧ ((i ≤ j ∧ j < i+b) ∨ n+j < i+b) := by
  simp [starts]

variable {k r t b : ℕ} {D E : ℕ → Prop}

def shift (D : ℕ → Prop) (k r i : ℕ) :=
  if ∃ j, i ≤ j ∧ j < k ∧ D j then i else i+r

theorem shift_strict (D : ℕ → Prop) (k r : ℕ) :
    StrictMono (shift D k r) := by
  intro i j hij
  unfold shift
  split
  · split <;> omega
  · rename_i hi
    split
    · rename_i hj
      obtain ⟨x,hx,hk,hd⟩ := hj
      exact (hi ⟨x, hij.le.trans hx, hk, hd⟩).elim
    · omega

theorem seam_lower (h : ∀ j < k, D j → E j) :
    (starts k b D).card ≤ (starts (k+r) b E).card := by
  refine card_le_card_of_injOn (shift D k r) ?_ (shift_strict D k r).injective.injOn
  intro i hi
  obtain ⟨hik, j, hj, hd, hw⟩ := mem_starts.mp hi
  apply mem_starts.mpr
  unfold shift
  split
  · rename_i hex
    refine ⟨by omega, ?_⟩
    rcases hw with hno | hwrap
    · exact ⟨j, by omega, h j hj hd, Or.inl hno⟩
    · obtain ⟨x, hix, hx, he⟩ := hex
      exact ⟨x, by omega, h x hx he, Or.inl ⟨hix, by omega⟩⟩
  · rename_i hn
    have : ¬ i ≤ j := fun hij => hn ⟨j,hij,hj,hd⟩
    exact ⟨by omega, j, by omega, h j hj hd, Or.inr (by omega)⟩

theorem prefix_upper (h : ∀ j < k+r, E j → j < k ∧ D j ∧ b-1 ≤ j) :
    (starts (k+r) b E).card ≤ (starts k b D).card := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,j,hj,he,hw⟩ := mem_starts.mp hi
  obtain ⟨hk,hd,hb⟩ := h j hj he
  exact mem_starts.mpr ⟨by omega,j,hk,hd,Or.inl (by omega)⟩

theorem repetition_lower (hb : 1 ≤ b) (hk : b ≤ k) (hr : 1 ≤ r)
    (h : ∀ j, k ≤ j → j < k+r → E j) (hx : ∃ i < k, E i) :
    b+r ≤ (starts (k+r) b E).card := by
  obtain ⟨i,hi,he⟩ := hx
  let m := min i (k-b)
  let s := Ico (k-b+1) (k+r)
  have hm : m ≤ k-b := min_le_right _ _
  have hn : m ∉ s := by simp only [s, mem_Ico]; omega
  have hc : (insert m s).card = b+r := by
    rw [card_insert_of_notMem hn]
    unfold s
    rw [Nat.card_Ico]; omega
  rw [← hc]
  apply card_le_card
  intro x hmem
  apply mem_starts.mpr
  rcases mem_insert.mp hmem with rfl | hs
  · unfold m
    exact ⟨by omega, i, by omega, he, Or.inl (by omega)⟩
  · obtain ⟨hlo,hhi⟩ := mem_Ico.mp hs
    exact ⟨hhi,max x k,by omega,h _ (by omega) (by omega),Or.inl (by omega)⟩

variable {A Y : Type}

def neqAt (u v : Fin k → A) (j : ℕ) : Prop :=
  ∃ hj : j < k, u ⟨j,hj⟩ ≠ v ⟨j,hj⟩

def cat (u : Fin k → A) (p : Fin r → A) (j : Fin (k+r)) :=
  if h : j.val < k then u ⟨j.val,h⟩ else p ⟨j.val-k,by omega⟩

def dist (b : ℕ) (u v : Fin k → A) := (starts k b (neqAt u v)).card

def Code (f : (Fin k → A) → Y) (b t : ℕ) (p : (Fin k → A) → Fin r → A) :=
  ∀ u v, f u ≠ f v → 2*t+1 ≤ dist b (cat u (p u)) (cat v (p v))

def Colors {C : Type} (f : (Fin k → A) → Y) (b t : ℕ) (c : (Fin k → A) → C) :=
  ∀ u v, f u ≠ f v → dist b u v ≤ 2*t → c u ≠ c v

theorem preserve {u v : Fin k → A} {p q : Fin r → A} (j : ℕ) (hj : j < k) :
    neqAt u v j → neqAt (cat u p) (cat v q) j := by
  rintro ⟨h,hd⟩
  exact ⟨by omega, by simpa [cat,hj] using hd⟩

theorem sharp_q_coloring {f : (Fin k → A) → Y} {c : (Fin k → A) → A}
    (hb : 1 ≤ b) (ht : b ≤ 2*t) (hk : b ≤ k) (hc : Colors f b t c) :
    Code f b t (fun u (_ : Fin (2*t+1-b)) => c u) := by
  intro u v hf
  by_cases h : dist b u v ≤ 2*t
  · have hne := hc u v hf h
    have hx : ∃ i < k, neqAt u v i := by
      by_contra hn
      apply hf
      apply congrArg f
      funext i
      by_contra he
      exact hn ⟨i.val,i.isLt,i.isLt,he⟩
    obtain ⟨i,hi,hh⟩ := hx
    unfold dist
    refine le_trans (show 2*t+1 ≤ b+(2*t+1-b) by omega)
      (repetition_lower hb hk (by omega) ?_ ⟨i,hi,preserve i hi hh⟩)
    intro j hj hmax
    exact ⟨hmax,by simpa [cat, Nat.not_lt.mpr hj] using hne⟩
  · exact le_trans (Nat.lt_of_not_ge h) (seam_lower preserve)

theorem repaired_coloring {f : (Fin k → A) → Y} {p : (Fin k → A) → Fin r → A}
    (hk : b ≤ k) (hp : Code f b t p) :
    Colors f b t (fun u => (p u, fun i : Fin (b-1) => u ⟨i.val,by omega⟩)) := by
  intro u v hf h hEq
  obtain ⟨he,hpre⟩ := Prod.mk.inj hEq
  have hext := hp u v hf
  apply (Nat.not_le_of_lt (show 2*t < 2*t+1 by omega))
  refine hext.trans (le_trans (prefix_upper ?_) h)
  intro j hj hw
  obtain ⟨hju,hd⟩ := hw
  by_cases h0 : j < k
  · have hne : u ⟨j,h0⟩ ≠ v ⟨j,h0⟩ := by simpa [cat,h0] using hd
    refine ⟨h0,⟨h0,hne⟩,?_⟩
    exact Nat.le_of_not_lt fun h1 => hne (congrFun hpre ⟨j,h1⟩)
  · simp [cat,h0,he] at hd

end Windows

section Optima

variable {k r t b m l : ℕ} {A Y : Type}

/-- The linear-or-wrap predicate is exactly disagreement in the modular read. -/
theorem read_iff (u v : Fin k → A) (i : Fin k) (hk : b ≤ k) :
    i.val ∈ starts k b (neqAt u v) ↔
      ∃ a : Fin b, u ⟨(i.val + a.val)%k, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ≠
                    v ⟨(i.val + a.val)%k, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
  rw [mem_starts]
  constructor
  · rintro ⟨_,j,hj,⟨h,hd⟩,hw⟩
    rcases hw with h | h
    · refine ⟨⟨j-i.val,by omega⟩,?_⟩
      simpa [Nat.add_sub_of_le h.1, Nat.mod_eq_of_lt hj] using hd
    · refine ⟨⟨k+j-i.val,by omega⟩,?_⟩
      simpa [Nat.add_sub_of_le (show i.val ≤ k+j by omega), Nat.mod_eq_of_lt hj] using hd
  · rintro ⟨a,hd⟩
    refine ⟨i.isLt,_,Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt),⟨_,hd⟩,?_⟩
    by_cases h : i.val + a.val < k
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem dist_le (b : ℕ) (u v : Fin k → A) : dist b u v ≤ k :=
  (card_filter_le _ _).trans_eq (card_range _)

def chrom {X : Type} (R : X → X → Prop) :=
  sInf {m : ℕ | ∃ c : X → Fin m, ∀ x y, R x y → c x ≠ c y}

def conflict (f : (Fin k → A) → Y) (b ρ : ℕ) (u v : Fin k → A) :=
  f u ≠ f v ∧ dist b u v ≤ ρ

def chi (f : (Fin k → A) → Y) (b t : ℕ) := chrom (conflict f b (2*t))

theorem chrom_le {X C : Type} [Fintype C] {R : X → X → Prop}
    (c : X → C) (h : ∀ x y, R x y → c x ≠ c y) :
    chrom R ≤ Fintype.card C := by
  apply Nat.sInf_le
  exact ⟨Fintype.equivFin C ∘ c,fun x y he heq => h x y he ((Fintype.equivFin C).injective heq)⟩

theorem chrom_attain {X : Type} [Fintype X] {R : X → X → Prop} (hr : ∀ x, ¬ R x x) :
    ∃ c : X → Fin (chrom R), ∀ x y, R x y → c x ≠ c y := by
  apply Nat.sInf_mem (s := {m : ℕ | ∃ c : X → Fin m, ∀ x y, R x y → c x ≠ c y})
  exact ⟨_, Fintype.equivFin X, fun x _ he heq => hr x (by rwa [← (Fintype.equivFin X).injective heq] at he)⟩

def red (f : (Fin k → A) → Y) (b t : ℕ) :=
  sInf {r : ℕ | ∃ p : (Fin k → A) → Fin r → A, Code f b t p}

theorem red_le {f : (Fin k → A) → Y} {p : (Fin k → A) → Fin r → A}
    (hp : Code f b t p) : red f b t ≤ r := Nat.sInf_le ⟨p,hp⟩

theorem repeat_code (hb : 1 ≤ b) (f : (Fin k → A) → Y) (t : ℕ) :
    ∃ p : (Fin k → A) → Fin (k*(2*t+1)) → A, Code f b t p := by
  refine ⟨fun u j => u (finProdFinEquiv.symm j).1, ?_⟩
  intro u v hf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show u ≠ v from fun e => hf (congrArg f e))
  let e (a : Fin (2*t+1)) := finProdFinEquiv (i,a)
  have hinj : Function.Injective (fun a => k + (e a).val) := by
    intro a b h
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h)))).2
  refine le_trans (show 2*t+1 ≤ (univ : Finset (Fin (2*t+1))).card by simp) ?_
  apply card_le_card_of_injOn _ _ hinj.injOn
  intro a _
  have hj := (e a).isLt
  dsimp only
  apply mem_starts.mpr
  refine ⟨by omega,k + (e a).val,by omega,⟨by omega,?_⟩,Or.inl ⟨le_rfl,by omega⟩⟩
  have he : finProdFinEquiv.symm (e a) = (i,a) := Equiv.symm_apply_apply _ _
  simpa only [cat,dite_eq_right (show ¬ k + (e a).val < k by omega), Nat.add_sub_cancel_left, Fin.eta, he] using hi

theorem red_attain (hb : 1 ≤ b) (f : (Fin k → A) → Y) (t : ℕ) :
    ∃ p : (Fin k → A) → Fin (red f b t) → A, Code f b t p := by
  apply Nat.sInf_mem (s := {r : ℕ | ∃ p : (Fin k → A) → Fin r → A, Code f b t p})
  exact ⟨_,repeat_code hb f t⟩

variable [Fintype A]

theorem chi_attain (f : (Fin k → A) → Y) (b t : ℕ) :
    ∃ c : (Fin k → A) → Fin (chi f b t), Colors f b t c := by
  obtain ⟨c,hc⟩ := chrom_attain (R := conflict f b (2*t)) (fun _ h => h.1 rfl)
  exact ⟨c,fun x y h d => hc x y ⟨h,d⟩⟩

theorem sharp_q {f : (Fin k → A) → Y} (hb : 1 ≤ b) (ht : b ≤ 2*t) (hk : b ≤ k)
    (h : chi f b t ≤ Fintype.card A) : red f b t ≤ 2*t+1-b := by
  obtain ⟨c,hc⟩ := chi_attain f b t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (chi f b t)) ≤ Fintype.card A by simpa)
  exact red_le (sharp_q_coloring (c := e ∘ c) hb ht hk fun x y hf hd he =>
    hc x y hf hd (e.injective he))

theorem repaired_chi (f : (Fin k → A) → Y) (hb : 1 ≤ b) (hk : b ≤ k) (t : ℕ) :
    chi f b t ≤ Fintype.card A ^ (red f b t + b - 1) := by
  obtain ⟨p,hp⟩ := red_attain hb f t
  have h := chrom_le (R := conflict f b (2*t))
    (fun u => (p u, fun i : Fin (b-1) => u ⟨i.val,by omega⟩))
    (fun x y he => repaired_coloring hk hp x y he.1 he.2)
  rw [show red f b t + b - 1 = red f b t + (b-1) by omega,pow_add]
  simpa [chi,Fintype.card_fun] using h

end Optima

section Local

variable {k r t b m l : ℕ} {A Y : Type}

def separated (A : Type) (m b d r : ℕ) : Prop :=
  b ≤ r ∧ ∃ c : Fin m → Fin r → A, ∀ x y, x ≠ y → d ≤ dist b (c x) (c y)

def N (A : Type) (m b d : ℕ) := sInf {r | separated A m b d r}

theorem N_attain [Nontrivial A] (m : ℕ) (hb : 1 ≤ b) (d : ℕ) :
    separated A m b d (N A m b d) := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  apply Nat.sInf_mem (s := {r | separated A m b d r})
  refine ⟨b + m*d, by omega, fun i j =>
    if h : j.val < m*d then
      if (finProdFinEquiv.symm (⟨j.val,h⟩ : Fin (m*d))).1 = i then x else y
    else y,?_⟩
  intro i j hij
  let e (a : Fin d) := finProdFinEquiv (i,a)
  have hinj : Function.Injective (fun a => (e a).val) := by
    intro a b h
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))).2
  refine le_trans (show d ≤ (univ : Finset (Fin d)).card by simp) ?_
  apply card_le_card_of_injOn _ _ hinj.injOn
  intro a _
  have hj := (e a).isLt
  dsimp only
  apply mem_starts.mpr
  refine ⟨by omega,(e a).val,by omega,⟨by omega,?_⟩,Or.inl ⟨le_rfl,by omega⟩⟩
  have he : finProdFinEquiv.symm (e a) = (i,a) := Equiv.symm_apply_apply _ _
  simpa only [dite_true,hj,Fin.eta,he,ite_true,ite_eq_right hij] using hxy

theorem N_lower [Nontrivial A] (hm : 2 ≤ m) (hb : 1 ≤ b) (d : ℕ) :
    d ≤ N A m b d := by
  obtain ⟨_,c,hc⟩ := N_attain (A := A) m hb d
  exact (hc ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)).trans (dist_le ..)

variable [Fintype A]

theorem N_exact [Nontrivial A] (hm : 2 ≤ m) (hq : m ≤ Fintype.card A)
    (hb : 1 ≤ b) (hd : b ≤ t) : N A m b t = t := by
  refine le_antisymm (Nat.sInf_le ?_) (N_lower hm hb _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card A by simpa)
  refine ⟨hd,fun i _ => e i,?_⟩
  intro i j hij
  refine le_trans (card_range t).symm.le (card_le_card ?_)
  intro a ha
  have ha' := mem_range.mp ha
  exact mem_starts.mpr ⟨ha',a,ha',⟨ha',e.injective.ne hij⟩,Or.inl ⟨le_rfl,by omega⟩⟩

def ball (u : Fin k → A) (b ρ : ℕ) := univ.filter fun v => dist b u v ≤ ρ

def Local (f : (Fin k → A) → Y) (b t l : ℕ) : Prop :=
  ∀ u, ((ball u b (2*t)).image f).card ≤ l

def R (A : Type) [Fintype A] (k b t l : ℕ) :=
  sSup {r | ∃ (Y : Type) (f : (Fin k → A) → Y), Local f b t l ∧ red f b t = r}

def X (A : Type) [Fintype A] (k b t l : ℕ) :=
  sSup {m | ∃ (Y : Type) (f : (Fin k → A) → Y), Local f b t l ∧ chi f b t = m}

theorem red_le_R {f : (Fin k → A) → Y} (hb : 1 ≤ b) (h : Local f b t l) :
    red f b t ≤ R A k b t l := by
  refine le_csSup ?_ ⟨Y,f,h,rfl⟩
  refine ⟨k*(2*t+1),?_⟩
  rintro _ ⟨Z,g,_,rfl⟩
  obtain ⟨_,hp⟩ := repeat_code hb g t
  exact red_le hp

theorem R_le (h : ∀ (Y : Type) (f : (Fin k → A) → Y), Local f b t l → red f b t ≤ r) :
    R A k b t l ≤ r := by
  apply csSup_le'
  rintro _ ⟨Z,g,hg,rfl⟩
  exact h Z g hg

theorem chi_le_X {f : (Fin k → A) → Y} (h : Local f b t l) :
    chi f b t ≤ X A k b t l := by
  refine le_csSup ?_ ⟨Y,f,h,rfl⟩
  refine ⟨Fintype.card (Fin k → A),?_⟩
  rintro _ ⟨Z,g,_,rfl⟩
  exact chrom_le id (fun x y he e => he.1 (congrArg g e))

theorem X_le (h : ∀ (Y : Type) (f : (Fin k → A) → Y), Local f b t l → chi f b t ≤ m) :
    X A k b t l ≤ m := by
  apply csSup_le'
  rintro _ ⟨Z,g,hg,rfl⟩
  exact h Z g hg

theorem local_of_card [Fintype Y] (f : (Fin k → A) → Y) (b t : ℕ) (hy : Fintype.card Y ≤ l) :
    Local f b t l := fun _ => (card_le_univ _).trans hy

theorem universal_lower [Nontrivial A] (hb : 1 ≤ b) (hk : b ≤ k) (hl : 2 ≤ l) (t : ℕ) :
    2*t+1-b ≤ R A k b t l := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A
  let f (u : Fin k → A) : Bool := decide (u ⟨k-1,by omega⟩ = x)
  let u (_ : Fin k) := x
  let v (i : Fin k) := if i.val = k-1 then y else x
  have hf : f u ≠ f v := by simp [f,u,v,Ne.symm hxy]
  refine le_trans ?_ (red_le_R hb (local_of_card f b t (l := l) (by simpa)))
  obtain ⟨p,hp⟩ := red_attain hb f t
  have hs : starts (k+red f b t) b (neqAt (cat u (p u)) (cat v (p v))) ⊆
      Ico (k-b) (k+red f b t) := by
    intro i hi
    obtain ⟨hi,j,hj,⟨_,hd⟩,hw⟩ := mem_starts.mp hi
    have hj' : k - 1 ≤ j := by
      by_contra h
      simp [cat,u,v,show j < k by omega,show j ≠ k-1 by omega] at hd
    exact mem_Ico.mpr ⟨by omega,hi⟩
  have H := (hp u v hf).trans (card_le_card hs)
  rw [Nat.card_Ico] at H
  omega

theorem chi_range (f : (Fin k → A) → Y) (b t : ℕ) :
    chi f b t ≤ (univ.image f).card := by
  simpa [chi] using chrom_le (R := conflict f b (2*t))
    (fun x => (⟨f x,mem_image_of_mem f (mem_univ x)⟩ : ↥(univ.image f)))
    (fun x y he e => he.1 (congrArg Subtype.val e))

theorem small_chi {f : (Fin k → A) → Y} [Nonempty A] (h : Local f b t l)
    (hk : k ≤ 2*t) : chi f b t ≤ l := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have H : ball (fun _ : Fin k => a) b (2*t) = univ := by
    ext v
    simp [ball,(dist_le b (fun _ => a) v).trans hk]
  refine (chi_range ..).trans ?_
  rw [← H]; apply h

theorem exact_of_chi [Nontrivial A] (hb : 1 ≤ b) (ht : b ≤ 2*t) (hk : b ≤ k)
    (hl : 2 ≤ l) (h : X A k b t l ≤ Fintype.card A) : R A k b t l = 2*t+1-b :=
  le_antisymm (R_le fun _ _ hf => sharp_q hb ht hk ((chi_le_X hf).trans h))
    (universal_lower hb hk hl t)

theorem small_exact [Nontrivial A] (hb : 1 ≤ b) (hk : b ≤ k) (ht : k ≤ 2*t)
    (hl : 2 ≤ l) (hq : l ≤ Fintype.card A) :
    R A k b t l = 2*t+1-b ∧ N A l b (2*t) = 2*t :=
  ⟨exact_of_chi hb (hk.trans ht) hk hl (X_le fun _ _ hf => (small_chi hf ht).trans hq),
   N_exact hl hq hb (hk.trans ht)⟩

end Local

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
