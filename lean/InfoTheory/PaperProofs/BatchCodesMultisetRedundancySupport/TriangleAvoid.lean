import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.TriangleAffine
import Mathlib.Data.Fintype.Card

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

variable {D X B F : Type*} [Field F]

def Safe (f : D → X → B) (P Q R : X) (a b c : D) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a P ≠ f a Q ∧ f b P ≠ f b Q ∧ f c P ≠ f c Q ∧
    f a R ≠ f a Q ∧ f b R ≠ f b P ∧ f c R ≠ f c P ∧
    (∀ V, f a V = f a Q → f b V = f b P → f c V ≠ f c R) ∧
    (∀ V, f a V = f a Q → f c V = f c P → f b V ≠ f b R)

private theorem four [Fintype D] (card : Fintype.card D = 5) (i : D) :
    ∃ a b c d : D, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i := by
  classical
  have h : (Finset.univ.erase i).card = 4 := by simp [card]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e⟩ := Finset.card_eq_four.mp h
  have hn : i ∉ ({a,b,c,d} : Finset D) := by rw [←e]; simp
  simp at hn
  exact ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,by grind⟩

theorem unstored [Fintype D] {f : D → X → B} (plane : Plane f)
    (card : Fintype.card D = 5) {P Q R : X} (pr : P ≠ R) (qr : Q ≠ R)
    (off : ∀ i, f i P ≠ f i Q) : ∃ a b c, Safe f P Q R a b c := by
  classical
  have chooseA : ∃ a, f a R ≠ f a Q ∧ ∀ i, i ≠ a → f i R ≠ f i P := by
    by_cases e : ∃ a, f a R = f a P
    · obtain ⟨a,ha⟩ := e
      exact ⟨a, ha.symm ▸ off a, fun i hi he => pr (unique f plane hi he ha).symm⟩
    push Not at e
    have h : 1 < (Finset.univ : Finset D).card := by simp [card]
    obtain ⟨a,_⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h)
    obtain ⟨b,_,ba⟩ := Finset.exists_mem_ne h a
    by_cases eq : f a R = f a Q
    · exact ⟨b,fun g => qr (unique f plane ba g eq).symm,fun i _ => e i⟩
    exact ⟨a,eq,fun i _ => e i⟩
  obtain ⟨a,ha,he⟩ := chooseA
  obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,ba,ca,da,ea⟩ := four card a
  have ex (i : D) : ∃ v, i ≠ a → f a v = f a Q ∧ f i v = f i P := by
    by_cases ne : i ≠ a
    · exact (plane a i ne.symm (f a Q) (f i P)).exists.imp fun _ hv _ => hv
    exact ⟨Q,fun n => (ne n).elim⟩
  choose V hv using ex
  have ne (i : D) (hi : i ∈ [b,c,d,e]) : i ≠ a := by simp at hi; grind
  have hn (i : D) (hi : i ∈ [b,c,d,e]) : V i ≠ R :=
    fun g => ha (g ▸ (hv i (ne i hi)).1)
  obtain ⟨i,hi,j,hj,ij,h₁,h₂⟩ := avoidVertex plane bc bd be cd ce de hn
  have ia := ne i hi
  have ja := ne j hj
  refine ⟨a,i,j,ia.symm,ja.symm,ij,off a,off i,off j,ha,he i ia,he j ja,?_,?_⟩
  · intro v p q
    rwa [unique f plane ia (q.trans (hv i ia).2.symm) (p.trans (hv i ia).1.symm)]
  · intro v p q
    rwa [unique f plane ja (q.trans (hv j ja).2.symm) (p.trans (hv j ja).1.symm)]

/-- Change coordinates to put a selected parallel class on the vertical. -/
private theorem rotate (j : Option F) :
    ∃ (x y : F × F → F) (m : Option F → F),
      x = intercept j ∧ (∀ P Q, x P = x Q → y P = y Q → P = Q) ∧
      ∀ i, i ≠ j → ∀ P Q, intercept i P = intercept i Q ↔
        y P - m i * x P = y Q - m i * x Q := by
  cases j with
  | none =>
    refine ⟨intercept none,Prod.snd,fun i => i.getD 0,rfl,fun P Q => Prod.ext,?_⟩
    rintro (_ | i) hi
    · contradiction
    · intro P Q; rfl
  | some j =>
    refine ⟨intercept (some j),Prod.fst,fun i => i.elim 0 (fun v => (v-j)⁻¹),rfl,?_,?_⟩
    · intro P Q h g
      simp only [intercept,g] at h
      exact Prod.ext g (sub_left_inj.mp h)
    rintro (_ | i) hi P Q
    · simp [intercept]
    simp only [ne_eq,Option.some.injEq] at hi
    have hn := sub_ne_zero.mpr hi
    simp only [intercept,Option.elim]
    constructor
    · intro e
      field_simp
      linear_combination -e
    · intro e
      field_simp at e
      linear_combination -e


theorem stored [Fintype D] (card : Fintype.card D = 5)
    {s : D → Option F} (hs : Function.Injective s) (odd : (2 : F) ≠ 0)
    {P Q R : F × F} (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    {j : D} (eq : intercept (s j) P = intercept (s j) Q)
    (er : intercept (s j) P = intercept (s j) R) :
    ∃ a b c, Safe (fun i => intercept (s i)) P Q R a b c := by
  let f := fun i => intercept (s i)
  have plane : Plane f := affinePlane hs
  obtain ⟨x,y,m,hx,inj,rot⟩ := rotate (s j)
  have xq : x P = x Q := hx.symm ▸ eq
  have xr : x P = x R := hx.symm ▸ er
  have dn : y Q - y P ≠ 0 := sub_ne_zero.mpr (fun e => pq (inj P Q xq e.symm))
  let r := (y R - y P)/(y Q - y P)
  have rn : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun e => pr (inj P R xr e.symm))) dn
  let t := fun i => m (s i)
  have norm (i : D) (ij : i ≠ j) (A B : F × F) :
      f i A = f i B ↔ y A - t i * x A = y B - t i * x B := rot _ (hs.ne ij) A B
  have sep (i : D) (ij : i ≠ j) : f i P ≠ f i Q := fun g => pq (unique f plane ij g eq)
  have diff (i k : D) (ij : i ≠ j) (kj : k ≠ j) (ik : i ≠ k) : t i ≠ t k := by
    intro e
    obtain ⟨v,⟨p,q⟩,_⟩ := plane i k ik (f i P) (f k Q)
    apply sep i ij
    apply (norm i ij P Q).mpr
    rw [← (norm i ij v P).mp p,e]
    exact (norm k kj v Q).mp q
  have test (a b c : D) (aj : a ≠ j) (bj : b ≠ j) (cj : c ≠ j)
      (bad : ¬hit r (t a) (t b) (t c)) (v : F × F)
      (p : f a v = f a Q) (q : f b v = f b P) : f c v ≠ f c R := by
    intro g
    have u := (norm a aj v Q).mp p
    have w := (norm b bj v P).mp q
    have z := (norm c cj v R).mp g
    rw [← xq] at u
    rw [← xr] at z
    apply bad
    unfold hit r
    field_simp
    linear_combination (t c - t b) * u + (t a - t c) * w - (t a - t b) * z
  have good (a b c : D) (aj : a ≠ j) (bj : b ≠ j) (cj : c ≠ j)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (p : ¬hit r (t a) (t b) (t c) ∧ ¬hit r (t a) (t c) (t b)) :
      ∃ a b c, Safe f P Q R a b c :=
    ⟨a,b,c,ab,ac,bc,sep a aj,sep b bj,sep c cj,
      fun e => qr (unique f plane aj e.symm (eq.symm.trans er)),
      fun e => pr (unique f plane bj e.symm er),
      fun e => pr (unique f plane cj e.symm er),
      test a b c aj bj cj p.1,test a c b aj cj bj p.2⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,aj,bj,cj,dj⟩ := four card j
  rcases freeSlope (a := t a) odd rn (diff b c bj cj bc)
      (diff b d bj dj bd) (diff c d cj dj cd) with h | h | h | h
  · exact good c a b cj aj bj ac.symm bc.symm ab h
  · exact good d a b dj aj bj ad.symm bd.symm ab h
  · exact good b a c bj aj cj ab.symm bc ac h
  · exact good d a c dj aj cj ad.symm cd.symm ac h

theorem avoidTriangle [Fintype D] (card : Fintype.card D = 5)
    {s : D → Option F} (hs : Function.Injective s) (odd : (2 : F) ≠ 0)
    {P Q R : F × F} (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    (col : ∀ j, intercept (s j) P = intercept (s j) Q →
      intercept (s j) P = intercept (s j) R) :
    ∃ a b c, Safe (fun i => intercept (s i)) P Q R a b c := by
  by_cases e : ∃ j, intercept (s j) P = intercept (s j) Q
  · obtain ⟨j,g⟩ := e
    exact stored card hs odd pq pr qr g (col j g)
  exact unstored (affinePlane hs) card pr qr (fun i h => e ⟨i,h⟩)

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

open Lean InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle in
run_cmd do
  for decl in [``unstored, ``stored, ``avoidTriangle] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Untrusted axioms for {decl}: {axs}"
