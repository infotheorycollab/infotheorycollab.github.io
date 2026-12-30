import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.StepGap

/-! # Lemma 5: the three-site pattern pairing. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- `if`-congruence that ignores the `Decidable` instances. -/
theorem iteC {α : Sort*} {P Q : Prop} {iP : Decidable P} {iQ : Decidable Q} (h : P ↔ Q)
    (a b : α) : @ite α P iP a b = @ite α Q iQ a b := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun q => hp (h.2 q))]

variable {p : ℝ} {K : ℕ}

/-- The three sites of group `g`. -/
def s0 (g : Fin K) : Fin (3 * K) := ⟨3 * g.val, by have := g.isLt; omega⟩
def s1 (g : Fin K) : Fin (3 * K) := ⟨3 * g.val + 1, by have := g.isLt; omega⟩
def s2 (g : Fin K) : Fin (3 * K) := ⟨3 * g.val + 2, by have := g.isLt; omega⟩

@[simp] theorem s0_val (g : Fin K) : (s0 g).val = 3 * g.val := rfl
@[simp] theorem s1_val (g : Fin K) : (s1 g).val = 3 * g.val + 1 := rfl
@[simp] theorem s2_val (g : Fin K) : (s2 g).val = 3 * g.val + 2 := rfl

theorem s1_ne_s0 (g : Fin K) : s1 g ≠ s0 g := fun e => by
  have := congrArg Fin.val e; simp at this
theorem s2_ne_s0 (g : Fin K) : s2 g ≠ s0 g := fun e => by
  have := congrArg Fin.val e; simp at this
theorem s2_ne_s1 (g : Fin K) : s2 g ≠ s1 g := fun e => by
  have := congrArg Fin.val e; simp at this

/-- The sites outside group `g`. -/
def rest (g : Fin K) : Finset (Fin (3 * K)) := ((univ.erase (s0 g)).erase (s1 g)).erase (s2 g)

theorem mem_rest {g : Fin K} {i : Fin (3 * K)} (hi : i ∈ rest g) : i.val / 3 ≠ g.val := by
  simp only [rest, mem_erase, mem_univ, and_true] at hi
  obtain ⟨h2, h1, h0⟩ := hi
  intro e
  have : i.val = 3 * g.val ∨ i.val = 3 * g.val + 1 ∨ i.val = 3 * g.val + 2 := by omega
  rcases this with c | c | c
  · exact h0 (Fin.ext c)
  · exact h1 (Fin.ext c)
  · exact h2 (Fin.ext c)

theorem prod3 {M : Type*} [CommMonoid M] (g : Fin K) (f : Fin (3 * K) → M) :
    ∏ i, f i = f (s0 g) * f (s1 g) * f (s2 g) * ∏ i ∈ rest g, f i := by
  rw [← mul_prod_erase univ f (mem_univ (s0 g)),
    ← mul_prod_erase (univ.erase (s0 g)) f (mem_erase.2 ⟨s1_ne_s0 g, mem_univ _⟩),
    ← mul_prod_erase ((univ.erase (s0 g)).erase (s1 g)) f
      (mem_erase.2 ⟨s2_ne_s1 g, mem_erase.2 ⟨s2_ne_s0 g, mem_univ _⟩⟩)]
  unfold rest; simp only [mul_assoc]

/-- Replace the three sites of group `g`. -/
def grp (g : Fin K) (a b c : Option Bool) (h : Fin (3 * K) → Option Bool) :
    Fin (3 * K) → Option Bool := fun i =>
  if i.val = 3 * g.val then a else if i.val = 3 * g.val + 1 then b
  else if i.val = 3 * g.val + 2 then c else h i

@[simp] theorem grp_s0 (g : Fin K) (a b c) (h : Fin (3 * K) → Option Bool) :
    grp g a b c h (s0 g) = a := by simp [grp]
@[simp] theorem grp_s1 (g : Fin K) (a b c) (h : Fin (3 * K) → Option Bool) :
    grp g a b c h (s1 g) = b := by simp [grp]
@[simp] theorem grp_s2 (g : Fin K) (a b c) (h : Fin (3 * K) → Option Bool) :
    grp g a b c h (s2 g) = c := by simp [grp]

theorem grp_off (g : Fin K) (a b c) (h : Fin (3 * K) → Option Bool) {i : Fin (3 * K)}
    (hi : i.val / 3 ≠ g.val) : grp g a b c h i = h i := by
  unfold grp; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem grp_self (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    grp g (h (s0 g)) (h (s1 g)) (h (s2 g)) h = h := by
  funext i; unfold grp
  split_ifs with c0 c1 c2
  · congr 1; exact Fin.ext c0.symm
  · congr 1; exact Fin.ext c1.symm
  · congr 1; exact Fin.ext c2.symm
  · rfl

theorem grp_eq_self (g : Fin K) (h : Fin (3 * K) → Option Bool) {a b c : Option Bool}
    (ha : h (s0 g) = a) (hb : h (s1 g) = b) (hc : h (s2 g) = c) : grp g a b c h = h := by
  subst ha hb hc; exact grp_self g h

theorem grp_grp (g : Fin K) (a b c a' b' c') (h : Fin (3 * K) → Option Bool) :
    grp g a b c (grp g a' b' c' h) = grp g a b c h := by
  funext i
  by_cases hi : i.val / 3 = g.val
  · unfold grp; split_ifs <;> first | rfl | omega
  · rw [grp_off _ _ _ _ _ hi, grp_off _ _ _ _ _ hi, grp_off _ _ _ _ _ hi]

/-- Pattern (P1): lengths `(2,1,1)` with inserted bit `0`. -/
def P1 (g : Fin K) (h : Fin (3 * K) → Option Bool) : Prop :=
  h (s0 g) = some false ∧ h (s1 g) = none ∧ h (s2 g) = none

/-- Pattern (P2): lengths `(1,1,2)` with inserted bit equal to the third input bit. -/
def P2 (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool) : Prop :=
  h (s0 g) = none ∧ h (s1 g) = none ∧ h (s2 g) = some (x (s2 g))

/-- The pairing map. -/
def phi (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    Fin (3 * K) → Option Bool :=
  if P1 g h then grp g none none (some (x (s2 g))) h
  else if P2 x g h then grp g (some false) none none h else h

theorem P2_grp (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    P2 x g (grp g none none (some (x (s2 g))) h) := by simp [P2]

theorem P1_grp (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    P1 g (grp g (some false) none none h) := by simp [P1]

theorem not_P1_of_P2 {x : Fin (3 * K) → Bool} {g : Fin K} {h : Fin (3 * K) → Option Bool}
    (hP : P2 x g h) : ¬ P1 g h := fun h1 => absurd (h1.1.symm.trans hP.1) (by simp)

theorem phi_P1 {x : Fin (3 * K) → Bool} {g : Fin K} {h : Fin (3 * K) → Option Bool}
    (hP : P1 g h) : phi x g h = grp g none none (some (x (s2 g))) h := by
  unfold phi; rw [if_pos hP]

theorem phi_P2 {x : Fin (3 * K) → Bool} {g : Fin K} {h : Fin (3 * K) → Option Bool}
    (hP : P2 x g h) : phi x g h = grp g (some false) none none h := by
  unfold phi; rw [if_neg (not_P1_of_P2 hP), if_pos hP]

theorem phi_none {x : Fin (3 * K) → Bool} {g : Fin K} {h : Fin (3 * K) → Option Bool}
    (h1 : ¬ P1 g h) (h2 : ¬ P2 x g h) : phi x g h = h := by
  unfold phi; rw [if_neg h1, if_neg h2]

theorem phi_invol (x : Fin (3 * K) → Bool) (g : Fin K) :
    Function.Involutive (phi x g) := by
  intro h
  by_cases h1 : P1 g h
  · rw [phi_P1 h1, phi_P2 (P2_grp x g h), grp_grp]
    obtain ⟨a, b, c⟩ := h1
    exact grp_eq_self g h a b c
  · by_cases h2 : P2 x g h
    · rw [phi_P2 h2, phi_P1 (P1_grp g h), grp_grp]
      obtain ⟨a, b, c⟩ := h2
      exact grp_eq_self g h a b c
    · rw [phi_none h1 h2, phi_none h1 h2]

theorem phi_off (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool)
    {i : Fin (3 * K)} (hi : i.val / 3 ≠ g.val) : phi x g h i = h i := by
  unfold phi; split_ifs <;> first | rfl | exact grp_off _ _ _ _ _ hi

theorem hw_phi (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    hw p (phi x g h) = hw p h := by
  unfold hw
  rw [prod3 g (fun i => sw p (phi x g h i)), prod3 g (fun i => sw p (h i))]
  have hr : ∏ i ∈ rest g, sw p (phi x g h i) = ∏ i ∈ rest g, sw p (h i) :=
    prod_congr rfl fun i hi => by rw [phi_off x g h (mem_rest hi)]
  simp only [hr]
  by_cases h1 : P1 g h
  · rw [phi_P1 h1]; obtain ⟨a, b, c⟩ := h1
    simp only [grp_s0, grp_s1, grp_s2, a, b, c, sw]; ring
  · by_cases h2 : P2 x g h
    · rw [phi_P2 h2]; obtain ⟨a, b, c⟩ := h2
      simp only [grp_s0, grp_s1, grp_s2, a, b, c, sw]; ring
    · rw [phi_none h1 h2]

theorem Lc_phi (x : Fin (3 * K) → Bool) (g : Fin K) (h : Fin (3 * K) → Option Bool) {j : ℕ}
    (hj : j ≤ 3 * g.val) : Lc j (phi x g h) = Lc j h :=
  Lc_congr fun s hs => by rw [phi_off x g h (by omega)]

theorem Lc_s1 (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    Lc (3 * g.val + 1) h = Lc (3 * g.val) h + ell (h (s0 g)) :=
  Lc_succ (3 * g.val) (s0 g).isLt h

theorem Lc_s2 (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    Lc (3 * g.val + 2) h = Lc (3 * g.val + 1) h + ell (h (s1 g)) :=
  Lc_succ (3 * g.val + 1) (s1 g).isLt h

theorem Lc_s3 (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    Lc (3 * g.val + 3) h = Lc (3 * g.val + 2) h + ell (h (s2 g)) :=
  Lc_succ (3 * g.val + 2) (s2 g).isLt h

theorem pre_congr2 {m j : ℕ} {x x' : Fin m → Bool} {g g' : Fin m → Option Bool}
    (hx : ∀ s : Fin m, s.val < j → x s = x' s) (hg : ∀ s : Fin m, s.val < j → g s = g' s) :
    pre j x g = pre j x' g' := by
  unfold pre; congr 1
  · apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    exact hx _ (by simp at h1; exact h1.1)
  · apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    exact hg _ (by simp at h1; exact h1.1)

theorem suf_congr2 {m j : ℕ} {x x' : Fin m → Bool} {g g' : Fin m → Option Bool}
    (hx : ∀ s : Fin m, j ≤ s.val → x s = x' s) (hg : ∀ s : Fin m, j ≤ s.val → g s = g' s) :
    suf j x g = suf j x' g' := by
  unfold suf; congr 1
  · apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact hx _ (by simp)
  · apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact hg _ (by simp)

theorem out_block (x' : Fin (3 * K) → Bool) (h : Fin (3 * K) → Option Bool) (g : Fin K) :
    out x' h = pre (3 * g.val) x' h ++ (x' (s0 g) :: ((h (s0 g)).toList ++
      (x' (s1 g) :: ((h (s1 g)).toList ++ (x' (s2 g) :: ((h (s2 g)).toList ++
        suf (3 * g.val + 3) x' h)))))) := by
  rw [out_eq_pre_suf (3 * g.val), suf_succ (j := 3 * g.val) (s0 g).isLt,
    suf_succ (j := 3 * g.val + 1) (s1 g).isLt, suf_succ (j := 3 * g.val + 2) (s2 g).isLt]
  rfl

theorem zx_lt {t : ℕ} (x : Fin (3 * K) → Bool) {h : Fin (3 * K) → Option Bool} {i : Fin (3 * K)}
    (hi : Lc i.val h < t) : zx t x h i = false := by unfold zx; rw [if_pos hi]

theorem zx_ge {t : ℕ} (x : Fin (3 * K) → Bool) {h : Fin (3 * K) → Option Bool} {i : Fin (3 * K)}
    (hi : t ≤ Lc i.val h) : zx t x h i = x i := by unfold zx; rw [if_neg (by omega)]

/-- The pairing preserves `W` (the output with position `t` blanked). -/
theorem Wt_phi_P1 (x : Fin (3 * K) → Bool) (g : Fin K) {h : Fin (3 * K) → Option Bool}
    (hP : P1 g h) {t : ℕ} (ht : Lc (3 * g.val) h + 2 = t) :
    Wt t x (phi x g h) = Wt t x h := by
  set h' := phi x g h with hh'
  have e' : h' = grp g none none (some (x (s2 g))) h := phi_P1 hP
  obtain ⟨a0, a1, a2⟩ := hP
  have L0 : Lc (3 * g.val) h' = Lc (3 * g.val) h := Lc_phi x g h le_rfl
  have h's0 : h' (s0 g) = none := by rw [e']; simp
  have h's1 : h' (s1 g) = none := by rw [e']; simp
  have h's2 : h' (s2 g) = some (x (s2 g)) := by rw [e']; simp
  have L1 := Lc_s1 g h; have L2 := Lc_s2 g h; have L3 := Lc_s3 g h
  have L1' := Lc_s1 g h'; have L2' := Lc_s2 g h'; have L3' := Lc_s3 g h'
  rw [a0] at L1; rw [a1] at L2; rw [a2] at L3
  rw [h's0] at L1'; rw [h's1] at L2'; rw [h's2] at L3'
  simp only [ell, Option.toList_some, Option.toList_none, List.length_singleton,
    List.length_nil] at L1 L2 L3 L1' L2' L3'
  have hoff : ∀ i : Fin (3 * K), i.val / 3 ≠ g.val → h' i = h i := fun i hi => phi_off x g h hi
  have hpre : pre (3 * g.val) (zx t x h') h' = pre (3 * g.val) (zx t x h) h := by
    refine pre_congr2 (fun s hs => ?_) (fun s hs => hoff s (by omega))
    have : Lc s.val h' = Lc s.val h := Lc_phi x g h (by omega)
    unfold zx; rw [this]
  have hsuf : suf (3 * g.val + 3) (zx t x h') h' = suf (3 * g.val + 3) (zx t x h) h := by
    refine suf_congr2 (fun s hs => ?_) (fun s hs => hoff s (by omega))
    have m1 := Lc_mono h' hs; have m2 := Lc_mono h hs
    rw [zx_ge x (by omega), zx_ge x (by omega)]
  have hlen : (pre (3 * g.val) (zx t x h) h).length = Lc (3 * g.val) h := length_pre _ _ _
  unfold Wt Yh
  rw [out_block (zx t x h') h' g, out_block (zx t x h) h g, hpre, hsuf, h's0, h's1, h's2, a0, a1,
    a2, zx_lt x (show Lc (s0 g).val h' < t by simp; omega),
    zx_lt x (show Lc (s1 g).val h' < t by simp; omega),
    zx_ge x (show t ≤ Lc (s2 g).val h' by simp; omega),
    zx_lt x (show Lc (s0 g).val h < t by simp; omega),
    zx_ge x (show t ≤ Lc (s1 g).val h by simp; omega),
    zx_ge x (show t ≤ Lc (s2 g).val h by simp; omega)]
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    show t - (pre (3 * g.val) (zx t x h) h).length = 2 by omega]
  rfl

theorem Wt_phi (x : Fin (3 * K) → Bool) (g : Fin K) {h : Fin (3 * K) → Option Bool}
    (hP : P1 g h ∨ P2 x g h) {t : ℕ} (ht : Lc (3 * g.val) h + 2 = t) :
    Wt t x (phi x g h) = Wt t x h := by
  rcases hP with h1 | h2
  · exact Wt_phi_P1 x g h1 ht
  · have hq : P1 g (phi x g h) := by rw [phi_P2 h2]; exact P1_grp g h
    have := Wt_phi_P1 x g hq (t := t) (by rw [Lc_phi x g h le_rfl]; exact ht)
    rw [phi_invol x g h] at this
    exact this.symm

/-- On (P1) position `t` is the genuine position of site `3g+1`. -/
theorem gen_Ft_P1 (x : Fin (3 * K) → Bool) (g : Fin K) {h : Fin (3 * K) → Option Bool}
    (hP : P1 g h) {t : ℕ} (ht : Lc (3 * g.val) h + 2 = t) :
    genAt t h ∧ Ft t x h = x (s1 g) := by
  have L1 := Lc_s1 g h
  rw [hP.1] at L1
  simp only [ell, Option.toList_some, List.length_singleton] at L1
  have hL : Lc (s1 g).val h = t := by simp; omega
  refine ⟨⟨s1 g, hL⟩, ?_⟩
  have gg := out_get_genuine (zx t x h) h (s1 g)
  rw [hL, zx_ge x (by omega)] at gg
  unfold Ft Yh; rw [gg]; cases x (s1 g) <;> simp

/-- On (P2) position `t` is the genuine position of site `3g+2`. -/
theorem gen_Ft_P2 (x : Fin (3 * K) → Bool) (g : Fin K) {h : Fin (3 * K) → Option Bool}
    (hP : P2 x g h) {t : ℕ} (ht : Lc (3 * g.val) h + 2 = t) :
    genAt t h ∧ Ft t x h = x (s2 g) := by
  have L1 := Lc_s1 g h; have L2 := Lc_s2 g h
  rw [hP.1] at L1; rw [hP.2.1] at L2
  simp only [ell, Option.toList_none, List.length_nil] at L1 L2
  have hL : Lc (s2 g).val h = t := by simp; omega
  refine ⟨⟨s2 g, hL⟩, ?_⟩
  have gg := out_get_genuine (zx t x h) h (s2 g)
  rw [hL, zx_ge x (by omega)] at gg
  unfold Ft Yh; rw [gg]; cases x (s2 g) <;> simp

/-- The pairing events at step `t` for group `g`, with bit value `b` at position `t`. -/
def Qg (x : Fin (3 * K) → Bool) (b : Bool) (t : ℕ) (g : Fin K) (h : Fin (3 * K) → Option Bool) :
    Prop :=
  x (s1 g) ≠ x (s2 g) ∧ Lc (3 * g.val) h + 2 = t ∧
    ((P1 g h ∧ x (s1 g) = b) ∨ (P2 x g h ∧ x (s2 g) = b))

theorem Qg_phi (x : Fin (3 * K) → Bool) (b : Bool) (t : ℕ) (g : Fin K)
    {h : Fin (3 * K) → Option Bool} (hq : Qg x b t g h) : Qg x (!b) t g (phi x g h) := by
  obtain ⟨hd, ht, hc⟩ := hq
  refine ⟨hd, by rw [Lc_phi x g h le_rfl]; exact ht, ?_⟩
  rcases hc with ⟨h1, hb⟩ | ⟨h2, hb⟩
  · right; rw [phi_P1 h1]; refine ⟨P2_grp x g h, ?_⟩
    rw [← hb]; cases e1 : x (s1 g) <;> cases e2 : x (s2 g) <;> simp_all
  · left; rw [phi_P2 h2]; refine ⟨P1_grp g h, ?_⟩
    rw [← hb]; cases e1 : x (s1 g) <;> cases e2 : x (s2 g) <;> simp_all

theorem Qg_phi_iff (x : Fin (3 * K) → Bool) (b : Bool) (t : ℕ) (g : Fin K)
    (h : Fin (3 * K) → Option Bool) : Qg x (!b) t g (phi x g h) ↔ Qg x b t g h := by
  constructor
  · intro hq
    have := Qg_phi x (!b) t g hq
    rwa [phi_invol x g h, Bool.not_not] at this
  · exact Qg_phi x b t g

theorem Qg_uniq (x : Fin (3 * K) → Bool) (b b' : Bool) (t : ℕ) (h : Fin (3 * K) → Option Bool)
    (g g' : Fin K) (hq : Qg x b t g h) (hq' : Qg x b' t g' h) : g = g' := by
  have e : Lc (3 * g.val) h = Lc (3 * g'.val) h := by have := hq.2.1; have := hq'.2.1; omega
  rcases lt_trichotomy g.val g'.val with c | c | c
  · exact absurd e (Lc_strictMono h (by omega) (by have := g'.isLt; omega)).ne
  · exact Fin.ext c
  · exact absurd e.symm (Lc_strictMono h (by omega) (by have := g.isLt; omega)).ne

theorem Qg_gen (x : Fin (3 * K) → Bool) (b : Bool) {t : ℕ} {g : Fin K}
    {h : Fin (3 * K) → Option Bool} (hq : Qg x b t g h) : genAt t h ∧ Ft t x h = b := by
  obtain ⟨_, ht, hc⟩ := hq
  rcases hc with ⟨h1, hb⟩ | ⟨h2, hb⟩
  · obtain ⟨a, c⟩ := gen_Ft_P1 x g h1 ht; exact ⟨a, c.trans hb⟩
  · obtain ⟨a, c⟩ := gen_Ft_P2 x g h2 ht; exact ⟨a, c.trans hb⟩

/-- The paired events at step `t`. -/
def Ev (x : Fin (3 * K) → Bool) (b : Bool) (t : ℕ) (h : Fin (3 * K) → Option Bool) : Prop :=
  ∃ g, Qg x b t g h

theorem ite_exists_sum {ι : Type*} [Fintype ι] (Q : ι → Prop)
    (huniq : ∀ i j, Q i → Q j → i = j) (w : Prop) (a : ℝ) :
    (if (∃ i, Q i) ∧ w then a else 0) = ∑ i, if Q i ∧ w then a else 0 := by
  by_cases h : ∃ i, Q i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · by_cases hw : w
      · rw [if_pos ⟨⟨i, hi⟩, hw⟩, if_pos ⟨hi, hw⟩]
      · rw [if_neg (fun h => hw h.2), if_neg (fun h => hw h.2)]
    · intro j _ hj; rw [if_neg]; exact fun h => hj (huniq j i h.1 hi)
    · simp
  · rw [if_neg (fun h' => h h'.1)]; symm
    exact sum_eq_zero fun i _ => if_neg (fun h' => h ⟨i, h'.1⟩)

theorem Ev_class_eq (hp : 0 < p) (hp1 : p < 1) (x : Fin (3 * K) → Bool) (t : ℕ)
    (h : Fin (3 * K) → Option Bool) :
    (∑ h', if Ev x false t h' ∧ Wt t x h' = Wt t x h then hw p h' else 0) =
      ∑ h', if Ev x true t h' ∧ Wt t x h' = Wt t x h then hw p h' else 0 := by
  have hL : ∀ (b : Bool) (h' : Fin (3 * K) → Option Bool),
      (if Ev x b t h' ∧ Wt t x h' = Wt t x h then hw p h' else 0) =
        ∑ g, if Qg x b t g h' ∧ Wt t x h' = Wt t x h then hw p h' else 0 := by
    intro b h'
    have := ite_exists_sum (fun g => Qg x b t g h') (fun g g' => Qg_uniq x _ _ t _ g g')
      (Wt t x h' = Wt t x h) (hw p h')
    unfold Ev; convert this
  rw [sum_congr rfl fun h' _ => hL false h', sum_congr rfl fun h' _ => hL true h']
  rw [sum_comm, sum_comm (f := fun h' g => if Qg x true t g h' ∧ Wt t x h' = Wt t x h
    then hw p h' else 0)]
  refine sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (phi_invol x g))
    (fun h' => if Qg x true t g h' ∧ Wt t x h' = Wt t x h then hw p h' else 0)]
  refine sum_congr rfl fun h' _ => ?_
  change _ = (if Qg x true t g (phi x g h') ∧ Wt t x (phi x g h') = Wt t x h
    then hw p (phi x g h') else 0)
  have hiff := Qg_phi_iff x false t g h'
  simp only [Bool.not_false] at hiff
  by_cases hq : Qg x false t g h'
  · have hP : P1 g h' ∨ P2 x g h' := by
      rcases hq.2.2 with ⟨a, _⟩ | ⟨a, _⟩
      · exact Or.inl a
      · exact Or.inr a
    have hW := Wt_phi x g hP hq.2.1
    by_cases hw' : Wt t x h' = Wt t x h
    · rw [if_pos ⟨hq, hw'⟩, if_pos ⟨hiff.2 hq, hW.trans hw'⟩, hw_phi]
    · rw [if_neg (fun e => hw' e.2), if_neg (fun e => hw' (hW.symm.trans e.2))]
  · rw [if_neg (fun e => hq e.1), if_neg (fun e => hq (hiff.1 e.1))]

/-- Marginal mass of a pattern on three sites. -/
theorem sum_pattern (g : Fin K) (a b c : Option Bool) :
    (∑ h : Fin (3 * K) → Option Bool,
      if h (s0 g) = a ∧ h (s1 g) = b ∧ h (s2 g) = c then hw p h else 0) =
      sw p a * sw p b * sw p c := by
  set F : Fin (3 * K) → Option Bool → ℝ := fun i s =>
    sw p s * (if i = s0 g then (if s = a then 1 else 0) else if i = s1 g then
      (if s = b then 1 else 0) else if i = s2 g then (if s = c then 1 else 0) else 1) with hF
  have e1 : ∀ h : Fin (3 * K) → Option Bool,
      (if h (s0 g) = a ∧ h (s1 g) = b ∧ h (s2 g) = c then hw p h else 0) = ∏ i, F i (h i) := by
    intro h
    unfold hw
    rw [prod3 g (fun i => F i (h i)), prod3 g (fun i => sw p (h i))]
    have hr : ∏ i ∈ rest g, F i (h i) = ∏ i ∈ rest g, sw p (h i) := by
      refine prod_congr rfl fun i hi => ?_
      simp only [rest, mem_erase] at hi
      simp [hF, hi.1, hi.2.1, hi.2.2.1]
    rw [hr]
    simp only [hF, if_true, (s1_ne_s0 g), (s2_ne_s0 g), (s2_ne_s1 g), if_false]
    by_cases ha : h (s0 g) = a <;> by_cases hb : h (s1 g) = b <;> by_cases hc : h (s2 g) = c <;>
      simp [ha, hb, hc]
  simp only [e1]
  rw [← Fintype.prod_sum F, prod3 g (fun i => ∑ s, F i s)]
  have hr : ∏ i ∈ rest g, ∑ s, F i s = 1 := by
    refine prod_eq_one fun i hi => ?_
    simp only [rest, mem_erase] at hi
    simp [hF, hi.1, hi.2.1, hi.2.2.1, sw] <;> ring
  rw [hr]
  simp [hF, (s1_ne_s0 g), (s2_ne_s0 g), (s2_ne_s1 g)]

/-- Number of groups whose last two bits differ. -/
def Gc (x : Fin (3 * K) → Bool) : ℕ := (univ.filter fun g : Fin K => x (s1 g) ≠ x (s2 g)).card

theorem sum_Ev (x : Fin (3 * K) → Bool) :
    ∑ t ∈ range (2 * (3 * K)), ∑ h : Fin (3 * K) → Option Bool,
      (if Ev x false t h then hw p h else 0) = (Gc x : ℝ) * (p / 2 * (1 - p) ^ 2) := by
  have e1 : ∀ t h, (if Ev x false t h then hw p h else 0) =
      ∑ g, if Qg x false t g h then hw p h else 0 := by
    intro t h
    have := ite_exists_sum (fun g => Qg x false t g h) (fun g g' => Qg_uniq x _ _ t h g g') True
      (hw p h)
    simp only [and_true] at this
    unfold Ev; convert this
  rw [sum_congr rfl fun t _ => sum_congr rfl fun h _ => e1 t h]
  rw [sum_congr rfl fun t _ => sum_comm, sum_comm, sum_congr rfl fun g _ => sum_comm]
  have e2 : ∀ g : Fin K, ∑ h : Fin (3 * K) → Option Bool,
      ∑ t ∈ range (2 * (3 * K)), (if Qg x false t g h then hw p h else 0) =
      if x (s1 g) ≠ x (s2 g) then p / 2 * (1 - p) ^ 2 else 0 := by
    intro g
    have e3 : ∀ h : Fin (3 * K) → Option Bool,
        ∑ t ∈ range (2 * (3 * K)), (if Qg x false t g h then hw p h else 0) =
        if x (s1 g) ≠ x (s2 g) ∧
          ((P1 g h ∧ x (s1 g) = false) ∨ (P2 x g h ∧ x (s2 g) = false)) then hw p h else 0 := by
      intro h
      have hlt : Lc (3 * g.val) h + 2 < 2 * (3 * K) := by
        have := Lc_le_two_mul (3 * g.val) h; have := g.isLt; omega
      rw [sum_eq_single (Lc (3 * g.val) h + 2)]
      · unfold Qg; exact iteC (by simp) _ _
      · intro t _ ht; rw [if_neg]; exact fun q => ht q.2.1.symm
      · intro hn; exact absurd (mem_range.2 hlt) hn
    simp only [e3]
    by_cases hd : x (s1 g) ≠ x (s2 g)
    · rw [if_pos hd]
      cases e1 : x (s1 g)
      · have e2 : x (s2 g) = true := by cases e : x (s2 g) <;> simp_all
        have := sum_pattern (p := p) g (some false) none none
        rw [show p / 2 * (1 - p) ^ 2 = sw p (some false) * sw p none * sw p none by
          simp only [sw]; ring, ← this]
        refine sum_congr rfl fun h _ => iteC ?_ _ _
        simp [P1, P2, e2, hd]
      · have e2 : x (s2 g) = false := by cases e : x (s2 g) <;> simp_all
        have := sum_pattern (p := p) g none none (some (x (s2 g)))
        simp only [sw] at this
        rw [show p / 2 * (1 - p) ^ 2 = (1 - p) * (1 - p) * (p / 2) by ring, ← this]
        refine sum_congr rfl fun h _ => iteC ?_ _ _
        simp [P1, P2, e2, hd]
    · rw [if_neg hd]; exact sum_eq_zero fun h _ => if_neg (fun q => hd q.1)
  simp only [e2]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
