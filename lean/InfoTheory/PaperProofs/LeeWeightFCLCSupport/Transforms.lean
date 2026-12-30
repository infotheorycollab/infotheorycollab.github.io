module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Alphabet transformations, separable compression and packing converses. -/
@[expose] public section
noncomputable section

/-! ## Transforms -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q Q k t T r n a b : ℕ} [NeZero q] [NeZero Q] {m : Mode}

def Regular (q M D r : ℕ) [NeZero q] :=
  ∃ p : Fin M → Word q r, ∀ i j, i ≠ j → D ≤ leeDist (p i) (p j)
def regMin (q M D : ℕ) [NeZero q] := sInf {r | Regular q M D r}

def tau (x : ZMod q) (i : Fin (half q)) : ZMod 2 :=
  if i.val < x.val ∧ x.val ≤ i.val + half q then 1 else 0

omit [NeZero q] in
theorem append_dist (u u' : Word q a) (v v' : Word q b) :
    leeDist (Fin.append u v) (Fin.append u' v') = leeDist u u' + leeDist v v' := by
  simp only [leeDist, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem regular_spec (hq : 2 ≤ q) (M D : ℕ) :
    IsLeast {r | Regular q M D r} (regMin q M D) := by
  refine ⟨Nat.sInf_mem ⟨D*M, fun i => path q (D*M) (D*i.val), ?_⟩, fun _ h => Nat.sInf_le h⟩
  have hb (i : Fin M) : D*i.val ≤ D*M*half q :=
    (Nat.mul_le_mul_left D i.isLt.le).trans
      (by simpa using Nat.mul_le_mul_left (D*M) (show 1 ≤ half q by unfold half; omega))
  intro i j hne
  rw [path_dist (hb i) (hb j)]
  unfold gap
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h|h
  · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm; omega
  · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm; omega

theorem regular_upper (hq : 2 ≤ q) : red .wt q 1 t ≤ regMin q (2*t+1) (2*t) := by
  obtain ⟨p,hp⟩ := (regular_spec hq (2*t+1) (2*t)).1
  let f (i : ℕ) : Fin (2*t+1) := ⟨i%(2*t+1),Nat.mod_lt _ (by omega)⟩
  refine red_le ⟨fun i => p (f i), trivial, Chain.of_lt ?_⟩
  intro i j hij _
  by_cases h : f i = f j
  · have hm : Nat.ModEq (2*t+1) i j := congrArg Fin.val h
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hm.dvd').trans (Nat.le_add_right _ _)
  · have := hp _ _ h
    omega

omit [NeZero q] [NeZero Q] in
theorem expand_word (f : ZMod q → Word Q n) (D : ℕ)
    (hf : ∀ x y, D * lee (x-y) ≤ leeDist (f x) (f y)) (r : ℕ) :
    ∃ F : Word q r → Word Q (n*r), ∀ x y, D * leeDist x y ≤ leeDist (F x) (F y) := by
  induction r with
  | zero => exact ⟨fun _ => 0,fun _ _ => by simp [leeDist]⟩
  | succ r ih =>
    obtain ⟨F,hF⟩ := ih
    rw [show n*(r+1) = n+n*r by ring]
    refine ⟨fun x => Fin.append (f (x 0)) (F (fun i => x i.succ)), fun x y => ?_⟩
    rw [append_dist]
    conv_lhs => rw [leeDist, Fin.sum_univ_succ, Nat.mul_add]
    exact Nat.add_le_add (hf _ _) (hF _ _)

omit [NeZero q] [NeZero Q] in
theorem expand_shape (f : ZMod q → Word Q n) (D : ℕ)
    (hf : ∀ x y, D * lee (x-y) ≤ leeDist (f x) (f y))
    {p : ℕ → Word q r} (hs : Shape m T p) :
    ∃ c : ℕ → Word Q (n*r), Shape m T c ∧ ∀ i j, D * leeDist (p i) (p j) ≤ leeDist (c i) (c j) := by
  cases m with
  | wt =>
    obtain ⟨F,hF⟩ := expand_word f D hf r
    exact ⟨F ∘ p,trivial,fun _ _ => hF _ _⟩
  | bin =>
    obtain ⟨b,rfl⟩ := hs
    obtain ⟨F,hF⟩ := expand_word f D hf r
    exact ⟨fun i => F (b (i/T)),⟨F ∘ b,rfl⟩,fun _ _ => hF _ _⟩
  | sep =>
    obtain ⟨a,b,rfl,u,v,rfl⟩ := hs
    obtain ⟨F,hF⟩ := expand_word f D hf a
    obtain ⟨G,hG⟩ := expand_word f D hf b
    rw [Nat.mul_add]
    refine ⟨fun i => Fin.append (F (u (i%T))) (G (v (i/T))),
      ⟨_,_,rfl,F ∘ u,G ∘ v,rfl⟩,fun i j => ?_⟩
    simp only [Fin.cast_refl, id_eq, append_dist, Nat.mul_add]
    exact Nat.add_le_add (hF _ _) (hG _ _)

theorem expand_red (hq : 2 ≤ q) (hT : 0 < T) (f : ZMod q → Word Q n)
    (hf : ∀ x y, lee (x-y) ≤ leeDist (f x) (f y)) :
    red m Q T t ≤ n * red m q T t := by
  obtain ⟨p,hs,hp⟩ := (red_spec (t := t) (m := m) hq hT).1
  obtain ⟨c,hc,hd⟩ := expand_shape f 1 (by simpa using hf) hs
  simp only [one_mul] at hd
  exact red_le ⟨c,hc,fun i j h => (hp i j h).trans (Nat.add_le_add_left (hd i j) _)⟩

theorem red_mono (hq : 2 ≤ q) (h : q ≤ Q) (hT : 0 < T) :
    red m Q T t ≤ red m q T t := by
  let f (x : ZMod q) : Word Q 1 := fun _ => ↑x.val
  have hf (x y : ZMod q) : lee (x-y) ≤ leeDist (f x) (f y) := by
    simp only [leeDist, f, Fin.sum_univ_one]
    have hx := x.val_lt
    have hy := y.val_lt
    unfold lee
    rw [sub_value, sub_value (q := Q), ZMod.val_natCast_of_lt (hx.trans_le h),
      ZMod.val_natCast_of_lt (hy.trans_le h)]
    split_ifs <;> omega
  simpa using expand_red (m := m) (t := t) hq hT f hf

theorem interval_count (n x y : ℕ) :
    (∑ i : Fin n, if i.val < x ∧ y ≤ i.val + n then 1 else 0) = min x n - (y-n) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < x ∧ y ≤ i+n then (1:ℕ) else 0), sum_boole]
  have he : (range n).filter (fun i => i < x ∧ y ≤ i+n) = Ico (y-n) (min x n) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [he, Nat.card_Ico, Nat.cast_id]

theorem tau_aux (he : 2 ∣ q) (x y : ZMod q) (h : x.val ≤ y.val) :
    leeDist (tau x) (tau y) = lee (y-x) := by
  let c (a b : ZMod q) (i : Fin (half q)) : ℕ :=
    if i.val < a.val ∧ b.val ≤ i.val + half q then 1 else 0
  have ha (i : Fin (half q)) : lee (tau x i - tau y i) + 2*c x y i = c x x i + c y y i := by
    unfold tau c
    split_ifs <;> first | decide | omega
  have hd := sum_congr (s₁ := univ) rfl (fun i _ => ha i)
  simp only [sum_add_distrib, ← mul_sum, c, interval_count] at hd
  unfold leeDist lee
  rw [ZMod.val_sub h]
  have hx := x.val_lt
  have hy := y.val_lt
  unfold half at *
  unfold lee at hd
  omega

theorem tau_dist (he : 2 ∣ q) (x y : ZMod q) : leeDist (tau x) (tau y) = lee (x-y) := by
  rcases le_total x.val y.val with h|h
  · rw [tau_aux he x y h, lee_symm]
  · rw [dist_symm, tau_aux he y x h]

theorem even_lower (hq : 2 ≤ q) (he : 2 ∣ q) (hT : 0 < T) :
    red m 2 T t ≤ half q * red m q T t :=
  expand_red hq hT tau (fun x y => (tau_dist he x y).ge)

def clamp (T h L i : ℕ) := L*(i/T) + min (i%T/h) (L-1)

theorem clamp_div (hL : 0 < n) (i : ℕ) : clamp T a n i / n = i/T := by
  unfold clamp
  rw [Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega : min (i%T/a) (n-1) < n), Nat.add_zero]

theorem clamp_gap (ha : 0 < a) (hL : 0 < n) (hl : a*n ≤ T)
    {i j : ℕ} (hij : i/T < j/T) :
    a * (clamp T a n j - clamp T a n i) < j-i+a := by
  have ht : 0 < T := (Nat.mul_pos ha hL).trans_le hl
  let R := T-a*n
  have hb (x : ℕ) : a * clamp T a n x + R * (x/T) ≤ x ∧
      x < a * clamp T a n x + R * (x/T) + R + a := by
    have he : a * clamp T a n x + R * (x/T) =
        T*(x/T) + a*min (x%T/a) (n-1) := by
      unfold clamp
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_right_comm, ← Nat.add_mul,
        show a*n + R = T by unfold R; omega]
    rw [he]
    have hx := Nat.mod_add_div x T
    have hu := Nat.mod_lt x ht
    have hv := Nat.mod_add_div (x%T) a
    have hw := Nat.mod_lt (x%T) ha
    have h₁ := Nat.mul_le_mul_left a (min_le_left (x%T/a) (n-1))
    constructor
    · omega
    · rcases le_total (x%T/a) (n-1) with h|h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h, Nat.mul_sub, Nat.mul_one]
        have := Nat.mul_le_mul_left a hL
        rw [Nat.mul_one] at this
        unfold R
        omega
  have hm := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hij)
  rw [Nat.mul_succ] at hm
  rw [Nat.mul_sub]
  have := (hb i).2
  have := (hb j).1
  omega

omit [NeZero q] in
theorem clamp_shape (hn : 0 < n) {p : ℕ → Word q r} (hs : Shape m n p) :
    Shape m T (fun i => p (clamp T a n i)) := by
  cases m with
  | wt => trivial
  | bin =>
    obtain ⟨b,rfl⟩ := hs
    exact ⟨b,funext fun i => congrArg b (clamp_div hn i)⟩
  | sep =>
    obtain ⟨b,c,e,u,v,rfl⟩ := hs
    refine ⟨b,c,e,fun i => u (min (i/a) (n-1)),v,?_⟩
    have he (i : ℕ) : clamp T a n i % n = min (i%T/a) (n-1) := by
      unfold clamp
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [he, clamp_div hn]

omit [NeZero q] in
theorem clamp_chain (ha : 0 < a) (hn : 0 < n) (hl : a*n ≤ T)
    {p : ℕ → Word q r} (hp : Chain n ((t+(a-1))/a) p)
    {c : ℕ → Word Q k} (hd : ∀ i j,
      a * leeDist (p (clamp T a n i)) (p (clamp T a n j)) ≤ leeDist (c i) (c j)) :
    Chain T t c := by
  refine Chain.of_lt (fun i j hij hne => ?_)
  have hg := (show i/T ≤ j/T from Nat.div_le_div_right hij.le).lt_of_ne hne
  have hc : clamp T a n i < clamp T a n j := by
    by_contra! h
    have hm : clamp T a n j/n ≤ clamp T a n i/n := Nat.div_le_div_right h
    rw [clamp_div hn, clamp_div hn] at hm
    omega
  have hh := Nat.mul_le_mul_left a (hp (clamp T a n i) (clamp T a n j)
    (by rwa [clamp_div hn, clamp_div hn]))
  unfold gap at hh
  rw [Nat.sub_eq_zero_of_le hc.le, zero_add, Nat.mul_add, mul_left_comm a 2,
    Nat.mul_one, Nat.mul_add] at hh
  have := Nat.mod_add_div (t+(a-1)) a
  have := Nat.mod_lt (t+(a-1)) ha
  have := clamp_gap ha hn hl hg
  have := hd i j
  omega

theorem binary_lee (x : ZMod 2) : lee x = x.val := by
  have := x.val_lt
  unfold lee; omega

theorem lift_upper (hq : 2 ≤ q) (hT : half q ≤ T) :
    red m q T t ≤ red m 2 (T / half q) ((t + (half q - 1))/half q) := by
  have ha : 0 < half q := by unfold half; omega
  have hn : 0 < T / half q := Nat.div_pos hT ha
  obtain ⟨p,hs,hp⟩ := (red_spec (m := m) (t := (t+(half q-1))/half q) (q := 2)
    (by decide) hn).1
  let f (x : ZMod 2) : Word q 1 := fun _ => ↑(x.val * half q)
  have hf (x y : ZMod 2) : half q * lee (x-y) ≤ leeDist (f x) (f y) := by
    have hx : x.val * half q ≤ half q := by
      simpa using Nat.mul_le_mul_right (half q) (show x.val ≤ 1 by have := x.val_lt; omega)
    have hy : y.val * half q ≤ half q := by
      simpa using Nat.mul_le_mul_right (half q) (show y.val ≤ 1 by have := y.val_lt; omega)
    simp only [f, leeDist, Fin.sum_univ_one, lee_nat hx hy, binary_lee, gap]
    rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul, mul_comm]
    apply Nat.mul_le_mul_right
    have := x.val_lt
    have := y.val_lt
    rw [sub_value]
    split <;> omega
  obtain ⟨c,hc,hd⟩ := expand_shape f (half q) hf (clamp_shape (a := half q) (T := T) hn hs)
  have hu := red_le (m := m) (T := T) (t := t) (q := q) (r := 1 * red m 2
    (T / half q) ((t + (half q - 1))/half q)) ⟨c,hc,
      clamp_chain ha hn (Nat.mul_div_le _ _) hp hd⟩
  simpa using hu

theorem bin_transfer (hq : 2 ≤ q) (hT : 0 < T) :
    red .wt q T t ≤ red .sep q T t ∧ red .sep q T t ≤ red .bin q T t ∧
    red .bin q T t ≤ T * red .wt q 1 ((t+(T-1))/T) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,_,hp⟩ := (red_spec (m := .sep) (t := t) hq hT).1
    exact red_le ⟨p,trivial,hp⟩
  · obtain ⟨p,⟨b,rfl⟩,hp⟩ := (red_spec (m := .bin) (t := t) hq hT).1
    exact red_le ⟨_,shape_bin b,hp⟩
  · obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := (t+(T-1))/T) hq (show 0 < 1 by decide)).1
    let f (x : ZMod q) : Word q T := fun _ => x
    have hf (x y : ZMod q) : T * lee (x-y) ≤ leeDist (f x) (f y) := by simp [f,leeDist]
    obtain ⟨F,hF⟩ := expand_word f T hf (red .wt q 1 ((t+(T-1))/T))
    refine red_le ⟨fun i => F (p (i/T)), shape_bin (F ∘ p),
      clamp_chain hT (show 0 < 1 by decide) (by simp) hp ?_⟩
    intro i j
    simpa [clamp] using hF (p (i/T)) (p (j/T))

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Gray -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q k t T r n a b : ℕ} [NeZero q] {m : Mode}

def SepBound (T t a : ℕ) (v : ℕ → Word q b) :=
  ∀ i j, i < j → 2*t+T ≤ T*(j-i) + min (a*half q) (T-1) + leeDist (v i) (v j)

omit [NeZero q] in
theorem self_dist (x : Word q k) : leeDist x x = 0 := by simp [leeDist,lee]

theorem sep_iff (hT : 0 < T) :
    Feasible .sep q T t r ↔ ∃ a b, r = a+b ∧ ∃ v : ℕ → Word q b, SepBound T t a v := by
  constructor
  · rintro ⟨p,⟨a,b,rfl,u,v,rfl⟩,hp⟩
    refine ⟨a,b,rfl,v,fun i j hij => ?_⟩
    have h (x : ℕ) (hx : x < T) :
        2*t+1 ≤ T*j-(T*i+x) + (leeDist (u x) (u 0) + leeDist (v i) (v j)) := by
      have h₁ : (T*i+x)/T = i := by rw [Nat.mul_add_div hT,Nat.div_eq_of_lt hx,add_zero]
      have h₂ : T*j/T = j := Nat.mul_div_cancel_left j hT
      have h₃ : (T*i+x)%T = x := by rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
      have hh := hp (T*i+x) (T*j) (by rw [h₁,h₂]; omega)
      have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at hm
      simp only [Fin.cast_refl,id_eq,h₁,h₂,h₃,Nat.mul_mod_right,append_dist,gap] at hh
      omega
    have h₁ := h 0 hT
    rw [self_dist] at h₁
    have h₂ := h (T-1) (by omega)
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at hm
    have := dist_bound (u (T-1)) (u 0)
    rw [Nat.mul_sub]
    omega
  · rintro ⟨a,b,rfl,v,hv⟩
    let u (x : ℕ) := path q a (min x (a*half q))
    refine ⟨fun i => Fin.append (u (i%T)) (v (i/T)),⟨a,b,rfl,u,v,rfl⟩,Chain.of_lt ?_⟩
    intro i j hij hne
    have h := hv (i/T) (j/T) ((show i/T ≤ j/T from Nat.div_le_div_right hij.le).lt_of_ne hne)
    rw [Nat.mul_sub] at h
    have := Nat.mod_add_div i T
    have := Nat.mod_add_div j T
    have := Nat.mod_lt i hT
    have := Nat.mod_lt j hT
    unfold u
    rw [append_dist, path_dist (min_le_right _ _) (min_le_right _ _)]
    unfold gap
    omega

theorem parity (he : 2 ∣ q) (x y : Word q n) :
    leeDist x y % 2 = (wt x + wt y) % 2 := by
  have hi (a b : ZMod q) : lee (a-b) % 2 = (lee a + lee b) % 2 := by
    have := a.val_lt
    have := b.val_lt
    unfold lee
    rw [sub_value]
    split <;> omega
  unfold leeDist wt
  rw [← sum_add_distrib]
  suffices h : ∀ s : Finset (Fin n),
      (∑ i ∈ s, lee (x i-y i)) % 2 = (∑ i ∈ s, (lee (x i) + lee (y i))) % 2 from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [sum_insert h, sum_insert h, Nat.add_mod, hi, ih, ← Nat.add_mod]

theorem gray_pair :
    ∃ g : ZMod 2 → ZMod 2 → ZMod 4, ∀ a b c d,
      lee (g a b - g c d) = lee (a-c) + lee (b-d) := by
  have h : ∀ a b : ZMod 2, ∃ y : ZMod 4, tau y 0 = a ∧ tau y 1 = b := by decide
  choose g h₁ h₂ using h
  refine ⟨g,fun a b c d => ?_⟩
  rw [← tau_dist (by decide : 2 ∣ 4)]
  change (∑ i : Fin 2, lee (tau (g a b) i - tau (g c d) i)) = _
  rw [Fin.sum_univ_two,h₁,h₁,h₂,h₂]

theorem compress (n : ℕ) :
    ∃ f : Word 2 n → Word 4 ((n+1)/2), ∀ x y, leeDist (f x) (f y) = leeDist x y := by
  obtain ⟨g,hg⟩ := gray_pair
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun _ => 0, fun _ _ => by simp [leeDist]⟩
    | 1 =>
      refine ⟨fun x _ => g (x 0) 0, fun x y => ?_⟩
      change (∑ _ : Fin 1, lee (g (x 0) 0 - g (y 0) 0)) = leeDist x y
      simp only [leeDist,Fin.sum_univ_one,hg,sub_self]
      simp [lee]
    | n+2 =>
      obtain ⟨f,hf⟩ := ih n (by omega)
      rw [show (n+2+1)/2 = (n+1)/2+1 by omega]
      refine ⟨fun x => Fin.cons (g (x 0) (x 1)) (f (fun i => x i.succ.succ)),fun x y => ?_⟩
      rw [leeDist,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hg]
      unfold leeDist at hf
      rw [hf,leeDist,Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc]
      rfl

def checkBit (x : Word 2 b) : ZMod 2 := ↑(wt x % 2)

theorem checkBit_dist (x y : Word 2 b) :
    lee (checkBit x - checkBit y) = leeDist x y % 2 := by
  have := parity (by decide : 2 ∣ 2) x y
  rw [binary_lee, sub_value, checkBit, checkBit, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
  split <;> omega

theorem balance_odd {v : ℕ → Word 2 b} (hT : 0 < T) (ha : a%2 = 1)
    (hb : b%2 = 1) (hv : SepBound T t a v) :
    ∃ a' b', a'+b'=a+b ∧ a'%2=0 ∧ b'%2=0 ∧ ∃ v' : ℕ → Word 2 b', SepBound T t a' v' := by
  simp only [SepBound,show half 2 = 1 by decide,mul_one] at hv ⊢
  by_cases h : a < T-1
  · cases b with
    | zero => omega
    | succ b =>
      refine ⟨a+1,b,by omega,by omega,by omega,fun i j => v i j.succ,fun i j hij => ?_⟩
      have hh := hv i j hij
      rw [leeDist, Fin.sum_univ_succ] at hh
      have hl := lee_bound (v i 0-v j 0)
      change _ ≤ 1 at hl
      dsimp only [leeDist]
      omega
  · refine ⟨a-1,b+1,by omega,by omega,by omega,
      fun i => Fin.cons (checkBit (v i)) (v i),fun i j hij => ?_⟩
    have hh := hv i j hij
    rw [leeDist, Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,checkBit_dist]
    by_cases he : a = T-1
    · have ht : T = 2 * (T/2) := by omega
      have hp : T*(j-i) = 2*((T/2)*(j-i)) := by rw [← mul_assoc, ← ht]
      unfold leeDist at *
      omega
    · unfold leeDist at *; omega

theorem sep_compress (hT : 0 < T) (hs : Feasible .sep 2 T t r) :
    Feasible .sep 4 T t ((r+1)/2) := by
  obtain ⟨a,b,rfl,v,hv⟩ := (sep_iff hT).mp hs
  have he : ∃ a' b', a'+b'=a+b ∧ (a'%2=0 ∨ b'%2=0) ∧
      ∃ v' : ℕ → Word 2 b', SepBound T t a' v' := by
    by_cases h : a%2=0 ∨ b%2=0
    · exact ⟨a,b,rfl,h,v,hv⟩
    obtain ⟨x,y,hxy,hx,_,hw⟩ := balance_odd hT (by omega) (by omega) hv
    exact ⟨x,y,hxy,Or.inl hx,hw⟩
  obtain ⟨x,y,hxy,hp,w,hw⟩ := he
  obtain ⟨f,hf⟩ := compress y
  refine (sep_iff hT).mpr ⟨(x+1)/2,(y+1)/2,by omega,f ∘ w,fun i j hij => ?_⟩
  have hh := hw i j hij
  simp only [Function.comp_apply,hf,show half 4 = 2 by decide,show half 2 = 1 by decide] at hh ⊢
  omega

theorem gray (hT : 0 < T) :
    red m 4 T t = (red m 2 T t + 1)/2 := by
  have hl := even_lower (m := m) (q := 4) (t := t) (by decide) (by decide) hT
  change _ ≤ 2 * _ at hl
  refine le_antisymm (red_le ?_) (by omega)
  have h := (red_spec (q := 2) (m := m) (t := t) (by decide) hT).1
  obtain ⟨f,hf⟩ := compress (red m 2 T t)
  cases m with
  | sep => exact sep_compress hT h
  | wt =>
    obtain ⟨p,_,hp⟩ := h
    exact ⟨f ∘ p,trivial,fun i j hne => by simpa only [Function.comp_apply,hf] using hp i j hne⟩
  | bin =>
    obtain ⟨p,⟨b,rfl⟩,hp⟩ := h
    refine ⟨fun i => f (b (i/T)),shape_bin (f ∘ b),fun i j hne => ?_⟩
    rw [hf]
    exact hp i j hne

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Converse -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q k M t T r n : ℕ} [NeZero q] {m : Mode}

def total {M : ℕ} (f : Fin M → Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

theorem sum_index (M : ℕ) :
    (∑ i : Fin M, (i.val:ℝ)) = (M:ℝ)*(M-1)/2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem total_cost (M : ℕ) (A : ℝ) :
    total (fun i j : Fin M => A + i.val - j.val) = (M:ℝ)*(M-1)*(3*A-M-1)/6 := by
  induction M with
  | zero => simp [total]
  | succ M ih =>
    unfold total at *
    rw [Fin.sum_univ_castSucc]
    have hn (j : Fin (M+1)) : ¬ Fin.last M < j := (Fin.le_last j).not_gt
    simp only [hn,ite_false,sum_const_zero,add_zero]
    have h (i : Fin M) :
        (∑ j : Fin (M+1), if i.castSucc < j then A + (i.castSucc.val:ℝ) - j.val else 0) =
        (∑ j : Fin M, if i < j then A + (i.val:ℝ) - j.val else 0) + (A + i.val - M) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_true,
        Fin.val_last,Fin.val_castSucc]
    simp only [h,sum_add_distrib,ih,sum_sub_distrib,sum_index,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem total_lower (f : Fin M → Fin M → ℝ) (A : ℕ)
    (h : ∀ i j, i < j → (A:ℝ) ≤ (j.val:ℝ)-i.val + f i j) :
    (M:ℝ)*(M-1)*(3*A-M-1)/6 ≤ total f := by
  rw [← total_cost]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · linarith [h i j ‹_›]
  · exact le_rfl

theorem total_upper (p : Fin M → Word q r) :
    total (fun i j => (leeDist (p i) (p j):ℝ)) ≤ r*optimumSum q M := by
  have he : total (fun i j => (leeDist (p i) (p j):ℝ)) =
      ∑ k, pairSum (fun i => p i k) := by
    have h (i j : Fin M) : (if i < j then (leeDist (p i) (p j):ℝ) else 0) =
        ∑ k, if i < j then (lee (p i k - p j k):ℝ) else 0 := by
      by_cases h : i < j <;> simp [h,leeDist]
    simp only [total,h,pairSum]
    rw [sum_comm_cycle]
  rw [he]
  simpa using sum_le_sum (s := (univ : Finset (Fin r))) (fun k _ =>
    sturmian.2 (show pairSum (fun i => p i k) ∈ Set.range pairSum from ⟨_,rfl⟩))

theorem optimum_pos (hq : 2 ≤ q) (hM : 2 ≤ M) : 0 < optimumSum q M := by
  let a : Fin M := ⟨0,by omega⟩
  let b : Fin M := ⟨1,by omega⟩
  let x (i : Fin M) : ZMod q := if i=a then 1 else 0
  have h : a < b := by exact show 0 < 1 by decide
  refine lt_of_lt_of_le ?_ (sturmian.2 (show pairSum x ∈ Set.range pairSum from ⟨x,rfl⟩))
  unfold pairSum
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity)
    ⟨a,mem_univ _,sum_pos' (fun _ _ => by split <;> positivity) ⟨b,mem_univ _,?_⟩⟩
  have ho : (1:ZMod q).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 1 < q)
  simp only [x,h,ite_true,h.ne',ite_false,sub_zero,lee,ho]
  exact Nat.cast_pos.mpr (by omega)

theorem plotkin_raw {p : ℕ → Word q r} (hp : Chain 1 t p) (M : ℕ) :
    (M:ℝ)*(M-1)*(6*t+2-M) ≤ 6 * r * optimumSum q M := by
  let c (i : Fin M) := p i.val
  have h := total_lower (fun i j => (leeDist (c i) (c j):ℝ)) (2*t+1) (by
    intro i j hij
    have hn := hp i.val j.val (by simpa using (show i.val < j.val from hij).ne)
    unfold gap at hn
    have hg : 2*t+1+i.val ≤ j.val + leeDist (c i) (c j) := by
      unfold c
      have : i.val < j.val := hij
      omega
    rw [sub_add_eq_add_sub, le_sub_iff_add_le]
    exact_mod_cast hg)
  have hu := h.trans (total_upper c)
  push_cast at hu
  linarith

theorem plotkin (hq : 2 ≤ q) (hM : 2 ≤ M) :
    ⌈(M:ℝ)*(M-1)*(6*t+2-M)/(6*optimumSum q M)⌉₊ ≤ red .wt q 1 t := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := t) hq (show 0 < 1 by decide)).1
  rw [Nat.ceil_le, div_le_iff₀ (mul_pos (by norm_num) (optimum_pos hq hM))]
  linarith [plotkin_raw hp M]

def color (p : ℕ → Word q r) (i : ℕ) : ZMod 2 := ↑((i+wt (p i)) % 2)

theorem slack (he : 2 ∣ q) {p : ℕ → Word q r} (hp : Chain 1 t p)
    {i j : ℕ} (hij : i < j) :
    2*t+2+i ≤ j + (leeDist (p i) (p j) + lee (color p i-color p j)) := by
  have hn := hp i j (by simpa using hij.ne)
  unfold gap at hn
  have hh := parity he (p i) (p j)
  by_cases h : color p i = color p j
  · have hv := congrArg ZMod.val h
    simp only [color,ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide : 0 < 2))] at hv
    omega
  · have hz : (color p i-color p j).val ≠ 0 := by
      intro e
      exact h (sub_eq_zero.mp (ZMod.val_injective 2 (by rwa [ZMod.val_zero])))
    rw [binary_lee]
    omega

theorem mantel_raw (he : 2 ∣ q) {p : ℕ → Word q r} (hp : Chain 1 t p) (k : ℕ) :
    2*(k:ℝ)*(2*k+1)*t + 2*(k:ℝ)^2 - (k:ℝ)*(k+1)*(4*k-1)/3 ≤
      r * ((half q:ℝ)*k*(k+1)) := by
  let M := 2*k+1
  let c (i : Fin M) := p i.val
  let x (i : Fin M) := color p i.val
  have h := total_lower (fun i j => (leeDist (c i) (c j):ℝ) + lee (x i-x j)) (2*t+2) (by
    intro i j hij
    rw [sub_add_eq_add_sub,le_sub_iff_add_le]
    exact_mod_cast slack he hp (show i.val < j.val from hij))
  have hs : total (fun i j => (leeDist (c i) (c j):ℝ) + lee (x i-x j)) =
      total (fun i j => (leeDist (c i) (c j):ℝ)) + pairSum x := by
    simp only [total, pairSum, ite_add_zero, sum_add_distrib]
  rw [hs] at h
  have hu := h.trans (add_le_add (total_upper c)
    (sturmian.2 (show pairSum x ∈ Set.range pairSum from ⟨x,rfl⟩)))
  rw [even_sum he, even_sum (by decide : 2 ∣ 2),
    show M/2 = k by unfold M; omega,show (M+1)/2 = k+1 by unfold M; omega,
    show half 2 = 1 by decide] at hu
  unfold M at hu
  push_cast at hu
  linarith

theorem mantel (hq : 2 ≤ q) (he : 2 ∣ q) (hk : 1 ≤ k) :
    ⌈(2*(k:ℝ)*(2*k+1)*t + 2*(k:ℝ)^2 - (k:ℝ)*(k+1)*(4*k-1)/3) /
      ((half q:ℝ)*k*(k+1))⌉₊ ≤ red .wt q 1 t := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := t) hq (show 0 < 1 by decide)).1
  have hn : 0 < half q := by unfold half; omega
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
  exact mantel_raw he hp k

theorem triple (hq : 2 ≤ q) (he : 2 ∣ q) (t : ℕ) :
    3*t ≤ half q * red .wt q 1 t := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := t) hq (show 0 < 1 by decide)).1
  have h := mantel_raw he hp 1
  norm_num at h
  exact_mod_cast (show 3*(t:ℝ) ≤ (half q:ℝ) * red .wt q 1 t by linarith)

theorem adjacent (hq : 2 ≤ q) (hT : 0 < T) :
    2*t ≤ red m q T t * half q := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := m) (t := t) hq hT).1
  have h := hp (T-1) T (by
    rw [Nat.div_eq_of_lt (by omega : T-1 < T),Nat.div_self hT]
    decide)
  have := dist_bound (p (T-1)) (p T)
  unfold gap at h
  omega

end InfoTheory.PaperProofs.LeeWeightFCLC
