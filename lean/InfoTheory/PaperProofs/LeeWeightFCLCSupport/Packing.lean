module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Transforms
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt

/-! Short parity vectors, exact plateaus and finite separability gaps. -/
@[expose] public section
noncomputable section

/-! ## Packing -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q t r n : ℕ} [NeZero q]

def Alphabets (r t : ℕ) := {q : ℕ | 2 ≤ q ∧ ∃ _ : NeZero q, red .wt q 1 t ≤ r}
def threshold (r t : ℕ) := sInf (Alphabets r t)

def segment (t r : ℕ) := Ico (t-r) (t+r+1)
abbrev Pairs := Σ _ : ℕ, ℕ
abbrev Triples := Σ _ : ℕ, Pairs
def ball₂ (t r : ℕ) : Finset Pairs :=
  (segment t r).sigma (fun i => segment t (r-gap i t))
def ball₃ (t : ℕ) : Finset Triples :=
  (segment t t).sigma (fun i => ball₂ t (t-gap i t))
def area (t : ℕ) := 2*t^2 + 2*t + 1

theorem layer_sum (h : r ≤ t) (f : ℕ → ℕ) :
    (∑ i ∈ segment t r, f (r-gap i t)) = (∑ i ∈ range r, f i) + ∑ i ∈ range (r+1), f i := by
  rw [segment, ← sum_Ico_consecutive _ (show t-r ≤ t by omega) (show t ≤ t+r+1 by omega),
      sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show t-(t-r) = r by omega,
      show t+r+1-t = r+1 by omega]
  congr 1
  · refine sum_congr rfl fun i hi => congrArg f ?_
    have := mem_range.mp hi
    unfold gap; omega
  · rw [← sum_range_reflect f (r+1)]
    refine sum_congr rfl fun i hi => congrArg f ?_
    unfold gap; omega

theorem layer_step (f : ℕ → ℕ) (r : ℕ) :
    (∑ i ∈ range (r+1), f i) + (∑ i ∈ range (r+1+1), f i) =
      ((∑ i ∈ range r, f i) + ∑ i ∈ range (r+1), f i) + f r + f (r+1) := by
  rw [sum_range_succ _ (r+1),sum_range_succ _ r]; omega

theorem area_card (h : r ≤ t) : (ball₂ t r).card = area r := by
  rw [ball₂,card_sigma]
  have hs (i : ℕ) : (segment t (r-gap i t)).card = 2*(r-gap i t)+1 := by
    rw [segment,Nat.card_Ico]; omega
  simp only [hs]
  rw [layer_sum h (fun x => 2*x+1)]
  clear h hs
  induction r with
  | zero => simp [area]
  | succ r ih =>
    rw [layer_step,ih]
    unfold area; ring

theorem volume_card (t : ℕ) : 3*(ball₃ t).card = 4*t^3+6*t^2+8*t+3 := by
  rw [ball₃,card_sigma]
  simp only [area_card (Nat.sub_le _ _),layer_sum (le_refl t) area]
  induction t with
  | zero => simp [area]
  | succ t ih =>
    rw [layer_step,Nat.mul_add,Nat.mul_add,ih]
    unfold area; ring

theorem segment_spec {x : ℕ} (h : x ∈ segment t r) (hr : r ≤ t) :
    gap x t ≤ r ∧ x ≤ 2*t := by
  rw [segment,mem_Ico] at h
  unfold gap; omega

theorem pair_spec {x : Pairs} (h : x ∈ ball₂ t r) (hr : r ≤ t) :
    gap x.1 t + gap x.2 t ≤ r ∧ x.1 ≤ 2*t ∧ x.2 ≤ 2*t := by
  rw [ball₂,mem_sigma] at h
  have := segment_spec h.1 hr
  have := segment_spec h.2 (by omega)
  omega

theorem triple_spec {x : Triples} (h : x ∈ ball₃ t) :
    gap x.1 t + (gap x.2.1 t + gap x.2.2 t) ≤ t ∧
      x.1 ≤ 2*t ∧ x.2.1 ≤ 2*t ∧ x.2.2 ≤ 2*t := by
  rw [ball₃,mem_sigma] at h
  have := segment_spec h.1 (le_refl t)
  have := pair_spec h.2 (Nat.sub_le _ _)
  omega

theorem shift_bound {x y : ZMod q} {i j : ℕ} (hi : i < q) (hj : j < q)
    (he : x + (i:ZMod q) = y + j) (t : ℕ) : lee (x-y) ≤ gap i t + gap j t := by
  rw [show x-y = (j:ZMod q) - i by rw [sub_eq_sub_iff_add_eq_add, add_comm (j:ZMod q)]; exact he]
  unfold lee gap
  rw [sub_value, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj]
  split <;> omega

omit [NeZero q] in
theorem shift_inj {x : ZMod q} {i j : ℕ} (hi : i < q) (hj : j < q)
    (he : x + (i:ZMod q) = x + j) : i = j := by
  have h := congrArg ZMod.val (add_left_cancel he)
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h

theorem sphere_one (hq : 2*t < q) {p : ℕ → Word q 1} (hp : Chain 1 t p) :
    area t ≤ q := by
  let f (x : Pairs) := p x.1 0 + (x.2:ZMod q)
  have hi : Set.InjOn f (ball₂ t t) := by
    rintro ⟨i,a⟩ hx ⟨j,b⟩ hy he
    obtain ⟨hx,_,ha⟩ := pair_spec hx (le_refl t)
    obtain ⟨hy,_,hb⟩ := pair_spec hy (le_refl t)
    change p i 0 + (a:ZMod q) = p j 0 + b at he
    have hh := shift_bound (ha.trans_lt hq) (hb.trans_lt hq) he t
    have hij : i = j := by
      by_contra hn
      have hd := hp i j (by simpa using hn)
      rw [leeDist,Fin.sum_univ_one] at hd
      simp only [gap] at hx hy hh hd
      omega
    subst j
    rw [show a = b from shift_inj (ha.trans_lt hq) (hb.trans_lt hq) he]
  have h := card_le_card (subset_univ ((ball₂ t t).image f))
  rwa [card_image_of_injOn hi,area_card (le_refl t),card_univ,ZMod.card] at h

theorem sphere_two (hq : 2*t < q) {p : ℕ → Word q 2} (hp : Chain 1 t p) :
    4*t^3+6*t^2+8*t+3 ≤ 3*q^2 := by
  let f (x : Triples) := (p x.1 0 + (x.2.1:ZMod q),p x.1 1 + (x.2.2:ZMod q))
  have hi : Set.InjOn f (ball₃ t) := by
    rintro ⟨i,a,b⟩ hx ⟨j,c,d⟩ hy he
    obtain ⟨hx,_,ha,hb⟩ := triple_spec hx
    obtain ⟨hy,_,hc,hd⟩ := triple_spec hy
    change (p i 0 + (a:ZMod q),p i 1 + (b:ZMod q)) =
      (p j 0 + (c:ZMod q),p j 1 + (d:ZMod q)) at he
    obtain ⟨he,hf⟩ := Prod.mk.inj he
    have h₁ := shift_bound (ha.trans_lt hq) (hc.trans_lt hq) he t
    have h₂ := shift_bound (hb.trans_lt hq) (hd.trans_lt hq) hf t
    have hij : i = j := by
      by_contra hn
      have hh := hp i j (by simpa using hn)
      rw [leeDist,Fin.sum_univ_two] at hh
      simp only [gap] at hx hy hh h₁ h₂
      omega
    subst j
    rw [show a = c from shift_inj (ha.trans_lt hq) (hc.trans_lt hq) he,
      show b = d from shift_inj (hb.trans_lt hq) (hd.trans_lt hq) hf]
  have h := card_le_card (subset_univ ((ball₃ t).image f))
  rw [card_image_of_injOn hi,card_univ,Fintype.card_prod,ZMod.card] at h
  rw [← volume_card,sq]
  exact Nat.mul_le_mul_left _ h

theorem pad {m : Mode} (h : Feasible m q 1 t n) (hr : n ≤ r) :
    Feasible .wt q 1 t r := by
  obtain ⟨p,_,hp⟩ := h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨fun i => Fin.append (p i) (0 : Word q b),trivial,fun i j hne => ?_⟩
  rw [append_dist,self_dist,add_zero]
  exact hp i j hne

theorem one_step {d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d) (hu : d ≤ 2*t) :
    2*t+1 ≤ d + lee (↑((2*t+1)*d) : ZMod (area t)) := by
  have hq : 0 < area t := by unfold area; omega
  let _ : NeZero (area t) := ⟨hq.ne'⟩
  unfold lee
  rw [ZMod.val_natCast]
  by_cases hl : d ≤ t
  · rw [Nat.mod_eq_of_lt (by unfold area; nlinarith : (2*t+1)*d < area t)]
    have h : (2*t+1)*d+(2*t+1) ≤ area t + d := by unfold area; nlinarith
    have : 2*t+1 ≤ d+(2*t+1)*d := by nlinarith
    omega
  · have ha : area t ≤ (2*t+1)*d := by unfold area; nlinarith
    have hb : (2*t+1)*d < area t + area t := by unfold area; nlinarith
    rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega : (2*t+1)*d - area t < area t)]
    have h : area t + (2*t+1) ≤ d+(2*t+1)*d := by unfold area; nlinarith
    have : (2*t+1)*d+(2*t+1) ≤ area t + area t + d := by unfold area; nlinarith
    omega

theorem one_code (ht : 1 ≤ t) : area t ∈ Alphabets 1 t := by
  have hq : 2 ≤ area t := by unfold area; omega
  let _ : NeZero (area t) := ⟨by omega⟩
  let p (i : ℕ) : Word (area t) 1 := fun _ => ↑((2*t+1)*i)
  refine ⟨hq, inferInstance, red_le ⟨p,trivial,Chain.of_lt ?_⟩⟩
  intro i j hij _
  by_cases h : j-i ≤ 2*t
  · rw [dist_symm,leeDist,Fin.sum_univ_one]
    have hh := one_step ht (show 1 ≤ j-i by omega) h
    rw [Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ hij.le)] at hh
    exact hh
  · omega

theorem threshold_spec (hr : 1 ≤ r) (ht : 1 ≤ t) :
    IsLeast (Alphabets r t) (threshold r t) := by
  obtain ⟨hq,inst,h⟩ := one_code ht
  exact ⟨Nat.sInf_mem ⟨area t,hq,inst,h.trans hr⟩,fun _ hx => Nat.sInf_le hx⟩

theorem threshold_one (ht : 1 ≤ t) : threshold 1 t = 2*t^2+2*t+1 := by
  have hs := threshold_spec (show 1 ≤ 1 by decide) ht
  obtain ⟨hq,inst,h⟩ := hs.1
  have hh := adjacent (m := .wt) (t := t) hq (show 0 < 1 by decide)
  have hm := Nat.mul_le_mul_right (half (threshold 1 t)) h
  rw [one_mul] at hm
  obtain ⟨p,_,hp⟩ := pad (red_spec (m := .wt) (t := t) hq (show 0 < 1 by decide)).1 h
  exact le_antisymm (hs.2 (one_code ht)) (sphere_one (by unfold half at *; omega) hp)

theorem two_large (ht : 1 ≤ t) (hq : 2 ≤ q) (h : red .wt q 1 t ≤ 2) : 2*t < q := by
  have hh := adjacent (m := .wt) (t := t) hq (show 0 < 1 by decide)
  have hm := Nat.mul_le_mul_right (half q) h
  by_contra! hn
  have he : 2 ∣ q := by unfold half at *; omega
  have hc := triple hq he t
  have hu := Nat.mul_le_mul_left (half q) h
  unfold half at *
  omega

theorem threshold_two (ht : 1 ≤ t) :
    ⌈Real.sqrt ((4*(t:ℝ)^3+6*(t:ℝ)^2+8*t+3)/3)⌉₊ ≤ threshold 2 t := by
  obtain ⟨hq,inst,h⟩ := (threshold_spec (show 1 ≤ 2 by decide) ht).1
  obtain ⟨p,_,hp⟩ := pad (red_spec (m := .wt) (t := t) hq (show 0 < 1 by decide)).1 h
  have hv := sphere_two (two_large ht hq h) hp
  rw [Nat.ceil_le,Real.sqrt_le_iff,div_le_iff₀ (by norm_num),mul_comm _ (3:ℝ)]
  exact ⟨by positivity,by exact_mod_cast hv⟩

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Plateau -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q t T r h D H k d x y : ℕ} [NeZero q]

def cost (q k d x y : ℕ) : ℕ :=
  lee ((↑(k*(half q-d)+x) : ZMod q) - (y : ZMod q)) + (d+y-x)
def fill (H u i : ℕ) := min H (u-i*H)
def ramp (q r T H D : ℕ) (w : ℕ) : Word q r := fun i =>
  ↑(w/T * (half q - fill H D i.val)) - ↑(fill H (w%T - (T-1-D)) i.val)
def base (q t : ℕ) := (2*t+(half q-1))/half q

theorem first_cost (hd : d ≤ half q) (hx : x ≤ d) :
    half q ≤ cost q 1 d x y := by
  unfold cost
  rw [one_mul]
  by_cases hy : y ≤ half q-d+x
  · rw [← Nat.cast_sub hy,lee,ZMod.val_natCast_of_lt
        (by have := NeZero.pos q; unfold half at *; omega : half q-d+x-y < q)]
    unfold half at *
    omega
  · omega

omit [NeZero q] in
theorem second_cost (hd : d ≤ half q) (hx : x ≤ d)
    (hE : q%2 ≤ 2*(half q-d)) :
    d + q%2 ≤ cost q 2 d x y := by
  unfold cost
  by_cases hy : y ≤ 2*(half q-d)+x
  · rw [← Nat.cast_sub hy,lee, ZMod.val_natCast]
    have h : 2*(half q-d)+x-y ≤ q := by unfold half at *; omega
    rcases h.eq_or_lt with he|hl
    · rw [he,Nat.mod_self]
      unfold half at *
      omega
    · rw [Nat.mod_eq_of_lt hl]
      unfold half at *
      omega
  · omega

omit [NeZero q] in
theorem third_cost (hq : 5 ≤ q) (ho : q%2=1) (hx : x ≤ d)
    (hd : d = 0 ∨ d = half q - 1) :
    1 ≤ cost q 3 d x y := by
  unfold cost
  by_cases hh : 1 ≤ d+y-x
  · omega
  have hxy : x=d ∧ y=0 := by omega
  rw [hxy.1,hxy.2,Nat.cast_zero,sub_zero,lee,ZMod.val_natCast]
  unfold half at *
  rcases hd with h | h
  · rw [h,Nat.mod_eq_sub_mod (by omega : q ≤ 3*(q/2-0)+0),
      Nat.mod_eq_of_lt (by omega : 3*(q/2-0)+0-q < q)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : 3*(q/2-d)+d < q)]
    omega

theorem fourth_cost (hx : x ≤ d) (hy : y ≤ d) :
    2 ≤ cost 5 4 d x y + 2*d := by
  by_cases hd : d=0
  · rw [hd,show x=0 by omega, show y=0 by omega]
    decide
  · omega

theorem fill_sum {u : ℕ} (hu : u ≤ r*H) :
    (∑ i : Fin r, fill H u i.val) = u := by
  have h : ∀ n, (∑ i : Fin n, fill H u i.val) = min (n*H) u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.succ_mul]
      unfold fill; omega
  rw [h, min_eq_right hu]

theorem fill_partial (hh : 0 < H) :
    ∀ i : Fin r, i.val ≠ D/H → fill H D i.val = 0 ∨ fill H D i.val = H := by
  intro i hi
  unfold fill
  rcases lt_or_gt_of_ne hi with h|h
  · have hm := (Nat.le_div_iff_mul_le hh).mp (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    omega
  · have hm := (Nat.div_lt_iff_lt_mul hh).mp h
    omega

omit [NeZero q] in
theorem ramp_cost {i j : ℕ} (h : i/T ≤ j/T) (a : Fin r) :
    let x := fill H (i%T-(T-1-D)) a.val
    let y := fill H (j%T-(T-1-D)) a.val
    let d := fill H D a.val
    lee (ramp q r T H D j a - ramp q r T H D i a) + (d+y-x) =
      cost q (j/T-i/T) d x y := by
  dsimp only [ramp,cost]
  rw [Nat.sub_mul, Nat.cast_add, Nat.cast_sub (Nat.mul_le_mul_right _ h)]
  congr 2
  abel

def Pays (q r t T H D : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x y : Fin r → ℕ, (∀ i, x i ≤ fill H D i.val) →
    (∀ i, y i ≤ fill H D i.val) →
    2*t ≤ (k-1)*T + ∑ i, cost q k (fill H D i.val) (x i) (y i)

theorem ramp_chain (hD : D ≤ r*H) (hT : D < T) (h : Pays q r t T H D) :
    Chain T t (ramp q r T H D) := by
  refine Chain.of_lt (fun i j hij hne => ?_)
  have hb := (show i/T ≤ j/T from Nat.div_le_div_right hij.le).lt_of_ne hne
  let u (w : ℕ) := w%T-(T-1-D)
  let e (w : ℕ) (a : Fin r) := fill H (u w) a.val
  have ht : 0 < T := by omega
  have hu (w : ℕ) : u w ≤ D := by unfold u; have := Nat.mod_lt w ht; omega
  have he (w : ℕ) (a : Fin r) : e w a ≤ fill H D a.val :=
    min_le_min_left _ (Nat.sub_le_sub_right (hu w) _)
  have hc := h (j/T-i/T) (by omega) (e i) (e j) (he i) (he j)
  have hp (a : Fin r) :
      cost q (j/T-i/T) (fill H D a.val) (e i a) (e j a) + e i a =
        lee (ramp q r T H D j a - ramp q r T H D i a) + (fill H D a.val + e j a) := by
    rw [show cost q (j/T-i/T) (fill H D a.val) (e i a) (e j a) =
          lee (ramp q r T H D j a - ramp q r T H D i a) +
          (fill H D a.val + e j a - e i a) from (ramp_cost (H := H) (D := D) hb.le a).symm]
    have := he i a
    omega
  have hh := sum_congr (s₁ := univ) rfl (fun a _ => hp a)
  have hs (w : ℕ) : ∑ a, e w a = u w := fill_sum ((hu w).trans hD)
  simp only [sum_add_distrib,hs,fill_sum hD] at hh
  rw [dist_symm,leeDist]
  have hm : (j/T-i/T-1)*T + T*(i/T) + T = T*(j/T) := by
    rw [Nat.mul_comm _ T, ← Nat.mul_add, ← Nat.mul_succ,show (j/T-i/T-1+i/T).succ=j/T by omega]
  have := Nat.mod_add_div i T
  have := Nat.mod_add_div j T
  unfold u at hh
  omega

omit [NeZero q] in
theorem base_spec (hq : 2 ≤ q) (t : ℕ) :
    2*t ≤ base q t * half q ∧ base q t * half q < 2*t + half q := by
  have hh : 0 < half q := by unfold half; omega
  have hm := Nat.mod_add_div (2*t+(half q-1)) (half q)
  rw [Nat.mul_comm (half q)] at hm
  have := Nat.mod_lt (2*t+(half q-1)) hh
  unfold base
  omega

theorem plateau_of_pays (hq : 2 ≤ q) (hD : D ≤ base q t*H) (hT : D < T)
    (h : Pays q (base q t) t T H D) :
    red .wt q T t = base q t := by
  have hu : red .wt q T t ≤ base q t :=
    red_le ⟨_,trivial,ramp_chain hD hT h⟩
  have hl := adjacent (m := .wt) (t := t) hq (show 0 < T by omega)
  have hb := base_spec hq t
  by_contra hne
  have hm := Nat.mul_le_mul_right (half q) (show red .wt q T t+1 ≤ base q t by omega)
  rw [Nat.succ_mul] at hm
  omega

theorem pay₁ {x y : Fin r → ℕ} (hr : 2*t ≤ r*half q) (hh : H ≤ half q)
    (hx : ∀ i, x i ≤ fill H D i.val) :
    2*t ≤ (1-1)*T + ∑ i, cost q 1 (fill H D i.val) (x i) (y i) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    first_cost ((min_le_left H _).trans hh) (hx i) (y := y i))
  simpa [fill] using (show 2*t ≤ ∑ i, cost q 1 (fill H D i.val) (x i) (y i) from hr.trans (by simpa [fill] using h))

theorem large_bin (hq : 2 ≤ q) (hT : t+1 ≤ T) :
    red .wt q T t = base q t := by
  have hr := (base_spec hq t).1
  have hd : t ≤ base q t * half q := by omega
  refine plateau_of_pays hq hd hT ?_
  intro k hk x y hx hy
  by_cases h : k=1
  · subst k; exact pay₁ hr (le_refl _) hx
  by_cases h₂ : k=2
  · subst k
    have hc (i : Fin (base q t)) :
        fill (half q) t i.val ≤ cost q 2 (fill (half q) t i.val) (x i) (y i) := by
      by_cases he : fill (half q) t i.val = half q
      · have ha := first_cost (q := q) (d := half q) (x := x i) (y := y i) le_rfl (he ▸ hx i)
        rw [he]
        unfold cost at *
        simpa using ha
      · have hh : fill (half q) t i.val ≤ half q := min_le_left _ _
        have := second_cost hh (hx i) (y := y i) (by omega)
        omega
    have hu := sum_le_sum (s := univ) (fun i _ => hc i)
    rw [fill_sum hd] at hu
    simp only [show 2-1 = 1 by decide,one_mul]
    omega
  · have hm := Nat.mul_le_mul_right T (show 2 ≤ k-1 by omega)
    omega


omit [NeZero q] in
theorem odd_pay₃ (hq : 5 ≤ q) (ho : q%2=1) {x y : Fin r → ℕ}
    (hx : ∀ i, x i ≤ fill (half q-1) D i.val) :
    r ≤ (∑ i, cost q 3 (fill (half q-1) D i.val) (x i) (y i)) + 1 := by
  have hh : 0 < half q-1 := by unfold half; omega
  let f (i : Fin r) := cost q 3 (fill (half q-1) D i.val) (x i) (y i)
  have h (i : Fin r) (hne : i.val ≠ D/(half q-1)) : 1 ≤ f i :=
    third_cost hq ho (hx i) (fill_partial hh i hne)
  by_cases he : D/(half q-1) < r
  · let a : Fin r := ⟨_,he⟩
    have hl (i : Fin r) : 1 ≤ f i + if i=a then 1 else 0 := by
      split
      · omega
      · rw [add_zero]
        exact h i (fun hh => ‹i ≠ a› (Fin.ext hh))
    have hu := sum_le_sum (s := univ) (fun i _ => hl i)
    simpa [sum_add_distrib,f] using hu
  · have hu := sum_le_sum (s := univ) (fun i _ => h i (by have := i.isLt;omega))
    simpa [f] using hu.trans (Nat.le_add_right _ 1)

omit [NeZero q] in
theorem base_small (h : 3 ≤ half q) (ht : 1 ≤ t) : 3 * base q t ≤ 2*t+2 := by
  have hq : 2 ≤ q := by unfold half at h; omega
  have hb := base_spec hq t
  have hr : 0 < base q t := by
    by_contra! he
    rw [show base q t=0 by omega,zero_mul] at hb; omega
  have hm := Nat.mul_le_mul_left (base q t-1) h
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at hm
  omega

theorem early_plateau (hq : 5 ≤ q) (ho : q%2=1) (ht : 1 ≤ t)
    (hT : (2*t-base q t)/2+1 ≤ T) :
    red .wt q T t = base q t := by
  let D := (2*t-base q t)/2
  have hh : 2 ≤ half q := by unfold half; omega
  have hr := (base_spec (by omega : 2 ≤ q) t).1
  have hmul := Nat.mul_le_mul_left (base q t) hh
  have hD : D ≤ base q t * (half q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    unfold D; omega
  have ht' : D < T := hT
  refine plateau_of_pays (by omega) hD ht' ?_
  intro k hk x y hx hy
  by_cases he : k=1
  · subst k
    exact pay₁ hr (by omega) hx
  by_cases he : k=2
  · subst k
    have hc (i : Fin (base q t)) :
        fill (half q-1) D i.val + 1 ≤ cost q 2 (fill (half q-1) D i.val) (x i) (y i) := by
      have hd : fill (half q-1) D i.val ≤ half q-1 := min_le_left _ _
      have hu := second_cost (q := q) (d := fill (half q-1) D i.val) (by omega) (hx i) (y := y i) (by omega)
      rwa [ho] at hu
    have hu := sum_le_sum (s := univ) (fun i _ => hc i)
    rw [sum_add_distrib,fill_sum hD,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hu
    simp only [show 2-1 = 1 by decide,one_mul]
    unfold D at *
    omega
  by_cases he : k=3
  · subst k
    have := odd_pay₃ hq ho (y := y) hx
    unfold D at *
    omega
  by_cases hs : q=5
  · subst q
    have h₅ : base 5 t = t := by unfold base; change (2*t+(2-1))/2=t; omega
    by_cases he : k=4
    · subst k
      have hc := sum_le_sum (s := univ) (fun i _ => fourth_cost (hx i) (hy i))
      rw [sum_add_distrib,← mul_sum,fill_sum hD,sum_const,card_univ,Fintype.card_fin,
        smul_eq_mul] at hc
      unfold D at *
      omega
    · have hm := Nat.mul_le_mul_right T (show 4 ≤ k-1 by omega)
      omega
  · have hm := Nat.mul_le_mul_right T (show 3 ≤ k-1 by omega)
    have := base_small (q := q) (by unfold half;omega) ht
    omega

end InfoTheory.PaperProofs.LeeWeightFCLC

/-! ## Ternary -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC
open Finset
variable {q t T r s m : ℕ} [NeZero q]

def Stack (t m : ℕ) :=
  ∃ p : ℕ → Word 3 (2*t), ∀ i j, i < j → i/2 ≠ j/2 →
    2*t+m ≤ m*(j-i) + leeDist (p i) (p j)

def digit (L : List ℕ) (i k : ℕ) : ZMod 3 :=
  ↑(((L[i%L.length]?).getD 0 / 10^k)%10)

def validBlock (t : ℕ) (L : List ℕ) :=
  (List.range L.length).all fun a =>
    (List.range (2*t+1)).all fun d =>
      decide (a/2 = (a+d)/2 ∨ 2*t+1 ≤ d +
        ∑ k ∈ range (2*t), lee (digit L a k - digit L (a+d) k))

theorem block_stack (L : List ℕ) (hL : 0 < L.length) (hE : 2 ∣ L.length)
    (hc : validBlock t L = true) : Stack t 1 := by
  simp only [validBlock,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  refine ⟨fun i j => digit L i j.val,fun i j hij hne => ?_⟩
  rw [one_mul]
  by_cases h : j-i < 2*t+1
  · have hd : i%L.length/2 ≠ (i%L.length+(j-i))/2 := by
      rw [bin_change (by decide : 0 < 2),Nat.mod_mod_of_dvd _ hE]
      exact (bin_change (i := i) (d := j-i) (by decide : 0 < 2)).mp
        (by rwa [Nat.add_sub_of_le hij.le])
    have he := (hc _ (Nat.mod_lt i hL) _ h).resolve_left hd
    rw [leeDist, Fin.sum_univ_eq_sum_range (fun k => lee (digit L i k - digit L j k))]
    simpa only [digit,Nat.mod_mod,Nat.mod_add_mod,Nat.add_sub_of_le hij.le] using he
  · omega

theorem stack1 : Stack 1 1 := by
  refine block_stack [22, 21, 10, 20, 2, 0] (by decide) (by decide) ?_
  decide +kernel

theorem stack2 : Stack 2 1 := by
  refine block_stack [120, 0, 1211, 2211, 1002, 1012] (by decide) (by decide) ?_
  decide +kernel

theorem stack3 : Stack 3 1 := by
  refine block_stack [11201, 202200, 20012, 21120, 112211, 122211, 210020, 100122] (by decide) (by decide) ?_
  decide +kernel

theorem stack4 : Stack 4 1 := by
  refine block_stack [10100100, 12100100, 1011212, 1212220, 20120011, 10110011, 2201102, 22201210, 1022021, 2022021] (by decide) (by decide) ?_
  decide +kernel

theorem stack5 : Stack 5 1 := by
  refine block_stack [120222020, 1220222020, 2111001211, 2111001011, 202110222, 201120222, 2010212100, 10012100, 1122200012, 1102200020, 2220121201, 2020121221, 201002112, 201201112, 1012010200, 1012110101] (by decide) (by decide) ?_
  decide +kernel

theorem Stack.add {n : ℕ} (h : Stack t m) (g : Stack s n) : Stack (t+s) (m+n) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨c,hc⟩ := g
  unfold Stack
  rw [Nat.mul_add]
  refine ⟨fun i => Fin.append (p i) (c i), fun i j hij hne => ?_⟩
  rw [append_dist,Nat.add_mul]
  have := hp i j hij hne
  have := hc i j hij hne
  omega

theorem stack_all (t : ℕ) : Stack t ((t+4)/5) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ 5 ≤ t by omega) with h|h|h|h|h|h
    · subst t; exact ⟨fun _ => 0,fun _ _ _ _ => Nat.zero_le _⟩
    · subst t; exact stack1
    · subst t; exact stack2
    · subst t; exact stack3
    · subst t; exact stack4
    · have hu := (ih (t-5) (by omega)).add stack5
      rwa [Nat.sub_add_cancel h,show (t-5+4)/5+1=(t+4)/5 by omega] at hu

theorem ternary_upper (ht : 1 ≤ t) (hT : 2*((t+4)/5) ≤ T) :
    red .wt 3 T t = 2*t := by
  let m := (t+4)/5
  have hm : 0 < m := by unfold m; omega
  have hT' : 0 < T := by omega
  obtain ⟨p,hp⟩ := stack_all t
  refine le_antisymm (red_le ⟨fun i => p (clamp T m 2 i),trivial,Chain.of_lt ?_⟩) ?_
  · intro i j hij hne
    have h := (show i/T ≤ j/T from Nat.div_le_div_right hij.le).lt_of_ne hne
    have h₁ := clamp_gap hm (show 0 < 2 by decide) (by rwa [mul_comm] : m*2 ≤ T) h
    have h₂ : clamp T m 2 i < clamp T m 2 j := by
      by_contra! hc
      have hh : clamp T m 2 j/2 ≤ clamp T m 2 i/2 := Nat.div_le_div_right hc
      rw [clamp_div (by decide : 0 < 2),clamp_div (by decide : 0 < 2)] at hh
      omega
    have h₃ := hp _ _ h₂ (by rwa [clamp_div (by decide : 0 < 2),clamp_div (by decide : 0 < 2)])
    change 2*t+m ≤ m*_ + _ at h₃
    omega
  · simpa [half] using adjacent (q := 3) (m := .wt) (t := t) (by decide) hT'


theorem ternary_quad (a b c d : Word 3 r) :
    leeDist a b + leeDist a c + leeDist a d + leeDist b c + leeDist b d + leeDist c d ≤ 5*r := by
  have h (x y z w : ZMod 3) :
      lee (x-y)+lee (x-z)+lee (x-w)+lee (y-z)+lee (y-w)+lee (z-w) ≤ 5 := by
    revert x y z w
    decide
  have hu := sum_le_sum (s := univ) (fun i _ => h (a i) (b i) (c i) (d i))
  simpa only [sum_add_distrib,leeDist,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_comm 5] using hu

theorem ternary_lower (hT : 1 ≤ T) (h : red .wt 3 T t = 2*t) :
    t+1 ≤ 3*T := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := t) (q := 3) (by decide) hT).1
  have ha : (T-1)/T = 0 := Nat.div_eq_of_lt (by omega)
  have hb : (2*T-1)/T = 1 := by
    rw [show 2*T-1 = T*1+(T-1) by omega,Nat.mul_add_div hT,ha]
  have hc : (2*T)/T = 2 := Nat.mul_div_cancel _ hT
  have hd : (3*T)/T = 3 := Nat.mul_div_cancel _ hT
  have h₁ := hp (T-1) (2*T-1) (by rw [ha,hb];decide)
  have h₂ := hp (T-1) (2*T) (by rw [ha,hc];decide)
  have h₃ := hp (T-1) (3*T) (by rw [ha,hd];decide)
  have h₄ := hp (2*T-1) (2*T) (by rw [hb,hc];decide)
  have h₅ := hp (2*T-1) (3*T) (by rw [hb,hd];decide)
  have h₆ := hp (2*T) (3*T) (by rw [hc,hd];decide)
  have hu := ternary_quad (p (T-1)) (p (2*T-1)) (p (2*T)) (p (3*T))
  unfold gap at *
  omega

theorem triangle (a b c : Word q r) :
    leeDist a b + leeDist a c + leeDist b c ≤ r*q := by
  have h (x y z : ZMod q) : lee (x-y)+lee (x-z)+lee (y-z) ≤ q := by
    have := x.val_lt
    have := y.val_lt
    have := z.val_lt
    unfold lee
    rw [sub_value,sub_value x z,sub_value y z]
    split_ifs <;> omega
  have hu := sum_le_sum (s := univ) (fun i _ => h (a i) (b i) (c i))
  simpa only [sum_add_distrib,leeDist,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hu

theorem sep_triangle (hq : 2 ≤ q) (hT : 0 < T) (t : ℕ) :
    ∃ a b, red .sep q T t = a+b ∧
      3*(2*t+T) ≤ 4*T + 3*min (a*half q) (T-1) + b*q := by
  obtain ⟨a,b,h,v,hv⟩ := (sep_iff hT).mp (red_spec (m := .sep) (t := t) hq hT).1
  have h₁ := hv 0 1 (by decide)
  have h₂ := hv 0 2 (by decide)
  have h₃ := hv 1 2 (by decide)
  norm_num at h₁ h₂ h₃
  have := triangle (v 0) (v 1) (v 2)
  exact ⟨a,b,h,by omega⟩

theorem sep_ternary : 11 ≤ red .sep 3 2 5 := by
  obtain ⟨a,b,h,v,hv⟩ := (sep_iff (by decide : 0 < 2)).mp
    (red_spec (m := .sep) (t := 5) (q := 3) (by decide) (by decide : 0 < 2)).1
  have h₁ := hv 0 1 (by decide)
  have h₂ := hv 0 2 (by decide)
  have h₃ := hv 0 3 (by decide)
  have h₄ := hv 1 2 (by decide)
  have h₅ := hv 1 3 (by decide)
  have h₆ := hv 2 3 (by decide)
  have := ternary_quad (v 0) (v 1) (v 2) (v 3)
  simp only [show half 3 = 1 by decide,mul_one] at *
  omega

theorem finite_wins :
    (red .wt 9 2 2 = 1 ∧ 2 ≤ red .sep 9 2 2) ∧
    (red .wt 5 2 3 = 3 ∧ 4 ≤ red .sep 5 2 3) ∧
    (red .wt 3 2 5 = 10 ∧ 11 ≤ red .sep 3 2 5) := by
  refine ⟨⟨early_plateau (by decide) (by decide) (by decide) (by decide),?_⟩,
    ⟨early_plateau (by decide) (by decide) (by decide) (by decide),?_⟩,
    ternary_upper (by decide : 1 ≤ 5) (by decide),sep_ternary⟩
  · obtain ⟨a,b,h,hu⟩ := sep_triangle (by decide : 2 ≤ 9) (by decide : 0 < 2) 2
    unfold half at hu; omega
  · obtain ⟨a,b,h,hu⟩ := sep_triangle (by decide : 2 ≤ 5) (by decide : 0 < 2) 3
    unfold half at hu; omega

theorem odd_win (h : 3 ≤ half q) (ho : q%2=1) :
    red .wt q (half q) (half q) = 2 ∧ 3 ≤ red .sep q (half q) (half q) := by
  have hq : 5 ≤ q := by unfold half at h; omega
  have he : base q (half q) = 2 := by
    have hh := base_spec (by omega : 2 ≤ q) (half q)
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have hm := Nat.mul_le_mul_right (half q) hl.le
      have ha := Nat.mul_le_mul_right (half q) (show base q (half q) ≤ 1 by omega)
      rw [one_mul] at ha
      omega
    · have hm := Nat.mul_le_mul_right (half q) (show 3 ≤ base q (half q) by omega)
      omega
  refine ⟨(early_plateau hq ho (by omega : 1 ≤ half q) (by omega)).trans he,?_⟩
  obtain ⟨a,b,hb,hu⟩ := sep_triangle (by omega : 2 ≤ q) (by omega : 0 < half q) (half q)
  by_contra! hn
  have hq' : q = 2*half q+1 := by unfold half; omega
  rcases (show b=0 ∨ b=1 ∨ (b=2 ∧ a=0) by omega) with rfl|rfl|⟨rfl,rfl⟩ <;>
    simp only [Nat.zero_mul,Nat.one_mul] at hu <;> omega

end InfoTheory.PaperProofs.LeeWeightFCLC
