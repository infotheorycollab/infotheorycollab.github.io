module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Mix
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Packing

/-! Sturmian lines, exact odd-alphabet plateaus and separability gaps. -/
@[expose] public section
noncomputable section

/-! ## Dichotomy -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

open Filter
open scoped Topology
variable {M T t r : ℕ} {α : ℝ}

theorem averaged (c : Fin M → Word q r) (b T x : ℝ) (h : ∀ i j : Fin M, i < j →
    b + T*((i.val:ℝ)-j.val) + x*(if across i j then 1 else 0) ≤ leeDist (c i) (c j)) :
    b*pairs M - T*spans M + x*splitSize M ≤ r*optimumSum q M := by
  rw [sub_eq_add_neg,← mul_neg,← total_span,← total_cross,← total_one,
    ← total_mul,← total_mul,← total_mul,← total_add,← total_add]
  apply le_trans _ (total_upper c)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · simpa only [zero_add,mul_one] using h i j ‹_›
  · exact le_rfl

theorem coupled_finite (hq : 2 ≤ q) (hT : 0 < T) (t M : ℕ) :
    2*(t:ℝ)*pairs M - T*(spans M-splitSize M) - splitSize M ≤
      red .wt q T t * optimumSum q M := by
  obtain ⟨p,_,hp⟩ := (red_spec (m := .wt) (t := t) hq hT).1
  let w (i : Fin M) := endpoint T i.val (decide (i.val < M/2))
  have hw (i : Fin M) : w i / T = i.val := ep_div hT _ _
  have h := averaged (fun i => p (w i)) (2*t) T ((T:ℝ)-1) (by
    intro i j hij
    have hl : i.val < j.val := hij
    have hg := hp (w i) (w j) (by rw [hw,hw];omega)
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at hm
    unfold w endpoint gap at hg
    by_cases hx : across i j
    · have h : 2*t+T+T*i.val ≤ T*j.val + leeDist (p (w i)) (p (w j)) + 1 := by
        unfold w endpoint
        simp [hx.1,not_lt.mpr hx.2,bit] at hg ⊢
        omega
      have hh : 2*(t:ℝ)+T+T*i.val ≤ T*j.val + (leeDist (p (w i)) (p (w j)):ℝ) + 1 :=
        by exact_mod_cast h
      rw [ite_eq_left hx];linarith
    · have h : 2*t+T*i.val ≤ T*j.val + leeDist (p (w i)) (p (w j)) := by
        unfold w endpoint
        unfold across at hx
        by_cases hi : i.val < M/2
        · have hj : j.val < M/2 := by omega
          simp [hi,hj,bit] at hg ⊢
          omega
        · have hj : ¬j.val < M/2 := by omega
          simp [hi,hj,bit] at hg ⊢
          omega
      have hh : 2*(t:ℝ)+T*i.val ≤ T*j.val + (leeDist (p (w i)) (p (w j)):ℝ) :=
        by exact_mod_cast h
      rw [ite_eq_right hx];linarith)
  linarith

theorem sep_finite (hq : 2 ≤ q) (hT : 0 < T) (t M : ℕ) (hM : 2 ≤ M) :
    2*(t:ℝ)*pairs M - T*(spans M-optimumSum q M / half q) ≤
      red .sep q T t * optimumSum q M := by
  obtain ⟨a,b,he,p,hp⟩ := (sep_iff hT).mp (red_spec (m := .sep) (t := t) hq hT).1
  let u := min (a*half q) (T-1)
  have h := averaged (fun i : Fin M => p i.val) (2*t+T-(u:ℝ)) T 0 (by
    intro i j hij
    have hl : i.val < j.val := hij
    have hh : 2*(t:ℝ)+T ≤ T*((j.val-i.val:ℕ):ℝ) + u + (leeDist (p i.val) (p j.val):ℝ) :=
      by exact_mod_cast hp i.val j.val hl
    rw [Nat.cast_sub hl.le] at hh
    linarith)
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have hc : (u:ℝ) ≤ T := by exact_mod_cast (show u ≤ T by unfold u; omega)
  have hc' : (u:ℝ) ≤ a * (half q:ℝ) := by exact_mod_cast (min_le_left (a*half q) (T-1))
  have h1 := mul_le_mul_of_nonneg_left (diameter q M) (sub_nonneg.mpr hc)
  have h2 := mul_le_mul_of_nonneg_right hc' (optimum_pos hq hM).le
  rw [he,Nat.cast_add]
  apply le_of_mul_le_mul_left _ hh
  field_simp
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h hh.le]

def L (q M : ℕ) (α : ℝ) :=
  (2*pairs M-α*(spans M-splitSize M))/optimumSum q M

def Lsep (q M : ℕ) (α : ℝ) :=
  2*pairs M/optimumSum q M - (spans M/optimumSum q M - 1/(half q:ℝ))*α

theorem gap_identity (hq : 2 ≤ q) (hM : 2 ≤ M) (α : ℝ) :
    Lsep q M α - L q M α =
      (optimumSum q M-half q*splitSize M)/(half q*optimumSum q M)*α := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have hs := optimum_pos hq hM
  unfold L Lsep
  field_simp
  ring

theorem gap_positive (hq : 2 ≤ q) (hM : 3 ≤ M) (ho : q%2=1) (ha : 0 < α) :
    L q M α < Lsep q M α := by
  rw [← sub_pos,gap_identity hq (by omega)]
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  exact mul_pos (div_pos (sub_pos.mpr (odd_gain hq ho hM))
    (mul_pos hh (optimum_pos hq (by omega)))) ha

theorem gap_even (hq : 2 ≤ q) (hM : 2 ≤ M) (he : 2 ∣ q) (α : ℝ) :
    Lsep q M α = L q M α := by
  rw [← sub_eq_zero,gap_identity hq hM,even_sum he,splitSize,mul_assoc]
  simp

theorem floor_ratio (ha : 0 < α) :
    Tendsto (fun t : ℕ => (⌊α*t⌋₊:ℝ)/t) atTop (𝓝 α) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t : ℕ => α-1/(t:ℝ)) atTop (𝓝 α) by
      simpa using (tendsto_const_nhds (x := α)).sub (tendsto_const_div_atTop_nhds_zero_nat 1))
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hp : (0:ℝ) < t := by exact_mod_cast ht
    field_simp
    linarith [Nat.lt_floor_add_one (α*t)]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact (div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr (Nat.floor_le (by positivity))

theorem lower (hq : 2 ≤ q) (hM : 2 ≤ M) (ha : 0 < α) : L q M α ≤ curve q .wt α := by
  rw [L,div_le_iff₀ (optimum_pos hq hM)]
  have h := ((tendsto_const_nhds (x := 2*pairs M)).sub
    ((floor_ratio ha).mul_const (spans M-splitSize M))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (splitSize M))
  rw [sub_zero] at h
  apply le_of_tendsto_of_tendsto h ((curve_limit hq .wt ha).mul_const _)
  filter_upwards [width_pos ha,eventually_ge_atTop 1] with t hT ht
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  unfold scaledRate
  field_simp
  linarith [coupled_finite hq hT t M]

theorem lower_sep (hq : 2 ≤ q) (hM : 2 ≤ M) (ha : 0 < α) :
    Lsep q M α ≤ curve q .sep α := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have hs := optimum_pos hq hM
  rw [show Lsep q M α = (2*pairs M-α*(spans M-optimumSum q M / half q))/optimumSum q M by
    unfold Lsep; field_simp,div_le_iff₀ hs]
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := 2*pairs M)).sub
    ((floor_ratio ha).mul_const (spans M-optimumSum q M / half q)))
    ((curve_limit hq .sep ha).mul_const _)
  filter_upwards [width_pos ha,eventually_ge_atTop 1] with t hT ht
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ hp
  unfold scaledRate
  rw [← mul_assoc _ _ (optimumSum q M),mul_div_cancel₀ _ hp.ne',mul_sub,
    ← mul_assoc _ _ (spans M-_),mul_div_cancel₀ _ hp.ne']
  linarith [sep_finite hq hT t M hM]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Witness -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- A profile is the sum of endpoint distances paid by a finite family
of columns. The second scalar records the cap used by the thermometer. -/
abbrev Profile := ℕ → Bool → Bool → ℝ
def Witness (q : ℕ) (d : Mode) (c u : ℝ) (D : Profile) : Prop :=
  ∃ r : ℕ, ∃ S : Fin r → Phase q, ∃ w : Fin r → ℝ,
    (∀ j, 0 ≤ w j) ∧ (∀ j i H, Allowed d (window (S j) i H)) ∧
    (∀ i H, ∑ j, w j * indicator d (window (S j) i H) ≤ u) ∧
    (∀ i h, 1 ≤ h → ∀ a b, D h a b = ∑ j, w j * mismatch (S j) i (i+h) a b) ∧ ∑ j, w j = c
variable {d : Mode} {u u' c c' α : ℝ} {D D' : Profile}

omit [NeZero q] in
theorem Witness.add (h : Witness q d c u D) (h' : Witness q d c' u' D') :
    Witness q d (c+c') (u+u') (fun j a b => D j a b + D' j a b) := by
  obtain ⟨r,S,w,hn,hs,ht,he,hw⟩ := h
  obtain ⟨r',S',w',hn',hs',ht',he',hw'⟩ := h'
  refine ⟨r+r',Fin.append S S',Fin.append w w',?_,?_,?_,?_,?_⟩
  · intro j
    refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [hn,hn']
  · intro j
    refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [hs,hs']
  · intro i H
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    exact add_le_add (ht i H) (ht' i H)
  · intro i j hj a b
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,← he i j hj,← he' i j hj]
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hw,hw']

omit [NeZero q] in
theorem Witness.scale (h : Witness q d c u D) {v : ℝ} (hv : 0 ≤ v) :
    Witness q d (v*c) (v*u) (fun j a b => v*D j a b) := by
  obtain ⟨r,S,w,hn,hs,ht,he,hw⟩ := h
  refine ⟨r,S,fun j => v*w j,fun j => mul_nonneg hv (hn j),hs,?_,?_,?_⟩
  · intro i H
    simp only [mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (ht i H) hv
  · intro i j hj a b
    simp only [mul_assoc,← mul_sum,he i j hj]
  · rw [← mul_sum,hw]

omit [NeZero q] in
theorem Witness.nonneg (h : Witness q d c u D) (j : ℕ) (hj : 1 ≤ j) (a b : Bool) :
    0 ≤ D j a b := by
  obtain ⟨r,S,w,hn,_,_,he,_⟩ := h
  rw [he 0 j hj]
  exact sum_nonneg fun i _ => mul_nonneg (hn i) (Nat.cast_nonneg _)

theorem Witness.bound (h : Witness q d c u D) (ha : u ≤ α)
    (hd : ∀ j : ℕ, 1 ≤ j → ∀ a b, 0 < 2-α*lag j a b → 2-α*lag j a b ≤ D j a b) :
    curve q d α ≤ c := by
  have hz := h.nonneg
  obtain ⟨r,S,w,hn,hs,ht,he,hw⟩ := h
  have ho : Observed (⌈2/α⌉₊+1) d α 1 S w := by
    refine ⟨hn,fun j i => hs j i _,fun i => by simpa using (ht i _).trans ha,?_⟩
    intro i j hj _ a b
    rw [← he i j hj, Nat.cast_one,mul_one]
    by_cases h : 0 < 2-α*lag j a b
    · exact hd j hj a b h
    exact (le_of_not_gt h).trans (hz j hj a b)
  simpa only [hw,Nat.cast_one,div_one,curve] using obs_cost (by decide) ho

omit [NeZero q] in
theorem single (s : Phase q) (hs : ∀ i H, Allowed d (window s i H))
    (hu : ∀ i H, indicator d (window s i H) ≤ u)
    (he : ∀ i j, 1 ≤ j → ∀ a b, D j a b = mismatch s i (i+j) a b) : Witness q d 1 u D := by
  exact ⟨1,fun _ => s,fun _ => 1,by simp,fun _ => hs,
    fun i H => by simpa using hu i H,fun i j hj a b => by simpa using he i j hj a b,by simp⟩

theorem thermometer (q : ℕ) [NeZero q] :
    Witness q .sep 1 (half q) (fun _ a b => if a=b then 0 else half q) := by
  apply single (fun _ => tap q)
  · exact fun _ _ => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)
  · intro i H
    have h : Therm (window (fun _ => tap q) i H) := fun _ _ => rfl
    simp [indicator,h]
  · intro i j hj a b
    unfold mismatch disagreement
    rw [tap_gap]
    split <;> simp

def lw (q n : ℕ) := min (n%q) (q-n%q)

theorem bin_linear (hq : 2 ≤ q) (s : ℕ) :
    Witness q .sep 1 0 (fun j _ _ => lw q (j*s)) := by
  apply single (fun i _ => ↑(i*s))
  · exact fun _ _ => Or.inr (Or.inl fun _ => rfl)
  · exact fun _ _ => (indicator_zero hq _ (fun _ => rfl)).le
  · intro i j hj a b
    unfold mismatch disagreement
    dsimp only
    rw [lee_symm,Nat.add_mul,Nat.cast_add,add_sub_cancel_left,lee,ZMod.val_natCast];rfl

def slope (q s : ℕ) (shift : Bool) : Profile :=
  fun j a b => lw q ((j+(if shift then bit a else 0)-(if shift then bit b else 0))*s)

theorem linear (q s : ℕ) [NeZero q] (shift : Bool) :
    Witness q .wt 1 0 (slope q s shift) := by
  apply single (q := q) (fun i a => (↑(i*s):ZMod q)-(↑((if shift then bit a else 0)*s):ZMod q))
  · exact fun _ _ => Or.inl rfl
  · simp [indicator]
  · intro i j hj a b
    unfold mismatch disagreement
    dsimp only
    rw [lee_symm]
    have hl : (if shift then bit b else 0) ≤ j+(if shift then bit a else 0) := by
      cases shift <;> cases b <;> simp [bit]; omega
    unfold slope lw
    rw [← ZMod.val_natCast (n := q), ← show ∀ x : ZMod q, lee x = min x.val (q-x.val) from fun _ => rfl]
    rw [Nat.cast_mul,Nat.cast_sub hl]
    push_cast
    congr 2
    ring

def BinOffer (q : ℕ) (c : ℝ) (f : ℕ → ℝ) :=
  Witness q .sep c 0 (fun j _ _ => f j)

theorem BinOffer.bound {f : ℕ → ℝ} (h : BinOffer q c f) (hq : 2 ≤ q) (hu : 0 ≤ u)
    (ha : u ≤ α) (hd : ∀ j : ℕ, 1 ≤ j → 0 < 2-α*(j-1)-u → 2-α*(j-1)-u ≤ f j) :
    curve q .sep α ≤ u/half q + c := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have h' := ((thermometer q).scale (div_nonneg hu hh.le)).add h
  rw [mul_one,div_mul_cancel₀ _ hh.ne',add_zero] at h'
  apply h'.bound ha
  intro j hj a b _
  have he : 2-α*(j-1)-u ≤ f j := by
    rcases lt_or_ge 0 (2-α*(j-1)-u) with ht|ht
    · exact hd j hj ht
    exact ht.trans (Witness.nonneg h j hj false false)
  cases a <;> cases b <;> norm_num [lag,bit,div_mul_cancel₀ _ hh.ne'] <;> linarith

theorem BinOffer.two (hq : 2 ≤ q) (s v : ℕ) (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    BinOffer q (c+c') (fun j => c*lw q (j*s) + c'*lw q (j*v)) := by
  simpa only [BinOffer,mul_one,mul_zero,add_zero] using
    ((bin_linear hq s).scale hc).add ((bin_linear hq v).scale hc')

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Round -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- Linear coupled cycles at α = 1/2. Heights are scaled by 2q,
so the slope interpolation uses integer multiplicities. -/
def weight (q n j : ℕ) : ℝ :=
  (5-(n%5:ℕ):ℝ)*lw q (j*(n/5)) + (n%5:ℕ)* (lw q (j*(n/5+1)):ℝ)

def first (j : ℕ) := if j=1 then 2 else if j=2 then 1 else if j=3 then 1 else if j=4 then 2 else 0
def second (j : ℕ) := if j=1 then 1 else if j=2 then 2 else if j=3 then 2 else if j=4 then 1 else 0

theorem height (j a b : ℕ) (hj : 1 ≤ j) (ha : a ≤ 1) (hb : b ≤ 1) :
    4+a ≤ j+b+first j+second (j+a-b) := by
  unfold first second
  split_ifs <;> omega

theorem floor_blend (n : ℕ) :
    (5-(n%5:ℕ):ℝ)*(n/5:ℕ)+(n%5:ℕ)*((n/5:ℕ)+1:ℝ) = n := by
  have h : ((n%5:ℕ):ℝ)+5*(n/5:ℕ) = n := by exact_mod_cast Nat.mod_add_div n 5
  linarith

theorem wt_nonneg (q n j : ℕ) : 0 ≤ weight q n j := by
  unfold weight
  have h : ((n%5:ℕ):ℝ) ≤ 5 := by exact_mod_cast (Nat.mod_lt n (by decide : 0<5)).le
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (by positivity)) (by positivity)

omit [NeZero q] in
theorem first_weight (hq : 33 ≤ q) (j : ℕ) : (q:ℝ)*first j ≤ weight q (2*q) j := by
  have h (s : ℕ) (hs : s=2*q/5 ∨ s=2*q/5+1) :
      (lw q (1*s):ℝ) = s ∧ (lw q (2*s):ℝ) = q-2*(s:ℝ) ∧
      (lw q (3*s):ℝ) = 3*(s:ℝ)-q ∧ (lw q (4*s):ℝ) = 2*(q:ℝ)-4*s := by
    unfold lw
    rw [Nat.mod_eq_of_lt (by omega : 1*s < q),Nat.mod_eq_of_lt (by omega : 2*s < q),
      Nat.mod_eq_sub_mod (by omega : q ≤ 3*s),Nat.mod_eq_of_lt (by omega : 3*s-q < q),
      Nat.mod_eq_sub_mod (by omega : q ≤ 4*s),Nat.mod_eq_of_lt (by omega : 4*s-q < q)]
    repeat' apply And.intro
    all_goals try rw [eq_sub_iff_add_eq]
    all_goals norm_cast; omega
  obtain ⟨a,b,c,d⟩ := h _ (.inl rfl)
  obtain ⟨e,f,g,i⟩ := h _ (.inr rfl)
  have hu := floor_blend (2*q)
  push_cast at hu
  unfold first
  split_ifs with h1 h2 h3 h4
  · rw [h1,weight,a,e];push_cast;linarith
  · rw [h2,weight,b,f];push_cast;linarith
  · rw [h3,weight,c,g];push_cast;linarith
  · rw [h4,weight,d,i];push_cast;linarith
  · simpa using wt_nonneg q (2*q) j

omit [NeZero q] in
theorem second_weight (hq : 33 ≤ q) (j : ℕ) : (q:ℝ)*second j ≤ weight q q j := by
  have h (s : ℕ) (hs : s=q/5 ∨ s=q/5+1) :
      (lw q (1*s):ℝ) = s ∧ (lw q (2*s):ℝ) = 2*(s:ℝ) ∧
      (lw q (3*s):ℝ) = q-3*(s:ℝ) ∧ (lw q (4*s):ℝ) = q-4*(s:ℝ) := by
    unfold lw
    rw [Nat.mod_eq_of_lt (by omega : 1*s < q),Nat.mod_eq_of_lt (by omega : 2*s < q),
      Nat.mod_eq_of_lt (by omega : 3*s < q),Nat.mod_eq_of_lt (by omega : 4*s < q)]
    repeat' apply And.intro
    all_goals try rw [eq_sub_iff_add_eq]
    all_goals norm_cast; omega
  obtain ⟨a,b,c,d⟩ := h _ (.inl rfl)
  obtain ⟨e,f,g,i⟩ := h _ (.inr rfl)
  have hu := floor_blend q
  unfold second
  split_ifs with h1 h2 h3 h4
  · rw [h1,weight,a,e];push_cast;linarith
  · rw [h2,weight,b,f];push_cast;linarith
  · rw [h3,weight,c,g];push_cast;linarith
  · rw [h4,weight,d,i];push_cast;linarith
  · simpa using wt_nonneg q q j

theorem blended (n : ℕ) (shift : Bool) :
    Witness q .wt 5 0 (fun j a b =>
      weight q n (j+(if shift then bit a else 0)-(if shift then bit b else 0))) := by
  have h : ((n%5:ℕ):ℝ) ≤ 5 := by exact_mod_cast (Nat.mod_lt n (by decide : 0<5)).le
  simpa only [weight,slope,mul_one,mul_zero,add_zero,sub_add_cancel] using
    ((linear q (n/5) shift).scale (sub_nonneg.mpr h)).add
      ((linear q (n/5+1) shift).scale (Nat.cast_nonneg (α := ℝ) (n%5)))

theorem half_large (hq : 33 ≤ q) : curve q .wt (1/2) ≤ 5/q := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hx := ((blended (q := q) (2*q) false).add (blended q true)).scale
    (show (0:ℝ) ≤ 1/(2*q) by positivity)
  rw [show (5:ℝ)/q = 1/(2*q)*(5+5) by ring]
  apply hx.bound (by norm_num)
  intro j hj a b _
  have ha : bit a ≤ 1 := by cases a <;> decide
  have hb : bit b ≤ 1 := by cases b <;> decide
  have h : (4:ℝ)+bit a ≤ j+bit b+(first j:ℝ)+second (j+bit a-bit b) :=
    by exact_mod_cast height j _ _ hj ha hb
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.sub_zero,lag]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hp.le,first_weight hq j,second_weight hq (j+bit a-bit b)]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Small -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

abbrev Ray := ℕ × ℕ × ℕ

def rayCost (l : List Ray) := (l.map Prod.fst).sum
def rayPay (q j : ℕ) (a b : Bool) (l : List Ray) :=
  (l.map fun (w,s,d) => w*lw q (j*s+(bit b+q-bit a)*d)).sum

theorem rays (l : List Ray) :
    Witness q .wt (rayCost l) 0 (fun j a b => rayPay q j a b l) := by
  induction l with
  | nil =>
    refine ⟨0,Fin.elim0,Fin.elim0,?_ ,?_ ,?_ ,?_ ,?_⟩ <;> simp [rayPay,rayCost]
  | cons x l ih =>
    obtain ⟨w,s,d⟩ := x
    have h : Witness q .wt 1 0 (fun j a b => lw q (j*s+(bit b+q-bit a)*d)) := by
      apply single (q := q) (fun i a => ↑(i*s+bit a*d))
      · exact fun _ _ => Or.inl rfl
      · simp [indicator]
      · intro i j hj a b
        have hp := NeZero.pos q
        have hx : bit a ≤ bit b + q := by cases a <;> simp [bit];omega
        unfold mismatch disagreement lw
        rw [← ZMod.val_natCast (n := q), ← show ∀ x : ZMod q, lee x = min x.val (q-x.val) from fun _ => rfl]
        rw [lee_symm ((↑(i*s+bit a*d)):ZMod q)]
        push_cast [Nat.cast_sub hx]
        rw [ZMod.natCast_self]
        congr 2; ring
    simpa only [rayCost,rayPay,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      mul_one,mul_zero,add_zero] using (h.scale (Nat.cast_nonneg (α := ℝ) w)).add ih

theorem ray_bound (l : List Ray) (A B H : ℕ) (hB : 0 < B) (hH : 2*B ≤ A*H)
    (hp : ∀ j : Fin H, ∀ a b : Bool,
      2*B + A*bit a ≤ A*(j.val+1+bit b)+rayPay q (j.val+1) a b l) :
    curve q .wt ((A:ℝ)/B) ≤ rayCost l / (B:ℝ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have h := (rays (q := q) l).scale (show 0 ≤ 1/(B:ℝ) by positivity)
  rw [one_div,inv_mul_eq_div,mul_zero] at h
  apply h.bound (by positivity)
  intro j hj a b hpos
  have ht : j ≤ H := by
    by_contra! h
    have hx : (H:ℝ) ≤ lag j a b := by
      have hl : (H:ℝ)+1 ≤ j := by exact_mod_cast h
      unfold lag
      cases a <;> cases b <;> norm_num [bit] <;> linarith
    have hy : (2:ℝ) ≤ A/B*(H:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hb];exact_mod_cast hH
    linarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ A/B by positivity)]
  have hn := hp ⟨j-1,by omega⟩ a b
  simp only [Nat.sub_add_cancel hj] at hn
  have he : 2*(B:ℝ) + (A:ℝ)*bit a ≤ A*((j:ℝ)+bit b)+rayPay q j a b l := by exact_mod_cast hn
  unfold lag
  field_simp
  linarith

theorem half_7 : curve 7 .wt (1/2) ≤ 5/7 := by
  have h := ray_bound (q := 7) [(4, 1, 5), (1, 2, 0), (4, 3, 0), (1, 3, 1)]
    7 14 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_9 : curve 9 .wt (1/2) ≤ 5/9 := by
  have h := ray_bound (q := 9) [(1, 1, 6), (4, 2, 7), (2, 3, 1), (3, 4, 0)]
    9 18 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_11 : curve 11 .wt (1/2) ≤ 5/11 := by
  have h := ray_bound (q := 11) [(22, 2, 9), (7, 4, 1), (29, 4, 10), (2, 5, 0)]
    66 132 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_13 : curve 13 .wt (1/2) ≤ 5/13 := by
  have h := ray_bound (q := 13) [(37, 1, 8), (64, 4, 11), (23, 5, 3), (36, 6, 1)]
    208 416 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_15 : curve 15 .wt (1/2) ≤ 5/15 := by
  have h := ray_bound (q := 15) [(1, 6, 0), (1, 3, 12)]
    3 6 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_17 : curve 17 .wt (1/2) ≤ 5/17 := by
  have h := ray_bound (q := 17) [(1, 6, 0), (4, 7, 0), (3, 3, 14), (2, 4, 13)]
    17 34 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_19 : curve 19 .wt (1/2) ≤ 5/19 := by
  have h := ray_bound (q := 19) [(22, 3, 13), (5, 3, 15), (34, 6, 0), (19, 9, 0)]
    152 304 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_21 : curve 21 .wt (1/2) ≤ 5/21 := by
  have h := ray_bound (q := 21) [(3, 8, 0), (2, 9, 0), (4, 4, 17), (1, 5, 16)]
    21 42 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_23 : curve 23 .wt (1/2) ≤ 5/23 := by
  have h := ray_bound (q := 23) [(4, 9, 0), (1, 10, 0), (2, 4, 19), (3, 5, 18)]
    23 46 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_25 : curve 25 .wt (1/2) ≤ 5/25 := by
  have h := ray_bound (q := 25) [(1, 10, 0), (1, 5, 20)]
    5 10 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_27 : curve 27 .wt (1/2) ≤ 5/27 := by
  have h := ray_bound (q := 27) [(1, 10, 0), (4, 11, 0), (3, 5, 22), (2, 6, 21)]
    27 54 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_29 : curve 29 .wt (1/2) ≤ 5/29 := by
  have h := ray_bound (q := 29) [(2, 11, 0), (3, 12, 0), (1, 5, 24), (4, 6, 23)]
    29 58 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_31 : curve 31 .wt (1/2) ≤ 5/31 := by
  have h := ray_bound (q := 31) [(3, 12, 0), (2, 13, 0), (4, 6, 25), (1, 7, 24)]
    31 62 4 (by decide) (by decide) (by decide)
  norm_num [rayCost] at h ⊢
  exact h

theorem half_coupled (hq : 7 ≤ q) (ho : q%2=1) :
    curve q .wt (1/2) ≤ 5/q := by
  by_cases h : 33 ≤ q
  · exact half_large h
  by_cases h7 : q=7
  · subst q; exact half_7
  by_cases h9 : q=9
  · subst q; exact half_9
  by_cases h11 : q=11
  · subst q; exact half_11
  by_cases h13 : q=13
  · subst q; exact half_13
  by_cases h15 : q=15
  · subst q; exact half_15
  by_cases h17 : q=17
  · subst q; exact half_17
  by_cases h19 : q=19
  · subst q; exact half_19
  by_cases h21 : q=21
  · subst q; exact half_21
  by_cases h23 : q=23
  · subst q; exact half_23
  by_cases h25 : q=25
  · subst q; exact half_25
  by_cases h27 : q=27
  · subst q; exact half_27
  by_cases h29 : q=29
  · subst q; exact half_29
  by_cases h31 : q=31
  · subst q; exact half_31
  omega

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Bin Cycles -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

variable {n : ℕ}

omit [NeZero q] in
theorem periodic_bin (hq : 2 ≤ q) (s : ℕ → ZMod q) (hs : ∀ i, s (i+n)=s i) :
    BinOffer q n (fun j => ∑ i ∈ range n, disagreement (s i) (s (i+j))) := by
  refine ⟨n,fun k i _ => s (k.val+i),fun _ => 1,by simp,?_,?_,?_,by simp⟩
  · exact fun _ _ _ => Or.inr (Or.inl fun _ => rfl)
  · intro i H
    have hu (k : Fin n) : BinEdge (window (fun i _ => s (k.val+i)) i H) := fun _ => rfl
    simp [indicator_zero hq _ (hu _)]
  · intro i j hj a b
    have he := shift_sum (N := n) (fun k => disagreement (s k) (s (k+j)))
      (fun k => by rw [hs,show k+n+j=k+j+n by omega,hs]) i
    simp only [mismatch,one_mul,← Nat.add_assoc]
    rw [← he,← Fin.sum_univ_eq_sum_range]

theorem five_half : curve 5 .sep (1/2) ≤ 21/20 := by
  let s (i : ℕ) : ZMod 5 := ![0,1,3,4,1,3] ⟨i%6,by omega⟩
  have hv := periodic_bin (by decide : 2 ≤ 5) (n := 6) s (by intro i; simp [s])
  have hw := ((bin_linear (by decide : 2 ≤ 5) 2).scale (show (0:ℝ) ≤ 1/2 by norm_num)).add
    (Witness.scale hv (show (0:ℝ) ≤ 1/20 by norm_num))
  let f (j : ℕ) := 1/2*(lw 5 (j*2):ℝ)+1/20*∑ i ∈ range 6, disagreement (s i) (s (i+j))
  have h : BinOffer 5 (4/5) f := by norm_num [BinOffer,f] at hw ⊢;exact hw
  have he : (1:ℝ)/2/half 5+4/5=21/20 := by norm_num [half]
  rw [← he]
  apply h.bound (by decide) (by norm_num) le_rfl
  intro j hj hp
  have hu : j ≤ 3 := by
    by_contra! h
    have : (4:ℝ) ≤ j := by exact_mod_cast h
    linarith
  have hx (j : ℕ) : f j =
      1/2*(lw 5 (j*2):ℝ) + 1/20*↑(∑ i ∈ range 6, lee (s i-s (i+j))) := by
    simp [f,disagreement]
  rw [hx]
  have h1 : (∑ i ∈ range 6, lee (s i-s (i+1))) = 10 := by unfold s;decide
  have h2 : (∑ i ∈ range 6, lee (s i-s (i+2))) = 10 := by unfold s;decide
  have h3 : (∑ i ∈ range 6, lee (s i-s (i+3))) = 2 := by unfold s;decide
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h <;>
    rw [h] <;> first | rw [h1] | rw [h2] | rw [h3]
  all_goals norm_num [lw]

theorem sep_peak (hq : 5 ≤ q) (ho : q%2=1) :
    curve q .sep ((2*(half q:ℝ)-2)/(2*(half q:ℝ)-1)) ≤ 2/half q := by
  let h := half q
  have hh : 2 ≤ h := by unfold h half;omega
  have he : q=2*h+1 := by unfold h half;omega
  have hr : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < 2*h-1 := by linarith
  have hx : (0:ℝ) < h := by linarith
  let a := (2*(h:ℝ)-2)/(2*h-1)
  have ha : 2/3 ≤ a := by unfold a; rw [le_div_iff₀ hp];linarith
  have hw := (bin_linear (by omega : 2 ≤ q) h).scale (show (0:ℝ) ≤ 2/(2*h-1) by positivity)
  rw [mul_one,mul_zero] at hw
  rw [show (2:ℝ)/half q = a/half q+2/(2*h-1) by change (2:ℝ)/h = a/h+_; unfold a;field_simp;ring]
  apply BinOffer.bound hw (by omega) (by linarith : 0 ≤ a) le_rfl
  intro j hj ht
  have hu : j ≤ 2 := by
    by_contra! h
    have : (3:ℝ) ≤ j := by exact_mod_cast h
    nlinarith
  have h1 : lw q (1*h) = h := by unfold lw;rw [Nat.mod_eq_of_lt (by omega)];omega
  have h2 : lw q (2*h) = 1 := by unfold lw;rw [Nat.mod_eq_of_lt (by omega)];omega
  unfold a
  rcases (show j=1 ∨ j=2 by omega) with h|h
  · rw [h,h1];push_cast;field_simp;linarith
  · rw [h,h2];push_cast;field_simp;linarith

theorem sep_half (hq : 5 ≤ q) (ho : q%2=1) :
    curve q .sep (1/2) ≤ 1/2/half q + 4/q := by
  by_cases h5 : q=5
  · subst q;norm_num [half];exact five_half
  let h := half q
  let s := (h+2)/2
  have hh : 3 ≤ h := by unfold h half;omega
  have he : q=2*h+1 := by unfold h half;omega
  have hr : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hq' : (q:ℝ) = 2*h+1 := by exact_mod_cast he
  have hs : (2:ℝ)*s ≤ h+2 := by exact_mod_cast (show 2*s ≤ h+2 by unfold s;omega)
  have hs' : (h:ℝ)+1 ≤ 2*s := by exact_mod_cast (show h+1 ≤ 2*s by unfold s;omega)
  have hpos : (0:ℝ) < 2*h-2*s := by linarith
  have hqpos : (0:ℝ) < q := by linarith
  let b := (2*(h:ℝ)-3)/(q*(2*(h:ℝ)-2*s))
  let a := 4/(q:ℝ)-b
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have ha : 0 ≤ a := by
    unfold a b
    rw [sub_nonneg]
    have : (0:ℝ) < h-s := by linarith
    field_simp; linarith
  have hw := BinOffer.two (by omega : 2 ≤ q) h s ha hb
  rw [show (4:ℝ)/q=a+b by unfold a; ring]
  apply hw.bound (by omega) (by norm_num) le_rfl
  intro j hj ht
  have hu : j ≤ 3 := by
    by_contra! h
    have : (4:ℝ) ≤ j := by exact_mod_cast h
    linarith
  have h1 : (lw q (1*h):ℝ)=h := by unfold lw;norm_cast;rw [Nat.mod_eq_of_lt (by omega)];omega
  have h2 : (lw q (2*h):ℝ)=1 := by unfold lw;norm_cast;rw [Nat.mod_eq_of_lt (by omega)];omega
  have h3 : (lw q (3*h):ℝ)=h-1 := by
    unfold lw;rw [eq_sub_iff_add_eq];norm_cast
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)];omega
  have g1 : (lw q (1*s):ℝ)=s := by unfold lw s;norm_cast;rw [Nat.mod_eq_of_lt (by omega)];omega
  have g2 : (lw q (2*s):ℝ)=q-2*(s:ℝ) := by
    unfold lw s;rw [eq_sub_iff_add_eq];norm_cast;rw [Nat.mod_eq_of_lt (by omega)];omega
  have g3 : (lw q (3*s):ℝ)=q-3*(s:ℝ) := by
    unfold lw s;rw [eq_sub_iff_add_eq];norm_cast
    by_cases h : 3*((h+2)/2)=q
    · rw [h,Nat.mod_self];omega
    rw [Nat.mod_eq_of_lt (by omega)];omega
  have hw₁ : (a+b)*q = 4 := by unfold a;rw [sub_add_cancel,div_mul_cancel₀ _ hqpos.ne']
  have hw₂ : b*(q*(2*(h:ℝ)-2*s))=2*h-3 := div_mul_cancel₀ _ (by positivity)
  have hd₁ : a*h+b*s = 3/2 := by
    apply mul_right_cancel₀ hqpos.ne'
    linarith only [hw₂,congrArg (· * (h:ℝ)) hw₁,hq']
  have hd₂ : a+b*(q-2*(s:ℝ)) = 1 := by
    rw [hq'] at hw₁ ⊢;linarith only [hd₁,hw₁]
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with k|k|k
  · rw [k,h1,g1,hd₁];norm_num
  · rw [k,h2,g2,mul_one,hd₂];norm_num
  · rw [k,h3,g3]
    have hx : 3*(s:ℝ) ≤ q := by exact_mod_cast (show 3*s ≤ q by unfold s;omega)
    push_cast
    linarith [mul_nonneg hb (sub_nonneg.mpr hx)]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Odd -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

open Filter
open scoped Topology
variable {d : Mode} {p C b m x y α : ℝ}

theorem base_curve (hq : 2 ≤ q) (d : Mode) (ha : 0 < α) :
    2/(half q:ℝ) ≤ curve q d α := by
  apply ge_of_tendsto (curve_limit hq d ha)
  filter_upwards [width_pos ha,eventually_ge_atTop 1] with t hT ht
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  rw [scaledRate,div_le_div_iff₀ hh (Nat.cast_pos.mpr ht)]
  exact_mod_cast adjacent hq hT

theorem odd_three (hq : 5 ≤ q) (ho : q%2=1) : optimumSum q 3 = q := by
  have hs := scaled_optimum (q := q) (M := 3)
  have hh : 3*half q%q=half q-1 := by
    unfold half
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  rw [hh,Nat.cast_sub (by unfold half;omega)] at hs
  have he : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
  have hp : (0:ℝ) < q := by positivity
  push_cast at hs
  apply mul_left_cancel₀ hp.ne'
  rw [he] at hs ⊢
  linarith

theorem coupled_peak (hq : 5 ≤ q) (ho : q%2=1) :
    curve q .wt (1-1/half q) ≤ 2/half q := by
  let h := half q
  have hh : 2 ≤ h := by unfold h half;omega
  have hr : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < h := by linarith
  let p := 1-1/(h:ℝ)
  have ha : 0 < p := by unfold p;rw [sub_pos,div_lt_iff₀ hp];linarith
  have hb : Tendsto (fun n : ℕ => p + 1/n) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  apply le_of_tendsto (((curve_continuous (by omega : 2 ≤ q) .wt).continuousAt
    (isOpen_Ioi.mem_nhds ha)).tendsto.comp hb)
  filter_upwards [eventually_ge_atTop 1] with n hn
  let t := h*n
  let T := (h-1)*n+1
  have ht : 1 ≤ t := Nat.mul_pos (by omega) hn
  have hT : 0 < T := Nat.succ_pos _
  have he : base q t = 2*n := by
    have hx := base_spec (by omega : 2 ≤ q) t
    have hy : t = n*half q := Nat.mul_comm _ _
    have hl : (2*n)*half q = 2*t := by rw [hy,mul_assoc]
    have hz : (2*n+1)*half q = 2*t+half q := by rw [Nat.succ_mul,hl]
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (by omega : base q t*half q < (2*n+1)*half q)))
      (Nat.le_of_mul_le_mul_right (by omega : 2*n*half q ≤ base q t*half q) (by omega))
  have ht' : (2*t-base q t)/2+1 ≤ T := by
    rw [he]
    unfold T t
    rw [Nat.sub_mul,one_mul];omega
  have hw := early_plateau hq ho ht ht'
  have ha' : (T:ℝ) ≤ (p+1/n)*t := by
    unfold T t p
    have hz : (0:ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    rw [add_mul,show (1/(n:ℝ))*(h*n) = h by field_simp,
      show (1-1/(h:ℝ))*(h*n)=(h-1:ℝ)*n by field_simp]
    linarith
  have hL := code_lower (by omega : 2 ≤ q) .wt (⌈2/(p+1/n)⌉₊+1) ht hT ha'
  rw [hw,he] at hL
  change curve q .wt (p+1/n) ≤ 2/h
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  unfold curve
  unfold t at hL
  push_cast at hL
  linarith

theorem between (hq : 2 ≤ q) (hx : 0 < x) (hxy : x < y)
    (hl : curve q d x ≤ b-m*x) (hr : curve q d y ≤ b-m*y)
    (ha : x ≤ α) (ha' : α ≤ y) : curve q d α ≤ b-m*α := by
  have h : 0 < y-x := sub_pos.mpr hxy
  let u := (y-α)/(y-x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha') h.le
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one h).mpr (by linarith))
  have he : u*x+(1-u)*y=α := by unfold u; field_simp;ring
  have hc := (curve_convex hq d).2 (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show y ∈ Set.Ioi (0:ℝ) from hx.trans hxy) hu hv (by ring)
  simp only [smul_eq_mul,he] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hl hu,mul_le_mul_of_nonneg_left hr hv,
    congrArg (m * ·) he]

def thresholdSet (q : ℕ) [NeZero q] (d : Mode) :=
  {α : ℝ | 0 < α ∧ curve q d α = 2/half q}

theorem plateau_spec (hq : 2 ≤ q) (hp : 0 < p) (hm : 0 < m)
    (h : b-m*p = 2/half q)
    (hl : ∀ α > 0, b-m*α ≤ curve q d α)
    (hu : curve q d p ≤ 2/half q) :
    thresholdSet q d = Set.Ici p ∧ sInf (thresholdSet q d) = p := by
  suffices thresholdSet q d = Set.Ici p by
    rw [this]; exact ⟨rfl,(show IsLeast (Set.Ici p) p from ⟨le_rfl,fun _ h => h⟩).csInf_eq⟩
  ext α
  constructor
  · rintro ⟨ha,he⟩
    have hx := hl α ha
    exact le_of_not_gt fun h' => by linarith [mul_lt_mul_of_pos_left h' hm]
  · intro ha
    exact ⟨hp.trans_le ha,le_antisymm ((curve_anti hq d hp ha).trans hu)
      (base_curve hq d (hp.trans_le ha))⟩

theorem odd_lines (hq : 5 ≤ q) (ho : q%2=1) (ha : 0 < α) :
    6/(q:ℝ)-(2/q)*α ≤ curve q .wt α ∧
    6/(q:ℝ)-((2*half q-1)/(half q*(q:ℝ)))*α ≤ curve q .sep α := by
  have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  have hp : (0:ℝ) < q := by positivity
  have he : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
  constructor
  · apply le_trans _ (lower (by omega : 2 ≤ q) (by decide : 2 ≤ 3) ha)
    rw [L,odd_three hq ho]
    norm_num [spans,pairs,splitSize]
    exact le_of_eq (by ring)
  · apply le_trans _ (lower_sep (by omega : 2 ≤ q) (by decide : 2 ≤ 3) ha)
    rw [Lsep,odd_three hq ho]
    norm_num [spans,pairs,splitSize]
    apply le_of_eq
    field_simp
    rw [he];ring

def wtThreshold (q : ℕ) := 1-1/(half q:ℝ)
def sepThreshold (q : ℕ) := (2*(half q:ℝ)-2)/(2*(half q:ℝ)-1)
def sepSlope (q : ℕ) := (2*(half q:ℝ)-1)/(half q*(q:ℝ))

theorem odd_thresholds (hq : 5 ≤ q) (ho : q%2=1) :
    1/2 ≤ wtThreshold q ∧ wtThreshold q < sepThreshold q ∧ sepThreshold q < 1 ∧
    (thresholdSet q .wt = Set.Ici (wtThreshold q) ∧ sInf (thresholdSet q .wt) = wtThreshold q) ∧
    (thresholdSet q .sep = Set.Ici (sepThreshold q) ∧ sInf (thresholdSet q .sep) = sepThreshold q) := by
  have hr : (2:ℝ) ≤ half q := by exact_mod_cast (show 2 ≤ half q by unfold half;omega)
  have hp : (0:ℝ) < half q := by linarith
  have hh : 0 < 2*(half q:ℝ)-1 := by linarith
  have hq' : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
  have hl : 1/2 ≤ wtThreshold q := by
    unfold wtThreshold; field_simp;linarith
  have hm : wtThreshold q < sepThreshold q := by
    unfold wtThreshold sepThreshold;rw [lt_div_iff₀ hh];field_simp;linarith
  refine ⟨hl,hm,by unfold sepThreshold; rw [div_lt_iff₀ hh];linarith,?_,?_⟩
  · refine plateau_spec (by omega) (by linarith) (by positivity : (0:ℝ) < 2/q)
      (b := 6/q) ?_ (fun a ha => (odd_lines hq ho ha).1) (coupled_peak hq ho)
    unfold wtThreshold; field_simp;rw [hq'];ring
  · refine plateau_spec (by omega) (by linarith) (by unfold sepSlope;positivity : 0 < sepSlope q)
      (b := 6/q) ?_ (fun a ha => (odd_lines hq ho ha).2) (sep_peak hq ho)
    unfold sepSlope sepThreshold;field_simp;rw [hq'];ring

theorem odd_coupled (hq : 5 ≤ q) (ho : q%2=1) (ha : 1/2 ≤ α) :
    curve q .wt α = if wtThreshold q ≤ α then (2:ℝ)/half q else (6-2*α)/q := by
  obtain ⟨hl,_,_,⟨hw,_⟩,_⟩ := odd_thresholds hq ho
  split
  · next h => exact (show α ∈ thresholdSet q .wt by rw [hw];exact h).2
  rename_i h
  have hq7 : 7 ≤ q := by
    by_contra! hq'
    have he : q=5 := by omega
    subst q;norm_num [wtThreshold,half] at h;linarith
  have hu := (odd_lines hq ho (show 0 < α by linarith)).1
  rw [show (6-2*α)/q=6/(q:ℝ)-2/q*α by ring]
  apply le_antisymm _ hu
  apply between (by omega) (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2 < wtThreshold q) _ _ ha (by linarith)
  · rw [show 6/(q:ℝ)-2/q*(1/2)=5/q by ring]
    exact half_coupled hq7 ho
  · apply (coupled_peak hq ho).trans
    apply le_of_eq
    have hh : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
    have he : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
    unfold wtThreshold;field_simp;rw [he];ring

theorem odd_separable (hq : 5 ≤ q) (ho : q%2=1) (ha : 1/2 ≤ α) :
    curve q .sep α = if sepThreshold q ≤ α then (2:ℝ)/half q else 6/q-sepSlope q*α := by
  obtain ⟨hl,hm,_,_,⟨hs,_⟩⟩ := odd_thresholds hq ho
  split
  · next h => exact (show α ∈ thresholdSet q .sep by rw [hs];exact h).2
  rename_i h
  have hr : (2:ℝ) ≤ half q := by exact_mod_cast (show 2 ≤ half q by unfold half;omega)
  have hp : (0:ℝ) < half q := by linarith
  have hh : 0 < 2*(half q:ℝ)-1 := by linarith
  have he : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
  apply le_antisymm _ (odd_lines hq ho (show 0 < α by linarith)).2
  apply between (by omega) (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2 < sepThreshold q) _ _ ha (by linarith)
  · apply (sep_half hq ho).trans
    apply le_of_eq
    field_simp;rw [he];ring
  · apply (sep_peak hq ho).trans
    apply le_of_eq
    unfold sepThreshold;field_simp;rw [he];ring

theorem triangle_gap (hq : 7 ≤ q) (ho : q%2=1) (ha : 1/2 ≤ α) (hb : α ≤ sepThreshold q) :
    curve q .sep α - curve q .wt α =
      if α ≤ wtThreshold q then α/(half q*q:ℝ) else sepSlope q * (sepThreshold q-α) := by
  have h5 : 5 ≤ q := by omega
  have hr : (2:ℝ) ≤ half q := by exact_mod_cast (show 2 ≤ half q by unfold half;omega)
  have hp : (0:ℝ) < half q := by linarith
  have hh : 0 < 2*(half q:ℝ)-1 := by linarith
  have he : (q:ℝ)=2*half q+1 := by exact_mod_cast (show q=2*half q+1 by unfold half;omega)
  have g : 2/(half q:ℝ) = 6/q-sepSlope q*sepThreshold q := by
    unfold sepSlope sepThreshold;field_simp;rw [he];ring
  have g' : 2/(half q:ℝ) = (6-2*wtThreshold q)/q := by
    unfold wtThreshold;field_simp;rw [he];ring
  rw [odd_separable h5 ho ha,odd_coupled h5 ho ha]
  rw [show (if sepThreshold q ≤ α then 2/(half q:ℝ) else (6:ℝ)/q-sepSlope q*α) =
    6/q-sepSlope q*α by
      split
      · next h => rw [le_antisymm hb h,g]
      · rfl]
  split
  · next h =>
      split
      · next k => rw [g',le_antisymm h k];unfold sepSlope;field_simp;ring
      · rw [g];ring
  · next h =>
      rw [ite_eq_left (le_of_not_ge h)]
      unfold sepSlope;field_simp;ring

theorem triangle_peak (hq : 7 ≤ q) (ho : q%2=1) :
    curve q .sep (wtThreshold q) - curve q .wt (wtThreshold q) =
      ((half q:ℝ)-1)/((half q:ℝ)^2*q) := by
  obtain ⟨ha,hb,_⟩ := odd_thresholds (by omega : 5 ≤ q) ho
  rw [triangle_gap hq ho ha hb.le,ite_eq_left le_rfl]
  have hp : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half;omega)
  unfold wtThreshold;field_simp

end InfoTheory.PaperProofs.LeeWeightFCLC.LP
