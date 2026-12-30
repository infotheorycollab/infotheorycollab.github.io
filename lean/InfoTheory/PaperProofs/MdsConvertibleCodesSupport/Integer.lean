module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Curve

@[expose] public section
noncomputable section

/-! Integer minimizer of read, the only possible tie, and the cutoff. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime
open Finset

variable (P : Regime) {n j L : ℕ}

structure Smallest (n : ℕ) : Prop where
  inside : P.In n
  best : ∀ j : ℕ, P.In j → P.gain j ≤ P.gain n
  prior : ∀ j : ℕ, j < n → P.gain j < P.gain n

theorem smallest : ∃ n, P.Smallest n := by
  let S := range (⌊P.X⌋₊+1)
  have hs (j : ℕ) : j ∈ S ↔ P.In j := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff P.start.2]
    exact ⟨fun h => ⟨Nat.cast_nonneg _,h⟩,fun h => h.2⟩
  have h0 : S.Nonempty := ⟨0,(hs 0).mpr (by simpa using P.start)⟩
  obtain ⟨m,hm,h⟩ := exists_max_image S (fun j : ℕ => P.gain j) h0
  let T := S.filter fun j : ℕ => P.gain j = P.gain m
  have ht : T.Nonempty := ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  let n := T.min' ht
  obtain ⟨hn,he⟩ := mem_filter.mp (T.min'_mem ht)
  have hx : P.In n := (hs _).mp hn
  refine ⟨n,hx,fun j hj => (h j ((hs _).mpr hj)).trans_eq he.symm,?_⟩
  intro j hj
  have hj' := (hs j).mpr ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hj.le).trans hx.2⟩
  rw [show P.gain n = P.gain m from he]
  exact lt_of_le_of_ne (h j hj') fun he' => hj.not_ge
    (T.min'_le j (mem_filter.mpr ⟨hj',he'⟩))

theorem cutoff_bound (ht : P.f < P.t) (hx : P.In n)
    (h : ∀ j : ℕ, P.In j → P.gain j ≤ P.gain n) :
    n ≤ min (⌊P.cutoff⌋₊+1) ⌊P.X⌋₊ := by
  refine le_min ?_ (Nat.le_floor hx.2)
  by_contra! hh
  let j := ⌊P.cutoff⌋₊+1
  have hj : (j : ℝ) < n := Nat.cast_lt.mpr hh
  have hu : P.In j := ⟨Nat.cast_nonneg _,hj.le.trans hx.2⟩
  have he : P.cutoff ≤ j := ((Nat.floor_lt (P.cutoff_pos ht).le).mp (Nat.lt_succ_self _)).le
  have hb := h j hu
  rw [P.post ht hu ((P.cut_iff' ht).mpr he),
    P.post ht hx ((P.cut_iff' ht).mpr (he.trans hj.le))] at hb
  exact (P.b_fall ht hu hx hj).not_ge hb

theorem thin (ht : P.t ≤ P.f) (x : ℝ) : P.gain x = P.A x := by rw [P.eval,ite_eq_left ht]

theorem left_center (ht : P.t ≤ P.f) (H : P.Smallest n) :
    (n : ℝ)-1 < P.center := by
  rcases eq_zero_or_pos n with hn|hn
  · rw [hn,Nat.cast_zero]; linarith only [P.center_mem.1]
  have he : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
  have hh : ((n-1 : ℕ) : ℝ) < n := Nat.cast_lt.mpr (by omega)
  have hx : P.In (n-1 : ℕ) := ⟨Nat.cast_nonneg _,hh.le.trans H.inside.2⟩
  have hp := H.prior (n-1) (by omega)
  rw [P.thin ht,P.thin ht] at hp
  rw [← he]
  exact lt_of_not_ge fun h => (P.fall hx H.inside hh h).not_ge hp.le

theorem right_center (ht : P.t ≤ P.f) (H : P.Smallest n) :
    P.center < (n : ℝ)+1 := by
  by_contra! hh
  have hj : P.In (n+1 : ℕ) := ⟨Nat.cast_nonneg _,by
    rw [Nat.cast_add,Nat.cast_one]; exact hh.trans P.center_mem.2⟩
  have hp := H.best _ hj
  rw [P.thin ht,P.thin ht,Nat.cast_add,Nat.cast_one] at hp
  rw [Nat.cast_add,Nat.cast_one] at hj
  exact (P.rise H.inside hj (by linarith) hh).not_ge hp

theorem bracket (ht : P.t ≤ P.f) (H : P.Smallest n) :
    n = ⌊P.center⌋₊ ∨ n = ⌈P.center⌉₊ := by
  have hl := (Nat.floor_lt P.center_mem.1).mpr (show P.center < ((n+1 : ℕ) : ℝ) by
    rw [Nat.cast_add,Nat.cast_one]; exact P.right_center ht H)
  have hr : n ≤ ⌈P.center⌉₊ := by
    by_contra! h
    have h' : ((⌈P.center⌉₊+1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr h
    rw [Nat.cast_add,Nat.cast_one] at h'
    linarith only [P.left_center ht H,h',Nat.le_ceil P.center]
  have := Nat.ceil_le_floor_add_one P.center
  omega

theorem after {x : ℝ} (h : P.center ≤ x) : 0 < P.step x (x+1) := by
  have hx := P.center_mem.1.trans h
  have he := (P.center_le hx).mp h
  unfold step at he ⊢
  linarith only [he,P.rp,mul_nonneg P.kp.le hx]

theorem next_step (hL : P.X = L) (ht : P.t ≤ P.f) (H : P.Smallest n) :
    0 ≤ P.step n (n+1) ∧
      (P.step n (n+1) = 0 ↔ P.In (n+1 : ℕ) ∧ P.gain (n+1 : ℕ) = P.gain n) := by
  by_cases h : P.In (n+1 : ℕ)
  · have hp := H.best _ h
    simp only [Nat.cast_add,Nat.cast_one,P.thin ht] at h hp ⊢
    have hh := (P.a_le H.inside h (by linarith)).mp hp
    exact ⟨hh,⟨fun he => ⟨h,hp.antisymm (le_of_not_gt fun hl =>
      he.not_gt ((P.a_lt H.inside h (by linarith)).mp hl))⟩,fun he =>
      le_antisymm (le_of_not_gt fun he' => he.2.not_lt
        ((P.a_lt H.inside h (by linarith)).mpr he')) hh⟩⟩
  have hn : P.X ≤ n := by
    rw [Nat.cast_add,Nat.cast_one] at h
    by_contra! hn
    have hx : (n : ℝ)+1 ≤ P.X := by
      rw [hL] at hn ⊢
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hn)
    exact h ⟨by positivity,hx⟩
  have hp := P.after (P.center_mem.2.trans hn)
  exact ⟨hp.le,iff_of_false hp.ne' (fun e => h e.1)⟩

theorem threshold (hL : P.X = L) (ht : P.t ≤ P.f) (H : P.Smallest n)
    (hj : 1 ≤ j) :
    j ≤ n ↔ P.k*j*(j-1 : ℝ)+(2*j-1+P.q)*P.r < P.m*P.t := by
  have hcast : ((j-1 : ℕ) : ℝ) = (j : ℝ)-1 := by rw [Nat.cast_sub hj,Nat.cast_one]
  have he : P.k*j*(j-1 : ℝ)+(2*j-1+P.q)*P.r-P.m*P.t =
      P.step (j-1 : ℕ) j := by rw [hcast,step]; ring
  rw [← sub_neg,he]
  have hj' : ((j-1 : ℕ) : ℝ) < j := Nat.cast_lt.mpr (by omega)
  constructor
  · intro hh
    have hn := H.inside
    have hi : P.In j := ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hh).trans hn.2⟩
    have hi' : P.In (j-1 : ℕ) := ⟨Nat.cast_nonneg _,hj'.le.trans hi.2⟩
    rw [← not_le,← P.a_le hi' hi hj',not_le]
    rcases hh.eq_or_lt with rfl|h
    · simpa only [P.thin ht] using H.prior (j-1) (by omega)
    have hh' : ((j+1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr h
    rw [Nat.cast_add,Nat.cast_one] at hh'
    exact P.rise hi' hi hj' (by linarith only [hh',P.left_center ht H])
  · intro h
    by_contra! hh
    rcases show j = n+1 ∨ n+1 < j by omega with e|e
    · rw [e,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
      exact h.not_ge (P.next_step hL ht H).1
    have hh' : ((n+1 : ℕ) : ℝ) ≤ ↑(j-1 : ℕ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_add,Nat.cast_one] at hh'
    have hpos := P.after ((P.right_center ht H).le.trans hh')
    rw [hcast,sub_add_cancel,← hcast] at hpos
    exact h.not_ge hpos.le

theorem zero_iff (hL : P.X = L) (ht : P.t ≤ P.f) (H : P.Smallest n) :
    n = 0 ↔ P.m*P.t ≤ (P.q+1)*P.r := by
  rw [show n = 0 ↔ ¬1 ≤ n by omega,P.threshold hL ht H (j := 1) le_rfl,not_lt,Nat.cast_one]
  ring_nf

theorem ties (hL : P.X = L) (ht : P.t ≤ P.f) (H : P.Smallest n) :
    (P.In j ∧ P.gain j = P.gain n) ↔
      j = n ∨ (j = n+1 ∧ P.k*(n+1)*(n : ℝ)+(2*(n : ℝ)+1+P.q)*P.r = P.m*P.t) := by
  have hh : P.step n (n+1) = 0 ↔
      P.k*(n+1)*(n : ℝ)+(2*(n : ℝ)+1+P.q)*P.r = P.m*P.t := by
    unfold step; constructor <;> intro h <;> linarith only [h]
  rw [← hh,(P.next_step hL ht H).2]
  constructor
  · rintro ⟨hj,h⟩
    rcases lt_trichotomy j n with h'|h'|h'
    · exact False.elim (h.not_lt (H.prior j h'))
    · exact Or.inl h'
    right
    rcases (show n+1 ≤ j from h').eq_or_lt with e|e
    · subst j; exact ⟨rfl,hj,h⟩
    have hi : ((n+1 : ℕ) : ℝ) < j := Nat.cast_lt.mpr e
    have hi' : P.In (n+1 : ℕ) := ⟨Nat.cast_nonneg _,hi.le.trans hj.2⟩
    have hl := P.peak H.inside hi' hj (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hi (H.best _ hi')
    exact False.elim (h.not_lt (hl.trans_le (H.best _ hi')))
  rintro (rfl|⟨rfl,h⟩)
  · exact ⟨H.inside,rfl⟩
  exact h

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

/-! Link the real functions and their discrete minimizer to every
matching of the split row. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {r k f q t : ℕ} {C : Finset J}

def Improves (J : Type) [Fintype J] [DecidableEq J] (r k f : ℕ) :=
  ∃ u : J → ℕ, (∀ i, u i ≤ k) ∧
    rLP r f (fun _ => k) u < rLP r f (fun _ : J => k) (fun _ => k)

theorem keep_all (J : Type) [Fintype J] [DecidableEq J] (k : ℕ) :
    keep (univ : Finset J) k = fun _ => k := by ext; simp [keep]

theorem small (hr : 0 < r) (hf : 0 < f) (hk : f < k)
    (he : r = q*k+t) (ht : t < k)
    (h : r ≤ k ∨ t = 0 ∨ Fintype.card J ≤ q+1) : ¬ Improves J r k f := by
  have h' : q = 0 ∨ t = 0 ∨ Fintype.card J ≤ q+1 := by
    by_cases hh : q = 0
    · exact Or.inl hh
    have hh' := Nat.mul_le_mul_right k (show 1 ≤ q by omega)
    omega
  rintro ⟨u,hu,hlt⟩
  obtain ⟨C,hC⟩ := whole_minimum J hr hf hk.le
  have hp := (first_minimal C hr hf hk he ht h').trans (hC u hu)
  rw [keep_all] at hp
  exact hlt.not_ge hp

structure Case (J : Type) [Fintype J] (r k f q t : ℕ) : Prop where
  he : r = q*k+t
  hf : 0 < f
  hk : f < k
  hq : 1 ≤ q
  ht : 0 < t
  htk : t < k
  hm : q+2 ≤ Fintype.card J

namespace Case
variable (H : Case J r k f q t)

omit [DecidableEq J] in
def curve : Regime :=
  ⟨k,f,q,t,Fintype.card J,by exact_mod_cast H.hq,Nat.cast_pos.mpr H.ht,
    Nat.cast_lt.mpr H.htk,Nat.cast_pos.mpr H.hf,Nat.cast_lt.mpr H.hk,by exact_mod_cast H.hm⟩

omit [DecidableEq J] in
theorem red : H.curve.r = r := by
  change (q : ℝ)*k+t = r
  exact_mod_cast H.he.symm

omit [DecidableEq J] in
theorem upper : H.curve.X = ↑(Fintype.card J-q-1 : ℕ) := by
  have := H.hm
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rfl

omit [DecidableEq J] in
theorem range_iff {n : ℕ} : H.curve.In n ↔ n ≤ Fintype.card J-q-1 := by
  rw [Regime.In,Set.mem_Icc,H.upper,Nat.cast_le,and_iff_right (Nat.cast_nonneg _)]

omit [DecidableEq J] in
theorem inside (hc : q+1 ≤ C.card) : H.curve.In (Fintype.card J-C.card : ℕ) := by
  rw [H.range_iff]; omega

omit [DecidableEq J] in
theorem choose {n : ℕ} (hn : H.curve.In n) :
    ∃ T : Finset J, q+1 ≤ T.card ∧ Fintype.card J-T.card = n := by
  have := H.range_iff.mp hn
  have := H.hm
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := Fintype.card J-n)
    (by rw [card_univ]; omega)
  exact ⟨T,by omega,by omega⟩

theorem eval (hc : q+1 ≤ C.card) :
    rLP r f (fun _ => k) (keep C k) =
      (Fintype.card J : ℝ)*k+r-H.curve.gain (Fintype.card J-C.card : ℕ) := by
  rw [split_formula H.hf H.hk H.he H.ht H.htk hc H.hq,Regime.gain,H.red,
    Nat.cast_sub (card_le_univ C)]
  change _ = _ - splitGain r k f q t ((Fintype.card J : ℝ)-((Fintype.card J : ℝ)-C.card)) _
  rw [sub_sub_cancel]

theorem stable :
    rLP r f (fun _ : J => k) (fun _ => k) = (Fintype.card J : ℝ)*k+r-H.curve.gain 0 := by
  simpa only [keep_all,card_univ,tsub_self,Nat.cast_zero] using
    H.eval (C := univ) (by rw [card_univ]; have := H.hm; omega)

theorem exact_optimum {n : ℕ} (hn : H.curve.Smallest n) :
    ∃ T : Finset J, Fintype.card J-T.card = n ∧
      rLP r f (fun _ => k) (keep T k) = (Fintype.card J : ℝ)*k+r-H.curve.gain n ∧
      ∀ u : J → ℕ, (∀ j, u j ≤ k) →
        rLP r f (fun _ => k) (keep T k) ≤ rLP r f (fun _ => k) u := by
  obtain ⟨T,hT,he⟩ := H.choose hn.inside
  have hE := H.eval hT
  rw [he] at hE
  refine ⟨T,he,hE,?_⟩
  intro u hu
  have hr : 0 < r := by have := H.ht; have := H.he; omega
  obtain ⟨C,hC⟩ := whole_minimum J hr H.hf H.hk.le
  apply le_trans _ (hC u hu)
  rcases le_or_gt C.card q with h|h
  · exact (beats_tail hr H.he H.hk hT).le.trans
      (tail_order C hr H.hk.le (by have := H.he; omega) h)
  rw [hE,H.eval h]
  exact sub_le_sub_left (hn.best _ (H.inside h)) _

theorem improves : Improves J r k f ↔ H.curve.gain 0 < H.curve.gain 1 := by
  constructor
  · rintro ⟨u,hu,hlt⟩
    obtain ⟨n,hn⟩ := H.curve.smallest
    obtain ⟨T,_,he,hm⟩ := H.exact_optimum hn
    have h := (hm u hu).trans_lt hlt
    rw [H.stable,he,sub_lt_sub_iff_left] at h
    apply H.curve.first_test.mp
    refine ⟨n,hn.inside,?_,h⟩
    have hh : n ≠ 0 := by intro e; rw [e,Nat.cast_zero] at h; exact h.false
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
  intro hg
  obtain ⟨T,hT,he⟩ := H.choose (n := 1) (by simpa using H.curve.one)
  refine ⟨keep T k,fun i => by unfold keep; split <;> simp,?_⟩
  rw [H.stable,H.eval hT,he,Nat.cast_one]
  exact sub_lt_sub_left hg _

end Case
end InfoTheory.PaperProofs.MdsConvertibleCodes.Split

/-! The first possible stripe count and the explicit packet count 107. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split
open Finset

theorem minimum_five {J : Type} [Fintype J] [DecidableEq J] {r k f : ℕ}
    (hr : 0 < r) (hf : 0 < f) (hk : f < k) (h : Improves J r k f) :
    5 ≤ Fintype.card J := by
  let q := r/k
  let t := r%k
  have he : r = q*k+t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have ht : t < k := Nat.mod_lt _ (hf.trans hk)
  have hn : ¬(r ≤ k ∨ t = 0 ∨ Fintype.card J ≤ q+1) :=
    fun hc => small hr hf hk he ht hc h
  have hq : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have H : Case J r k f q t := ⟨he,hf,hk,hq,by omega,ht,by omega⟩
  have hh : (4 : ℝ) < Fintype.card J := H.curve.five (H.improves.mp h)
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem five_witness (C : Finset (Fin 5)) (hc : C.card = 4) :
    rLP 7 3 (fun _ : Fin 5 => 4) (fun _ => 4) = 1200/67 ∧
    rLP 7 3 (fun _ => 4) (keep C 4) = 1916/107 ∧ Improves (Fin 5) 7 4 3 ∧
    ∀ (K : Type) [Field K] [Fintype K], threshold 3 4 7 4 (keep C 4) < Fintype.card K →
      ∃ x : K, Good K 3 4 x ∧ ∃ R H, Realized x 7 3 4 107 7 (keep C 4) (fun _ => 56) R H := by
  have hh (T : Finset (Fin 5)) (ht : 4 ≤ T.card) := split_formula (r := 7) (f := 3) (k := 4)
    (q := 1) (t := 3) (C := T) (by decide) (by decide) rfl (by decide) (by decide)
    (by omega) (by decide)
  have hs := hh univ (by simp)
  rw [keep_all] at hs
  have hu := hh C hc.ge
  rw [hc] at hu
  norm_num [splitGain] at hs hu
  refine ⟨hs,hu,⟨keep C 4,fun i => by unfold keep; split <;> simp,?_⟩,?_⟩
  · rw [hu,hs]; norm_num
  intro K _ _ hq
  have hp := keep_feasible (r := 7) (f := 3) (k := 4) (q := 1) (t := 3) (C := C)
    (d := 7/107) (x := 56/107) (by decide) rfl (by norm_num) (by norm_num)
    (by norm_num [threeCuts,hc])
  refine (realize_point K hp (fun _ => le_rfl) (a := 107) (z := 7) (y := fun _ => 56)
    (D := 4) (by norm_num [keep_retired,hc]) (by norm_num) (by intro; norm_num) hq).2.2

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split
