module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dispersion
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}
namespace HSPM

variable [Fintype α] {g : α → Bits k}

/-- A law implementing a uniform message for a given deterministic decoder. -/
structure Channel (g : α → Bits k) (A : α → ℝ) : Prop where
  pos : ∀ x, 0 ≤ A x
  norm : ∑ x, A x = 1
  decode : ∀ u, (∑ x, if g x = u then A x else 0) = 1/(2:ℝ)^k

theorem Channel.decodes {A : α → ℝ} (h : Channel g A) : Decodes A k := ⟨g,h.decode⟩

def mix (A F : α → ℝ) (f : ℝ) (x : α) := (1-f)*A x+f*F x

theorem Channel.mix {A F : α → ℝ} (ha : Channel g A) (hb : Channel g F)
    {f : ℝ} (hf : f ∈ Set.Icc (0:ℝ) 1) : Channel g (mix A F f) := by
  have h₀ := sub_nonneg.mpr hf.2
  have h₁ := hf.1
  refine ⟨fun x => add_nonneg (mul_nonneg h₀ (ha.pos x)) (mul_nonneg h₁ (hb.pos x)),?_,?_⟩
  · simp only [HSPM.mix,sum_add_distrib,←mul_sum,ha.norm,hb.norm]
    ring
  intro u
  have he (x) : (if g x=u then HSPM.mix A F f x else 0) =
      (1-f)*(if g x=u then A x else 0)+f*(if g x=u then F x else 0) := by
    split <;> simp [HSPM.mix]
  simp only [he,sum_add_distrib,←mul_sum,ha.decode,hb.decode]
  ring

theorem kl_cap {P A : α → ℝ} {U : ℝ} (hp : ∀ x, 0 < P x)
    (ha : Channel g A) (hU : ∀ x, A x ≤ U*P x) : kl A P ≤ logb 2 U := by
  have h (x) : A x*logb 2 (A x/P x) ≤ A x*logb 2 U := by
    rcases (ha.pos x).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ h.le
    exact logb_le_logb_of_le (by norm_num) (div_pos h (hp x)) ((div_le_iff₀ (hp x)).mpr (hU x))
  apply le_trans (sum_le_sum (fun x _ => h x))
  rw [←sum_mul,ha.norm,one_mul]

theorem convex_step {a b p f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (hf : f ∈ Set.Icc (0:ℝ) 1) :
    ((1-f)*a+f*b)*logb 2 (((1-f)*a+f*b)/p) ≤
    (1-f)*(a*logb 2 (a/p))+f*(b*logb 2 (b/p)) := by
  have h := convexOn_mul_log.2 (show a/p ∈ Set.Ici (0:ℝ) from div_nonneg ha hp.le)
    (show b/p ∈ Set.Ici (0:ℝ) from div_nonneg hb hp.le)
    (sub_nonneg.mpr hf.2) hf.1 (by ring)
  simp only [smul_eq_mul,← mul_div_assoc,← add_div] at h
  unfold logb
  have hl : 0 < log 2 := log_pos (by norm_num)
  convert mul_le_mul_of_nonneg_right h (div_nonneg hp.le hl.le) using 1 <;> field_simp

theorem mix_bound {P A F : α → ℝ} {f U V : ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (ha : Channel g A) (hb : Channel g F) (hf : f ∈ Set.Icc (0:ℝ) 1)
    (hu : 1 ≤ U) (hU : ∀ x, A x ≤ U*P x) (hV : ∀ x, F x ≤ V*P x) :
    Channel g (mix A F f) ∧ kl (mix A F f) P ≤ (1-f)*logb 2 U+f*logb 2 V ∧
    tv (mix A F f) P ≤ 1-(1-f)/U := by
  have h := ha.mix hb hf
  have hf₁ := hf.1
  have hf₂ := sub_nonneg.mpr hf.2
  refine ⟨h,?_,?_⟩
  · have hs' := sum_le_sum (s := univ) (fun i _ => convex_step (ha.pos i) (hb.pos i) (hp i) hf)
    rw [sum_add_distrib,←mul_sum,←mul_sum] at hs'
    exact hs'.trans (add_le_add (mul_le_mul_of_nonneg_left (kl_cap hp ha hU) hf₂)
      (mul_le_mul_of_nonneg_left (kl_cap hp hb hV) hf₁))
  have he (x) : |mix A F f x-P x| ≤ mix A F f x+P x-2*((1-f)/U*A x) := by
    have hh : (1-f)/U*A x ≤ P x := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (P x)]
      exact (mul_le_of_le_one_left (ha.pos x) (by linarith)).trans (hU x)
    have h₀ : (1-f)/U*A x ≤ mix A F f x := by
      unfold mix
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hf₁ (hb.pos x)))
      exact mul_le_mul_of_nonneg_right (div_le_self hf₂ hu) (ha.pos x)
    rw [abs_le]
    constructor <;> linarith
  have h' := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hs,ha.norm,h.norm] at h'
  unfold tv
  linarith

def accepted (G : Finset β) (Q : β → ℝ) (R : β → α → ℝ) (x : α) :=
  (∑ i ∈ G, Q i*R i x)/(∑ i ∈ G, Q i)

theorem accepted_channel {G : Finset β} {Q : β → ℝ} {R : β → α → ℝ}
    (hq : ∀ i ∈ G, 0 ≤ Q i) (ht : 0 < ∑ i ∈ G, Q i)
    (h : ∀ i ∈ G, Channel g (R i)) : Channel g (accepted G Q R) := by
  constructor
  · exact fun x => div_nonneg (sum_nonneg (fun i hi =>
      mul_nonneg (hq i hi) ((h i hi).pos _))) ht.le
  · unfold accepted; rw [←sum_div,sum_comm]
    simp only [←mul_sum]
    rw [sum_congr rfl (g := fun i => Q i)
      (fun i hi => by rw [(h i hi).norm,mul_one]),div_self ht.ne']
  intro u
  have he (x) : (if g x = u then accepted G Q R x else 0) =
      (∑ i ∈ G, Q i*(if g x=u then R i x else 0))/(∑ i ∈ G, Q i) := by
    split <;> simp_all only [accepted,mul_zero,sum_const_zero,zero_div]
  simp_rw [he]
  rw [← sum_div,sum_comm]
  simp only [←mul_sum]
  rw [sum_congr rfl (g := fun i => Q i*(1/(2:ℝ)^k))
    (fun i hi => by rw [(h i hi).decode]),← sum_mul]
  field_simp

end HSPM
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}
namespace HSPM
variable [Fintype α]

def draw (G : Finset β) (Q : β → ℝ) (R : β → α → ℝ) (i : β) : ℕ → α → ℝ
  | 0 => R i
  | t+1 => fun x => (∑ j ∈ G, Q j*R j x)+(1-∑ j ∈ G, Q j)*draw G Q R i t x

omit [Fintype α] in
theorem draw_eq {G : Finset β} {Q : β → ℝ} (R : β → α → ℝ) (i : β) (t : ℕ)
    (hq : 0 < ∑ j ∈ G, Q j) :
    draw G Q R i t = mix (accepted G Q R) (R i) ((1-∑ j ∈ G, Q j)^t) := by
  induction t with
  | zero => ext x;simp [draw,mix]
  | succ t ih =>
    ext x
    rw [draw,ih]
    unfold mix accepted
    field_simp
    ring

theorem draw_spec {G : Finset β} {Q B : β → ℝ} {R : β → α → ℝ}
    {P : α → ℝ} {g : α → Bits k} {u : α → β} {L C : ℝ} {i : β} (t : ℕ)
    (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1) (hi : i ∈ G)
    (hB : ∀ j ∈ G, 0 < B j) (hB' : ∑ j ∈ G, B j ≤ 1)
    (hq : ∀ j ∈ G, 0 ≤ Q j) (hq' : ∑ j ∈ G, Q j ≤ 1)
    (hL : 1 ≤ L) (h₁ : ∀ j ∈ G, Q j ≤ L * B j) (h₂ : ∀ j ∈ G, B j ≤ L * Q j)
    (hC : 1 ≤ C) (hc : ∀ j ∈ G, ∀ x, B j*R j x ≤ C*P x)
    (hu : ∀ j ∈ G, ∀ x, j ≠ u x → R j x = 0) (hr : ∀ j ∈ G, Channel g (R j)) :
    Channel g (draw G Q R i t) ∧
    kl (draw G Q R i t) P ≤ logb 2 (C*L^2/(∑ j ∈ G, B j))+
      (1-∑ j ∈ G, Q j)^t*logb 2 (C/B i) ∧
    tv (draw G Q R i t) P ≤ 1-(1-(1-∑ j ∈ G, Q j)^t)/(C*L^2/(∑ j ∈ G, B j)) := by
  classical
  let S := ∑ j ∈ G, B j
  let T := ∑ j ∈ G, Q j
  have hs₀ : 0 < S := sum_pos hB ⟨i,hi⟩
  have ht : S ≤ L*T := by unfold S T;rw [mul_sum];exact sum_le_sum h₂
  have ht₀ : 0 < T := pos_of_mul_pos_right (hs₀.trans_le ht) (by positivity)
  have hU : 1 ≤ C*L^2/S := by
    rw [le_div_iff₀ hs₀,one_mul]
    exact hB'.trans (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL))
  have hf : (1-T)^t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hq') _,pow_le_one₀ (sub_nonneg.mpr hq') (by linarith)⟩
  have ha := accepted_channel hq ht₀ hr
  have hA (x : α) : accepted G Q R x ≤ C*L^2/S*P x := by
    have hX : ∑ j ∈ G, Q j*R j x ≤ L*(C*P x) := by
      by_cases he : u x ∈ G
      · rw [sum_eq_single_of_mem _ he]
        · apply le_trans (mul_le_mul_of_nonneg_right (h₁ _ he) ((hr _ he).pos _))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hc _ he _) (by positivity)
        intro j hj hne
        rw [hu j hj x hne,mul_zero]
      rw [sum_eq_zero (fun j hj => by rw [hu j hj x (by grind),mul_zero])]
      have := hp x
      positivity
    unfold accepted
    rw [div_le_iff₀ ht₀,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs₀]
    apply le_trans (mul_le_mul_of_nonneg_right hX hs₀.le)
    apply le_trans (mul_le_mul_of_nonneg_left ht
      (by have := hp x;positivity : 0 ≤ L*(C*P x)))
    exact le_of_eq (by ring)
  have hF (x : α) : R i x ≤ C/B i*P x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hB i hi),mul_comm]
    exact hc _ hi x
  rw [draw_eq R i t ht₀]
  obtain ⟨h₀,h₃,h₄⟩ := mix_bound hp hs ha (hr _ hi) hf hU hA hF
  refine ⟨h₀,h₃.trans (add_le_add_left ?_ _),h₄⟩
  exact mul_le_of_le_one_left (logb_nonneg (by norm_num) hU) (by linarith [hf.1])

end HSPM
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}
namespace HSPM
open scoped Classical

/-- High part from d random bits reduced modulo m. The low bits consist
of r independent bits followed by the k message bits. -/
structure Pack (α : Type*) (k : ℕ) where
  m : ℕ
  r : ℕ
  d : ℕ
  hm : 0 < m
  word : Fin m × Bits r × Bits k → α
  inj : Function.Injective word

namespace Pack
variable (s : Pack α k)

abbrev Index := Fin s.m × Bits s.r × Bits k
def size : ℕ := s.m*2^s.r*2^k
def hi (z : ℕ) : Fin s.m := ⟨z%s.m,Nat.mod_lt _ s.hm⟩
def freq (i : Fin s.m) := ((range (2^s.d)).filter (fun z => s.hi z=i)).card
def wt (j : s.Index) : ℝ := s.freq j.1/((2:ℝ)^s.d*2^s.r*2^k)
def emit (x : α) := ∑ j : s.Index, if s.word j=x then s.wt j else 0

def decoder (x : α) : Bits k :=
  if h : ∃ j, s.word j=x then h.choose.2.2 else fun _ => false

theorem decoder_word (j : s.Index) : s.decoder (s.word j) = j.2.2 := by
  have h : ∃ i, s.word i=s.word j := ⟨j,rfl⟩
  rw [decoder,dite_eq_left h,s.inj h.choose_spec]

theorem freq_sum : ∑ i, s.freq i = 2^s.d :=
  (card_eq_sum_card_fiberwise (f := s.hi) (s := range (2^s.d)) (t := univ)
    (fun _ _ => mem_univ _)).symm.trans (card_range _)

theorem freq_le (i : Fin s.m) : s.freq i ≤ 2^s.d/s.m+1 := by
  let S := (range (2^s.d)).filter (fun z => s.hi z=i)
  have h : Set.InjOn (fun z => z/s.m) (S : Set ℕ) := by
    intro x hx y hy h
    have he : x%s.m = y%s.m := congrArg Fin.val
      (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
    change x/s.m=y/s.m at h
    have hh := Nat.mod_add_div x s.m
    rw [he,h] at hh
    exact hh.symm.trans (Nat.mod_add_div y s.m)
  have ht : S.image (fun z => z/s.m) ⊆ range (2^s.d/s.m+1) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
  change S.card ≤ _;simpa only [card_image_of_injOn h,card_range] using card_le_card ht

theorem weight_sum (f : Bits k → ℝ) :
    ∑ j : s.Index, s.wt j*f j.2.2 = avg f := by
  simp only [Index,Fintype.sum_prod_type,wt,← mul_sum,sum_const,nsmul_eq_mul,
    Bits,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [← sum_mul,← sum_div,← Nat.cast_sum,s.freq_sum]
  push_cast
  unfold avg
  field_simp

variable [Fintype α]

theorem push (f : α → ℝ) :
    (∑ x, s.emit x*f x) = ∑ j : s.Index, s.wt j*f (s.word j) := by
  unfold emit
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem emit_channel : Channel s.decoder s.emit := by
  constructor
  · intro x
    exact sum_nonneg fun j _ => by split;unfold wt;positivity;exact le_rfl
  · have h := s.push (fun _ => 1)
    rw [s.weight_sum (fun _ => 1)] at h
    simpa [avg,Bits] using h
  intro u
  have h := s.push (fun x => if s.decoder x=u then 1 else 0)
  simp_rw [s.decoder_word] at h
  rw [s.weight_sum (fun v => if v=u then 1 else 0)] at h
  simpa [avg] using h

omit [Fintype α] in
theorem emit_word (j : s.Index) : s.emit (s.word j) = s.wt j := by
  unfold emit
  simp [s.inj.eq_iff]

omit [Fintype α] in
theorem emit_support {x : α} (h : s.emit x ≠ 0) : ∃ j, s.word j=x := by
  by_contra! hn
  exact h (sum_eq_zero fun j _ => by simp [hn j])

omit [Fintype α] in
theorem emit_cap (x : α) : s.emit x*s.size ≤ 1+(s.m:ℝ)/2^s.d := by
  by_cases h : s.emit x=0
  · rw [h,zero_mul];positivity
  obtain ⟨j,rfl⟩ := s.emit_support h
  have hh : s.freq j.1*s.m ≤ 2^s.d+s.m := by
    apply le_trans (Nat.mul_le_mul_right _ (s.freq_le _))
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have he : (s.freq j.1:ℝ)*s.m ≤ (2:ℝ)^s.d+s.m := by exact_mod_cast hh
  rw [s.emit_word,wt,size]
  push_cast
  field_simp
  linarith

theorem emit_decoder {g : α → Bits k} (hg : ∀ j, g (s.word j)=j.2.2) : Channel g s.emit := by
  refine ⟨s.emit_channel.pos,s.emit_channel.norm,fun u => ?_⟩
  rw [← s.emit_channel.decode u]
  apply sum_congr rfl
  intro x _
  by_cases h : s.emit x=0
  · simp [h]
  obtain ⟨j,rfl⟩ := s.emit_support h
  rw [hg,s.decoder_word]

end Pack
end HSPM
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}
namespace HSPM
open scoped Classical

variable [Fintype α]

def bucket (u : α → β) (P : α → ℝ) (i : β) := ∑ x ∈ univ.filter (u · = i), P x

theorem bucket_mass (u : α → β) (P : α → ℝ) (G : Finset β) :
    ∑ i ∈ G, bucket u P i = ∑ x ∈ univ.filter (u · ∈ G), P x :=
  sum_fiberwise_eq_sum_filter _ _ _ _

theorem bucket_le (u : α → β) {P : α → ℝ} (h : ∀ x, 0 ≤ P x)
    (hs : ∑ x, P x = 1) (G : Finset β) : ∑ i ∈ G, bucket u P i ≤ 1 := by
  rw [bucket_mass,←hs]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => h _)

theorem ratio_bucket (u : α → β) {P Q : α → ℝ} {L : ℝ} (h : ∀ x, Q x ≤ L*P x)
    (i : β) : bucket u Q i ≤ L*bucket u P i := by
  rw [bucket,bucket,mul_sum]
  exact sum_le_sum (fun x _ => h _)

theorem histogram {G : Finset β} {Q P : α → ℝ} {u : α → β} {L H η : ℝ} {i : β} (t : ℕ)
    (s : β → Pack α k)
    (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hq' : ∑ x, Q x = 1) (hi : i ∈ G)
    (hL : 1 ≤ L) (h₁ : ∀ x, Q x ≤ L * P x) (h₂ : ∀ x, P x ≤ L * Q x)
    (hH : 1 ≤ H) (hc : ∀ j ∈ G, ∀ z, bucket u P j ≤ H*(s j).size*P ((s j).word z))
    (hu : ∀ j ∈ G, ∀ z, u ((s j).word z) = j)
    (hη : 0 ≤ η) (hd : ∀ j ∈ G, ((s j).m:ℝ)/2^(s j).d ≤ η) :
    let R := draw G (bucket u Q) (fun j => (s j).emit) i t
    let C := H*(1+η)
    let U := C*L^2/(∑ j ∈ G, bucket u P j)
    let f := (1-∑ j ∈ G, bucket u Q j)^t
    Decodes R k ∧ (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
      kl R P ≤ logb 2 U+f*logb 2 (C/bucket u P i) ∧ tv R P ≤ 1-(1-f)/U := by
  let g : α → Bits k := fun x => (s (u x)).decoder x
  have hh (j) (hj : j ∈ G) : Channel g (s j).emit :=
    (s j).emit_decoder (fun z => by unfold g;rw [hu j hj,(s j).decoder_word])
  have h₀ (j) (hj : j ∈ G) : 0 < bucket u P j := by
    let z : (s j).Index := (⟨0,(s j).hm⟩,fun _ => false,fun _ => false)
    exact sum_pos (fun x _ => hp _) ⟨(s j).word z,mem_filter.mpr ⟨mem_univ _,hu j hj z⟩⟩
  have h₃ (j) (hj : j ∈ G) (x : α) (h : j ≠ u x) : (s j).emit x=0 := by
    by_contra he
    obtain ⟨z,rfl⟩ := (s j).emit_support he
    exact h (hu j hj z).symm
  have h₄ (j) (hj : j ∈ G) (x : α) :
      bucket u P j * (s j).emit x ≤ H*(1+η)*P x := by
    have ha := hp x
    by_cases hx : (s j).emit x=0
    · rw [hx,mul_zero];positivity
    obtain ⟨z,rfl⟩ := (s j).emit_support hx
    apply le_trans (mul_le_mul_of_nonneg_right (hc j hj z) ((hh j hj).pos _))
    have he := ((s j).emit_cap ((s j).word z)).trans (add_le_add_right (hd j hj) 1)
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ H*P ((s j).word z) by positivity)]
  obtain ⟨hr,hkl,htv⟩ := draw_spec (u := u) t hp hs hi h₀
    (bucket_le u (fun x => (hp x).le) hs G) (fun _ _ => sum_nonneg (fun x _ => hq _))
    (bucket_le u hq hq' G) hL (fun j _ => ratio_bucket u h₁ j)
    (fun j _ => ratio_bucket u h₂ j) (one_le_mul_of_one_le_of_one_le hH (by linarith :
      1 ≤ 1+η)) h₄ h₃ hh
  exact ⟨hr.decodes,hr.pos,hr.norm,hkl,htv⟩

def fiber (u : α → β) (i : β) := univ.filter (u · = i)

def bad (good : α → Prop) : Finset α := univ.filter (fun x => ¬ good x)

theorem accepted_mass [Fintype β] (u : α → β) (G : Finset β)
    {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (good : α → Prop) {N T : ℝ} (hN : 0 ≤ N)
    (h : ∀ x, good x → u x ∉ G → ((fiber u (u x)).card:ℝ) ≤ N) :
    1 - ∑ i ∈ G, bucket u P i ≤
      (∑ x ∈ bad good, P x) +
      (∑ x ∈ univ.filter (fun x => info P x < T), P x) +
      Fintype.card β * N * (2:ℝ)^(-T) := by
  let small (i : β) := ((univ.filter (u · = i)).card:ℝ) ≤ N
  let S := univ.filter small
  let K := univ.filter (u · ∈ S)
  have hcard : (K.card:ℝ) ≤ Fintype.card β * N := by
    have hh : K.card = ∑ i, (K.filter (u · = i)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [hh,Nat.cast_sum]
    have h₀ (i : β) : ((K.filter (u · = i)).card:ℝ) ≤ N := by
      by_cases hi : small i
      · exact le_trans (by exact_mod_cast card_le_card (show K.filter (u · = i) ⊆
          univ.filter (u · = i) by intro x hx; simp_all [mem_filter])) hi
      have he : K.filter (u · = i) = ∅ := by
        ext x
        simp [K,S]
        intro h he;subst i;exact hi h
      simpa [he] using hN
    simpa using sum_le_sum (s := univ) (fun i _ => h₀ i)
  have hh (x) : P x ≤ (if u x ∈ G then P x else 0)+
      (if ¬good x then P x else 0)+(if info P x < T then P x else 0)+
      (if x ∈ K then (2:ℝ)^(-T) else 0) := by
    have hv := hp x
    by_cases h₀ : u x ∈ G
    · rw [ite_eq_left h₀]
      split_ifs <;> have := (by positivity : (0:ℝ) < 2^(-T)) <;> linarith
    by_cases h₁ : ¬good x
    · rw [ite_eq_left h₁]
      split_ifs <;> have := (by positivity : (0:ℝ) < 2^(-T)) <;> linarith
    have h₂ : x ∈ K := mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      h x (not_not.mp h₁) h₀⟩⟩
    rw [ite_eq_left h₂]
    have ht : (0:ℝ) < 2^(-T) := by positivity
    by_cases h₃ : info P x < T
    · rw [ite_eq_left h₃];split_ifs; linarith
    have h₄ : P x ≤ (2:ℝ)^(-T) := by
      rw [←rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hv]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      unfold info at h₃;linarith
    split_ifs; linarith
  have h₁ := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [sum_add_distrib,←sum_filter,hs] at h₁
  rw [show univ.filter (· ∈ K) = K by ext; simp,sum_const,nsmul_eq_mul] at h₁
  rw [bucket_mass,bad]
  linarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ 2^(-T))]


theorem bounded_mgf {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hy : ∀ x, |Y x| ≤ 1) (hm : ∑ x, P x*Y x = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∑ x, P x * exp (t*Y x) ≤ exp (t^2) := by
  have h (x) : exp (t*Y x) ≤ 1+t*Y x+t^2 := by
    have hh : ‖t*Y x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hy x)).trans ht
    have he := Real.norm_exp_sub_one_sub_id_le hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul] at he
    have hz : |t| * |Y x| ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) (hy x)
    have hv := pow_le_pow_left₀ (by positivity) hz 2
    rw [sq_abs] at hv
    linarith [(abs_le.mp he).2]
  apply le_trans (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le))
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul,hs,mul_left_comm (P _) t,←mul_sum,hm]
  linarith [add_one_le_exp (t^2)]

theorem tail {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hy : ∀ x, |Y x| ≤ 1) (hm : ∑ x, P x*Y x = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) (R : ℝ) :
    ∑ x ∈ univ.filter (fun x => R < total Y n x), joint P n x ≤ exp (n*t^2-t*R) := by
  have he : ∑ x, joint P n x * exp (t*total Y n x) =
      (∑ x, P x * exp (t*Y x))^n := by
    simp only [joint,total,mul_sum,Real.exp_sum,←prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => P x * exp (t*Y x))]
    simp
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul,exp_nat_mul]
  apply le_trans _ ((pow_le_pow_left₀
    (sum_nonneg (fun i _ => mul_nonneg (hp i).le (exp_pos _).le))
    (bounded_mgf hp hs hy hm (by rwa [abs_of_nonneg ht])) n))
  rw [←he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => R < total Y n x) _)
    (fun x _ _ => mul_nonneg (joint_pos hp _ _).le (exp_pos _).le))
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le ht)) (joint_pos hp _ _).le

def counts (x : Fin n → α) (a : α) := (univ.filter (x · = a)).card


def typeOf (x : Fin n → α) (a : α) : Fin (n+1) :=
  ⟨counts x a,Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

theorem coordinate {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (a : α) {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (hd : 4*D ≤ n) :
    ∑ x ∈ univ.filter (fun x => 4*√(n*D) < |(counts x a:ℝ)-n*P a|), joint P n x ≤
      2 * exp (-4*D) := by
  let Y x := (if x=a then 1 else 0)-P a
  have ha := hp a
  have hy (x) : |Y x| ≤ 1 := by
    have h₁ : P a ≤ 1 := by
      rw [←hs];exact single_le_sum (fun i _ => (hp i).le) (mem_univ _)
    unfold Y
    rw [abs_le]
    split <;> constructor <;> linarith
  have hm : ∑ x, P x*Y x = 0 := by
    simp [Y,mul_sub,sum_sub_distrib,←sum_mul,hs]
  let R := 4*√(n*D)
  let t := R/(2*n)
  have hR : R^2 = 16*n*D := by unfold R;rw [mul_pow,sq_sqrt (by positivity)];ring
  have ht : 0 ≤ t := by unfold t R;positivity
  have ht' : t ≤ 1 := by
    rw [show t=R/(2*n) from rfl,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have he : n*t^2-t*R = -4*D := by unfold t;field_simp;linarith
  have h₁ := tail hp hs hy hm ht ht' n R
  have h₂ := tail (Y := fun x => -Y x) hp hs (by simpa using hy)
    (by simp [sum_neg_distrib,hm]) ht ht' n R
  rw [he] at h₁ h₂
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h₃ : total Y n x = (counts x a:ℝ)-n*P a := by
    unfold Y total counts
    simp [sum_sub_distrib]
  have h₄ : total (fun i => -Y i) n x = -total Y n x := sum_neg_distrib _
  have hx := joint_pos hp n x
  rw [h₄,h₃]
  unfold R
  split_ifs <;> first | linarith | exfalso;grind [abs_le]
theorem deviation {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (hd : 4*D ≤ n) :
    ∑ x ∈ bad (fun x => ∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)), joint P n x ≤
      Fintype.card α * (2 * exp (-4*D)) := by
  unfold bad
  conv_rhs => rw [← nsmul_eq_mul,←card_univ,←sum_const (s := (univ : Finset α))]
  apply le_trans _ (sum_le_sum (fun i _ => coordinate hp hs i hD hn hd))
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have h₀ (a : α) : 0 ≤ if 4*√(n*D) < |(counts x a:ℝ)-n*P a| then joint P n x else 0 := by
    split;exact (joint_pos hp _ _).le;exact le_rfl
  split
  next h =>
    push Not at h
    obtain ⟨a,ha⟩ := h
    have h₁ := single_le_sum (s := univ) (fun i _ => h₀ i) (mem_univ a)
    simpa only [ite_eq_left ha] using h₁
  exact sum_nonneg (fun i _ => h₀ i)


set_option maxHeartbeats 800000 in
theorem acceptance {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (hd : 4*D ≤ n)
    (G : Finset (α → Fin (n+1))) {N T : ℝ} (hN : 0 ≤ N)
    (h : ∀ x : Fin n → α, (∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)) →
      typeOf x ∉ G → ((fiber typeOf (typeOf x)).card:ℝ) ≤ N) :
    1 - ∑ i ∈ G, bucket typeOf (joint P n) i ≤
      Fintype.card α * (2 * exp (-4*D)) +
      (∑ x ∈ univ.filter (fun x => total (info P) n x < T), joint P n x) +
      ((n:ℝ)+1)^Fintype.card α * N * (2:ℝ)^(-T) := by
  have h₀ := accepted_mass typeOf G (joint_pos hp n) (joint_sum hs n)
    (fun x => ∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)) (T := T) hN h
  simp only [info_joint hp,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at h₀
  exact h₀.trans (add_le_add_left (add_le_add_left (deviation hp hs hD hn hd) _) _)

theorem product_type (P : α → ℝ) (x : Fin n → α) :
    joint P n x = ∏ a, P a ^ (typeOf x a).val := by
  have h := prod_fiberwise_of_maps_to' (g := x) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) P
  simp only [prod_const] at h
  exact h.symm

theorem bucket_type (P : α → ℝ) (x : Fin n → α) :
    bucket typeOf (joint P n) (typeOf x) =
      (fiber typeOf (typeOf x)).card * joint P n x := by
  unfold bucket
  rw [sum_congr rfl (g := fun _ => joint P n x) (by
    intro y hy
    rw [product_type,product_type,(show typeOf y = typeOf x by simpa using hy)])]
  rw [sum_const,nsmul_eq_mul]
  rfl

omit [Fintype α] in
theorem joint_compare {P Q : α → ℝ} {L : ℝ} (_hL : 1 ≤ L)
    (hq : ∀ x, 0 ≤ Q x) (h : ∀ x, Q x ≤ L*P x) (x : Fin n → α) :
    joint Q n x ≤ L^n*joint P n x := by
  apply le_trans (prod_le_prod₀ (s := univ) (fun i _ => hq (x i)) (fun i _ => h (x i)))
  simp [joint,prod_mul_distrib]

/-- Spectral estimate for the actual acceptance rule. W covers the
coordinate event, m and E record the total mantissa and exponent,
and H accounts for the reciprocal of within-class retention. -/
theorem gate {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (hd : 4*D ≤ n)
    (W : Finset (α → Fin (n+1))) (m E : (α → Fin (n+1)) → ℕ)
    (hw : ∀ x : Fin n → α, (∀ a, |(counts x a:ℝ)-n*P a| ≤ 4*√(n*D)) → typeOf x ∈ W)
    {B : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ j ∈ W, m j ≤ 2^B)
    (hr : ∀ j ∈ W, ((fiber typeOf j).card:ℝ) ≤ H*(m j:ℝ)*2^E j) (z : ℕ) (T : ℝ) :
    1 - ∑ i ∈ W.filter (fun j => z ≤ E j), bucket typeOf (joint P n) i ≤
      Fintype.card α * (2 * exp (-4*D)) +
      (∑ x ∈ univ.filter (fun x => total (info P) n x < T), joint P n x) +
      ((n:ℝ)+1)^Fintype.card α * (H*2^B*2^z) * (2:ℝ)^(-T) := by
  apply acceptance hp hs hD hn hd _ (by positivity)
  intro x hx h
  have ht := hw x hx
  have he : E (typeOf x) < z := lt_of_not_ge (fun hh => h (mem_filter.mpr ⟨ht,hh⟩))
  apply le_trans (hr _ ht)
  gcongr
  · exact_mod_cast hb _ ht
  · norm_num

theorem output {P Q : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (hq : ∀ x, 0 ≤ Q x) (hq' : ∑ x, Q x = 1) {L : ℝ}
    (hL : 1 ≤ L) (h₁ : ∀ x, Q x ≤ L * P x) (h₂ : ∀ x, P x ≤ L * Q x)
    {G : Finset (α → Fin (n+1))} {i : α → Fin (n+1)} (hi : i ∈ G)
    (s : (α → Fin (n+1)) → Pack (Fin n → α) k) {H η : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j ∈ G, ((fiber typeOf j).card:ℝ) ≤ H*(s j).size)
    (hu : ∀ j ∈ G, ∀ z, typeOf ((s j).word z) = j)
    (hη : 0 ≤ η) (hd : ∀ j ∈ G, ((s j).m:ℝ)/2^(s j).d ≤ η) (t : ℕ) :
    let R := draw G (bucket typeOf (joint Q n)) (fun j => (s j).emit) i t
    let C := H*(1+η)
    let U := C*(L^n)^2/(∑ j ∈ G, bucket typeOf (joint P n) j)
    let f := (1-∑ j ∈ G, bucket typeOf (joint Q n) j)^t
    Decodes R k ∧ (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
      kl R (joint P n) ≤ logb 2 U+f*logb 2 (C/bucket typeOf (joint P n) i) ∧
      tv R (joint P n) ≤ 1-(1-f)/U := by
  have hq₀ : ∀ x, 0 ≤ joint Q n x := fun _ => prod_nonneg fun _ _ => hq _
  apply histogram t s (joint_pos hp _) (joint_sum hs _) hq₀ (joint_sum hq' _) hi
    (one_le_pow₀ hL) (joint_compare hL hq h₁) (joint_compare hL (fun _ => (hp _).le) h₂)
    hH _ hu hη hd
  intro j hj z
  have he := bucket_type P ((s j).word z)
  rw [hu j hj] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (hc _ hj) (joint_pos hp _ _).le

end HSPM
end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
