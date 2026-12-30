module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Greedy
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Packing
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Segments
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Uniform choices for all sublinear widths. Parameter computations
use only integer roots, powers and comparisons. -/
open Real Filter
namespace InfoTheory.PaperProofs.SymbolPairFCC
namespace Wide

variable {s x t T : ℕ} {δ ε : ℝ}

def target (s : ℕ) := Nat.sqrt (2*s)/64+1
def fast (s x : ℕ) := roundOrder (target s) x
def exponent (x : ℕ) := (trial x 0).a

def frame (U : Library) (s x : ℕ) : Frame :=
  ⟨4^exponent (x^24),4^(fast s x).a,12^(fast s x).b,
    U.table (exponent (x^24)),U.table (fast s x).a,powerTile twelve 12 (fast s x).b,
    U.ok _ (trial_opt _ _).1,U.ok _ (search_opt _ _).1,twelve_gh.power _⟩

def UniquePlan (U : Library) (A : Packing s x) :=
  s < (x+1)^64 ∧ A.F = frame U s x ∧ A.o = trial (x^30) 0

theorem root (s : ℕ) : ∃ x : ℕ, x^64 ≤ s ∧ s < (x+1)^64 := by
  have hex : ∃ n : ℕ, s < (n+1)^64 :=
    ⟨s,lt_of_lt_of_le (Nat.lt_succ_self _) (le_self_pow₀ (by omega) (by decide))⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  by_cases he : Nat.find hex = 0
  · simp [he]
  have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  rw [Nat.sub_add_cancel (by omega)] at hm
  omega

theorem stretch_root (hx : 128 ≤ x) : (x+1)^64 ≤ 2*x^64 := by
  have h1 : 128*(x+1) ≤ 129*x := by omega
  have h2 := Nat.pow_le_pow_left h1 64
  rw [mul_pow,mul_pow] at h2
  have h3 : 129^64 ≤ 2*(128:ℕ)^64 := by decide
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (128:ℕ)^64 by positivity)
  exact h2.trans ((Nat.mul_le_mul_right _ h3).trans (by apply le_of_eq;ring))

theorem calibrated : ∃ X : ℕ, ∀ x ≥ X, 4*x^64 < 2^x := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 64 (by norm_num : (1:ℝ)<2)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨X,fun x hx => ?_⟩
  have h1 := (div_lt_iff₀ (by positivity : (0:ℝ)<2^x)).mp (hX x hx)
  exact_mod_cast (show 4*(x:ℝ)^64 < 2^x by linarith)

theorem field_round {p : ℕ} (hp : 16 ≤ p) : p ≤ 4^exponent p ∧ 4^exponent p ≤ 4*p := by
  obtain ⟨_,_,h1,h2⟩ := rounded hp le_rfl
  have he : roundOrder p 1 = trial p 0 := by simp [roundOrder,search]
  rw [he] at h1 h2
  simpa [OrderPair.size,trial,exponent] using And.intro h1 h2

theorem aim (hs : x^64 ≤ s) : x^32 ≤ 64*target s ∧
    2*s ≤ (64*target s)^2 ∧ (64:ℝ)*target s ≤ √(2*(s:ℝ))+64 := by
  have h1 : Nat.sqrt (2*s) < 64*target s := by unfold target;omega
  have h2 : x^32 ≤ Nat.sqrt (2*s) := by
    rw [Nat.le_sqrt',← pow_mul]
    exact hs.trans (by omega)
  have h3 : (Nat.sqrt (2*s):ℝ) ≤ √(2*(s:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' _
  have h4 : (64:ℝ)*target s ≤ Nat.sqrt (2*s)+64 := by
    exact_mod_cast (show 64*target s ≤ Nat.sqrt (2*s)+64 by unfold target; omega)
  exact ⟨h2.trans h1.le,(Nat.sqrt_lt'.mp h1).le,by linarith⟩

theorem step (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ X : ℕ, ∀ x ≥ X, ∀ s ≥ x^64, ∀ U : Library,
      (x:ℝ)^31 ≤ δ*√s ∧ ((frame U s x).L:ℝ) ≤ (1+δ)*√(2*(s:ℝ)) := by
  obtain ⟨R,hR⟩ := rounding_rate (show 0 < δ/4 by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (128/δ)
  refine ⟨64*R+J+1024,?_⟩
  intro x hx s hs U
  obtain ⟨h1,_,h2⟩ := aim hs
  have h3 : x ≤ x^32 := le_self_pow₀ (by omega) (by decide)
  have hr := hR (target s) (by omega) x (by omega)
  have h4 : 128 ≤ δ*(x:ℝ) := by
    have h := (div_lt_iff₀ hd).mp (hJ.trans_le (Nat.cast_le.mpr (by omega : J ≤ x)))
    linarith
  have h5 : (x:ℝ)^32 ≤ √s := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hs
  have h6 : (x:ℝ) ≤ √(2*(s:ℝ)) :=
    (show (x:ℝ) ≤ (x:ℝ)^32 by exact_mod_cast h3).trans (h5.trans
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) s])))
  have h7 : 128 ≤ δ*√(2*(s:ℝ)) := h4.trans (by gcongr)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left h5 hd.le)
    rw [show 32=31+1 by decide,pow_succ' (x:ℝ) 31,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have he : (frame U s x).L = 64*(roundOrder (target s) x).size := by
    simp [frame,Frame.L,Frame.Q,OrderPair.size,fast,Nat.mul_comm]
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+δ/4 by positivity)]

theorem design (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ U : Library, ∃ x : ℕ, ∃ A : Packing s x,
      UniquePlan U A ∧ (x:ℝ)^31 ≤ δ*√s ∧ (A.F.L:ℝ) ≤ (1+δ)*√(2*(s:ℝ)) := by
  obtain ⟨X,hX⟩ := step hd hu
  obtain ⟨Y,hY⟩ := calibrated
  refine ⟨(X+Y+10000)^64,?_⟩
  intro s hs U
  obtain ⟨x,hx,hx'⟩ := root s
  have hn : X+Y+10000 ≤ x := by
    by_contra! h
    exact hx'.not_ge ((Nat.pow_le_pow_left h 64).trans hs)
  have hg : 10000 ≤ x := by omega
  have hs' := hx'.le.trans (stretch_root (by omega))
  have hpow (i : ℕ) (hi : i ≠ 0) : x ≤ x^i := le_self_pow₀ (by omega) hi
  obtain ⟨h1,h2,_⟩ := aim hx
  have h16 : 16 ≤ target s := by have := hpow 32 (by decide);omega
  obtain ⟨_,hm,ht,_⟩ := rounded h16 (by omega : 1 ≤ x)
  let F := frame U s x
  have he : F.L = 64*(roundOrder (target s) x).size := by
    simp [F,frame,Frame.L,Frame.Q,OrderPair.size,fast,Nat.mul_comm]
  obtain ⟨ha,hb⟩ := hX x (by omega) s hx U
  have hl : F.L ≤ 3*x^32 := by
    have hu' : √(2*(s:ℝ)) ≤ 2*(x:ℝ)^32 := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,← pow_mul,show 32*2=64 by decide]
      refine ⟨by positivity,?_⟩
      have hh : (s:ℝ) ≤ 2*(x:ℝ)^64 := by exact_mod_cast hs'
      linarith
    exact_mod_cast (show (F.L:ℝ) ≤ 3*(x:ℝ)^32 by
      change (F.L:ℝ) ≤ _ at hb
      linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1+δ by positivity),
        mul_le_mul_of_nonneg_right hu (show 0 ≤ (x:ℝ)^32 by positivity)])
  have hk := field_round (show 16 ≤ x^24 by have := hpow 24 (by decide);omega)
  have hp := field_round (show 16 ≤ x^30 by have := hpow 30 (by decide);omega)
  have hp' : (trial (x^30) 0).size = 4^exponent (x^30) := by
    simp [OrderPair.size,trial,exponent]
  have hk' : 2 ∣ F.K := by
    have ho : 2 ≤ exponent (x^24) := (trial_opt _ _).1
    exact dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega : exponent (x^24) ≠ 0))
  have hh := Nat.mul_le_mul_left 64 ht
  rw [← he] at hh
  exact ⟨x,⟨F,trial (x^30) 0,hg,hx,hs',hY x (by omega),hk.1,hk.2,hk',
    h1.trans hh,hl,h2.trans (Nat.pow_le_pow_left hh _),hm,hp' ▸ hp.1,hp' ▸ hp.2,
    (trial_opt _ _).1,rfl⟩,⟨hx',rfl,rfl⟩,ha,hb⟩

theorem rebate (A : Packing s x) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hl : (A.F.L:ℝ) ≤ (1+δ)*√(2*(s:ℝ))) :
    (1-δ)*√(2*(s:ℝ)) ≤ (A.D:ℝ)+1 := by
  have h1 : 2*s < A.D*A.F.L+A.F.L := Nat.lt_div_mul_add A.safety.hl
  have h2 : 2*(s:ℝ) < A.D*A.F.L+A.F.L := by exact_mod_cast h1
  have h3 : 0 < (A.F.L:ℝ) := by exact_mod_cast A.safety.hl
  apply le_of_mul_le_mul_right _ h3
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-δ)*√(2*(s:ℝ)) from
    mul_nonneg (by linarith) (by positivity))
  have hv : ((1-δ)*√(2*(s:ℝ)))*((1+δ)*√(2*(s:ℝ))) =
      2*s-(δ*√(2*(s:ℝ)))^2 := by
    rw [mul_pow]
    have := Real.sq_sqrt (by positivity : 0 ≤ 2*(s:ℝ))
    linarith
  linarith [sq_nonneg (δ*√(2*(s:ℝ)))]

theorem saving (A : Packing s x) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hx : (x:ℝ)^31 ≤ δ*√s) (hl : (A.F.L:ℝ) ≤ (1+δ)*√(2*(s:ℝ))) :
    (A.length:ℝ) ≤ 8/3*s-(4*√2/3-14000*δ)*√s := by
  have h1 := rebate A hd hu hl
  rw [Real.sqrt_mul (by norm_num)] at h1
  have h2 : 3*(A.length:ℝ)+4*A.D ≤ 8*s+41000*(x:ℝ)^31 := by exact_mod_cast A.price
  have h3 : (1:ℝ) ≤ (x:ℝ)^31 := by
    exact_mod_cast (show 1 ≤ x^31 by have := A.large;exact Nat.pow_pos (by omega))
  have h4 : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ δ*√s by positivity)]


def reduced (t T : ℕ) := t/T + 1

theorem reduction (ht : 1 ≤ T) (t : ℕ) :
    t ≤ reduced t T*T ∧ reduced t T*T ≤ t+T ∧ ET.scale t T ≤ √(reduced t T) := by
  have h1 : t ≤ reduced t T*T := by
    rw [reduced,Nat.succ_mul]
    exact (Nat.lt_div_mul_add ht).le
  refine ⟨h1,?_,Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(T:ℝ))).mpr ?_)⟩
  · rw [reduced,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  exact_mod_cast h1

theorem uniform_saving (he : 0 < ε) :
    ∃ S : ℕ, ∀ T ≥ 1, ∀ t : ℕ, S ≤ ET.scale t T →
      ∀ U : Library, ∃ x : ℕ, ∃ A : Packing (reduced t T) x,
        UniquePlan U A ∧ Reliable t T (T*A.length) (stretch T (A.program U)) ∧
        T ≤ t ∧ T*A.length ≤ 4*t ∧
        (T:ℝ)*A.length ≤ 8/3*t-(4*√2/3-ε)*√((t:ℝ)*T) := by
  let δ := min (ε/20000) (1/20000)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hu : δ ≤ 1/20000 := min_le_right _ _
  have hu' : δ ≤ 1/2 := by linarith
  obtain ⟨R,hR⟩ := design hd hu'
  obtain ⟨J,hJ⟩ := exists_nat_gt (3/δ)
  refine ⟨R+J+2,?_⟩
  intro T ht t hs U
  obtain ⟨hl,hg,hr⟩ := reduction ht t
  have hc : (R:ℝ)+J+2 ≤ ET.scale t T := by exact_mod_cast hs
  have hR' : R ≤ reduced t T := by
    have h1 : (R:ℝ)+2 ≤ √(reduced t T) := by linarith [Nat.cast_nonneg (α := ℝ) J]
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ (reduced t T:ℝ))
    exact_mod_cast (show (R:ℝ) ≤ reduced t T by
      nlinarith [Nat.cast_nonneg (α := ℝ) R,sq_nonneg (R:ℝ)])
  obtain ⟨x,A,hp,hx,hL⟩ := hR _ hR' U
  have ha := saving A hd hu' hx hL
  have h2 : 1 ≤ √2 := by norm_num [Real.le_sqrt]
  have h3 : 0 ≤ 4*√2/3-14000*δ := by linarith
  have h4 : 3 ≤ δ*ET.scale t T := by
    have h5 : 3/δ < ET.scale t T := by linarith [Nat.cast_nonneg (α := ℝ) R]
    linarith [(div_lt_iff₀ hd).mp h5]
  have h6 : (reduced t T:ℝ)*T ≤ t+(T:ℝ) := by exact_mod_cast hg
  have h7 : 2 ≤ ET.scale t T := by
    linarith [Nat.cast_nonneg (α := ℝ) R,Nat.cast_nonneg (α := ℝ) J]
  have h8 : 4*(T:ℝ) ≤ t := by
    have h9 : 4 ≤ ET.scale t T ^ 2 := by nlinarith
    linarith [ET.scale_square ht t,mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg (α := ℝ) T)]
  have h9 : (T:ℝ)*A.length ≤ 8/3*t-(4*√2/3-15000*δ)*(ET.scale t T*T) := by
    have h5 : (A.length:ℝ) ≤ 8/3*reduced t T-(4*√2/3-15000*δ)*ET.scale t T-8/3 := by
      linarith [mul_le_mul_of_nonneg_left hr h3]
    linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) T)]
  have hn : 0 ≤ ET.scale t T*T := by unfold ET.scale;positivity
  refine ⟨x,A,hp,(A.reliable U).stretch hl,?_,?_,?_⟩
  · exact_mod_cast (show (T:ℝ) ≤ t by linarith [Nat.cast_nonneg (α := ℝ) T])
  · exact_mod_cast (show (T:ℝ)*A.length ≤ 4*t by
      linarith [mul_nonneg (show 0 ≤ 4*√2/3-15000*δ by linarith) hn,Nat.cast_nonneg (α := ℝ) t])
  rw [← ET.scale_eq]
  have h10 : δ ≤ ε/20000 := min_le_left _ _
  linarith [mul_le_mul_of_nonneg_right (show 15000*δ ≤ ε by linarith) hn]

end Wide
end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! A finite search for a cycle library. Enumerate the q possible
feedback vectors over a fixed alphabet of size four. For each, mark
the q visited states (including zero) and check the closing edge. -/
open Finset Module
namespace InfoTheory.PaperProofs.SymbolPairFCC.Register

variable {K : Type} [Field K] {a : ℕ}
abbrev State (K : Type) (a : ℕ) := Fin a → K
def seed (K : Type) [Field K] (a : ℕ) : State K a := fun i => if i.val=0 then 1 else 0
def advance (c v : State K a) : State K a :=
  fun i => if h : i.val+1<a then v ⟨i.val+1,h⟩ else ∑ j, c j*v j
def run (c : State K a) (v : State K a) (m : ℕ) := (advance c)^[m] v
def point (c : State K a) (i : ℕ) := if i=0 then 0 else run c (seed K a) (i-1)

structure Full (c : State K a) : Prop where
  covers : Function.Bijective (fun i : Fin (4^a) => point c i)
  closes : run c (seed K a) (4^a-1) = seed K a

theorem run_succ (c v : State K a) (m : ℕ) :
    run c v (m+1) = advance c (run c v m) := by
  exact Function.iterate_succ_apply' _ _ _

theorem run_add (c v : State K a) (m n : ℕ) :
    run c v (m+n) = run c (run c v n) m := by
  exact Function.iterate_add_apply _ _ _ _

theorem advance_add (c u v : State K a) :
    advance c (u+v) = advance c u + advance c v := by
  funext i
  by_cases h : i.val+1<a <;> simp [advance,h,mul_add,sum_add_distrib]

theorem run_linear (c u v : State K a) (m : ℕ) :
    run c (u+v) m = run c u m + run c v m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [run_succ,run_succ,run_succ,ih,advance_add]

theorem run_zero (c : State K a) (m : ℕ) : run c 0 m = 0 := by
  have := run_linear c 0 0 m
  rw [zero_add] at this
  exact add_left_cancel (show run c 0 m + run c 0 m = run c 0 m + 0 by
    rw [add_zero];exact this.symm)

section Field
variable [Fintype K] {E : Type} [Field E] [Fintype E] [Algebra K E] {g : E}

theorem generator_basis (hk : Fintype.card K = 4) (hc : Fintype.card E = 4^a)
    (hg : g ≠ 0) (ho : orderOf g = 4^a-1) :
    ∃ b : Basis (Fin a) K E, ∀ i, b i = g^(i:ℕ) := by
  let : Nonempty (Fin a) := ⟨⟨0,by
    by_contra! h
    have : 1 < Fintype.card E := Fintype.one_lt_card
    simp [hc,show a=0 by omega] at this⟩⟩
  have hd : finrank K E = a := by
    have hh := Module.card_eq_pow_finrank (K := K) (V := E)
    rw [hc,hk] at hh
    exact (Nat.pow_right_injective (by decide : 1<4) hh).symm
  have ht : IntermediateField.adjoin K {g} = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨i,hi⟩ := (powers_cover hc hg ho).2 y
    change walkField g i = y at hi
    rw [← hi,walkField]
    split
    · exact zero_mem _
    exact pow_mem (IntermediateField.subset_adjoin K _ (by simp)) _
  have hm := (Field.primitive_element_iff_minpoly_natDegree_eq K g).mp ht
  have hi : LinearIndependent K (fun i : Fin a => g^(i:ℕ)) := by
    rw [← hd,← hm]
    exact linearIndependent_pow g
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hi (by rw [Fintype.card_fin,hd]),fun _ => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

def window (K : Type) [Field K] {E : Type} [Field E] [Algebra K E] (a : ℕ) (g y : E) :
    State K a := fun i => Algebra.trace K E (g^(i:ℕ)*y)

theorem windows (hk : Fintype.card K = 4) (hc : Fintype.card E = 4^a)
    (b : Basis (Fin a) K E) (hb : ∀ i, b i = g^(i:ℕ)) :
    Function.Bijective (window K a g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [State,hk,hc]⟩
  intro x y he
  have ht (z : E) : Algebra.trace K E (z*x) = Algebra.trace K E (z*y) := by
    have h (w : E) : Algebra.trace K E (z*w) =
        ∑ i, (b.repr z i)*(window K a g w i) := by
      calc
        _ = Algebra.trace K E ((∑ i, b.repr z i • b i)*w) := by rw [b.sum_repr]
        _ = _ := by simp [sum_mul,hb,map_sum,window]
    rw [h,h,he]
  by_contra hn
  obtain ⟨u,hu⟩ := Algebra.trace_surjective K E 1
  have hh : Algebra.trace K E (u/(x-y)*(x-y)) = 0 := by rw [mul_sub,map_sub,ht,sub_self]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn),hu] at hh
  exact one_ne_zero hh

omit [Fintype K] [Fintype E] in
theorem feedback (b : Basis (Fin a) K E) (hb : ∀ i, b i = g^(i:ℕ)) :
    ∃ c : State K a, ∀ y : E, advance c (window K a g y) = window K a g (g*y) := by
  refine ⟨fun i => b.repr (g^a) i,?_⟩
  intro y
  funext i
  unfold advance
  split
  · simp [window,pow_succ,mul_assoc]
  next hn =>
    change _ = Algebra.trace K E (g^(i:ℕ)*(g*y))
    rw [← mul_assoc,← pow_succ,show (i:ℕ)+1=a by omega]
    symm
    calc
      _ = Algebra.trace K E ((∑ i, b.repr (g^a) i • b i)*y) := by rw [b.sum_repr]
      _ = _ := by simp [sum_mul,hb,map_sum,window]

theorem good_feedback (hk : Fintype.card K = 4) (hc : Fintype.card E = 4^a)
    (ha : 2 ≤ a) : ∃ c : State K a, Full c := by
  obtain ⟨g,hg,ho⟩ := primitive_exists E
  rw [hc] at ho
  obtain ⟨b,hb⟩ := generator_basis hk hc hg ho
  have hw := windows hk hc b hb
  obtain ⟨c,hc'⟩ := feedback b hb
  obtain ⟨y,hy⟩ := hw.2 (seed K a)
  have hy' : y ≠ 0 := by
    intro he
    have := congrFun hy ⟨0,by omega⟩
    simp [he,window,seed] at this
  have hr (m : ℕ) : run c (seed K a) m = window K a g (g^m*y) := by
    induction m with
    | zero => simpa [run] using hy.symm
    | succ m ih => rw [run_succ,ih,hc',pow_succ',mul_assoc]
  refine ⟨c,⟨?_,?_⟩⟩
  · have he : (fun i : Fin (4^a) => point c i) =
        (window K a g) ∘ (fun x : E => x*y) ∘ (fun i : Fin (4^a) => walkField g i) := by
      funext i
      simp only [Function.comp_apply,walkField,point]
      split
      · ext; simp [window]
      exact hr _
    rw [he]
    exact hw.comp ((Equiv.mulRight₀ y hy').bijective.comp (powers_cover hc hg ho))
  rw [hr,← ho,pow_orderOf_eq_one,one_mul,hy]
end Field

local instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

theorem exists_full
    (ha : 2 ≤ a) : ∃ c : State (GaloisField 2 2) a, Full c := by
  let K := GaloisField 2 2
  let E := GaloisField 2 (2*a)
  let : Fintype E := Fintype.ofFinite E
  have hk : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
    rfl
  have hc : Fintype.card E = 4^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (2*a) (by omega),pow_mul]
    rfl
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K) (L := E)
    (by rw [GaloisField.finrank 2 (show 2 ≠ 0 by decide),GaloisField.finrank 2
      (show 2*a ≠ 0 by omega)];exact dvd_mul_right _ _)
  let : Algebra K E := f.toAlgebra
  exact good_feedback hk hc ha

def sample (c y : State K a) (i : ℕ) := if i=0 then 0 else run c y (i-1)

variable {c : State K a} (hc : Full c)
include hc in
theorem Full.period (y : State K a) : run c y (4^a-1) = y := by
  obtain ⟨i,hi⟩ := hc.covers.2 y
  change point c i = y at hi
  rw [← hi,point]
  split
  · exact run_zero _ _
  rw [← run_add,Nat.add_comm,run_add,hc.closes]

include hc in
theorem Full.walk {y : State K a} (hy : y ≠ 0) :
    Function.Bijective (fun i : Fin (4^a) => sample c y i) := by
  obtain ⟨j,hj⟩ := hc.covers.2 y
  change point c j = y at hj
  have hn : j.val ≠ 0 := fun h => hy (by rw [← hj,point,ite_eq_left h])
  let d := j.val-1
  have he : (fun i : Fin (4^a) => sample c y i) =
      (fun v => run c v d) ∘ (fun i : Fin (4^a) => point c i) := by
    funext i
    simp only [sample,Function.comp_apply,point]
    split
    · exact (run_zero _ _).symm
    rw [← hj,point,ite_eq_right hn,← run_add,← run_add,Nat.add_comm]
  have hd : d ≤ 4^a-1 := by unfold d;omega
  have hl (v : State K a) : run c (run c v d) (4^a-1-d) = v := by
    rw [← run_add,Nat.sub_add_cancel hd,hc.period]
  have hr (v : State K a) : run c (run c v (4^a-1-d)) d = v := by
    rw [← run_add,Nat.add_sub_of_le hd,hc.period]
  rw [he]
  exact (show Function.Bijective (fun v => run c v d) from
    ⟨Function.LeftInverse.injective (g := fun v => run c v (4^a-1-d)) hl,
      fun v => ⟨_,hr v⟩⟩).comp hc.covers

include hc in
theorem Full.next (y : State K a) {i : ℕ} (hi : i < 4^a) :
    sample c y (adjacent (4^a) i) = advance c (sample c y i) := by
  by_cases he : i=0
  · have h : advance c 0 = 0 := run_zero c 1
    simp [sample,adjacent,he,h]
  rw [adjacent,ite_eq_right he]
  have hs : sample c y i = run c y (i-1) := ite_eq_right he
  rw [hs]
  split
  · rw [sample,ite_eq_right (by omega),Nat.add_sub_cancel,← run_succ,Nat.sub_add_cancel (by omega)]
  rw [sample,ite_eq_right (by decide),← run_succ,show i-1+1=4^a-1 by omega,hc.period]
  rfl

theorem sample_add (c u v : State K a) (i : ℕ) :
    sample c (u+v) i = sample c u i + sample c v i := by
  unfold sample
  split
  · exact (zero_add _).symm
  exact run_linear _ _ _ _

def readout (ha : 2 ≤ a) (b : K ≃ Color) (c : State K a) : Tile :=
  fun u i => b (sample c (point c u) i ⟨0,by omega⟩)

include hc in
theorem Full.cycle [Fintype K] [CharP K 2] (hk : Fintype.card K = 4)
    (ha : 2 ≤ a) (b : K ≃ Color) (hb : b 0 = black) : CycleGH (4^a) (readout ha b c) := by
  let i0 : Fin a := ⟨0,by omega⟩
  let i1 : Fin a := ⟨1,by omega⟩
  let G (y : State K a) := (y i0,y i1)
  have hs : Function.Surjective G := by
    intro p
    refine ⟨fun i => if i.val=0 then p.1 else p.2,?_⟩
    simp [G,i0,i1]
  have ha' (y : State K a) : advance c y i0 = y i1 := by
    rw [advance,dite_eq_left (show i0.val+1<a by simp [i0];omega)]
  have hj (u : ℕ) (hu : u<4^a) (v : ℕ) (hv : v<4^a) (hne : u ≠ v) :
      Independent (4^a) (delta (readout ha b c) u v) := by
    let y := point c u + point c v
    have hy : y ≠ 0 := by
      intro he
      exact hne (congrArg Fin.val (hc.covers.1 (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩)
        (funext fun i => CharTwo.add_eq_zero.mp (congrFun he i))))
    have hd (i : ℕ) : delta (readout ha b c) u v i = b (sample c y i i0) := by
      simp only [delta,readout,y,sample_add,Pi.add_apply,color_add b hb,i0]
    intro f
    let F (p : K × K) := f (b p.1) (b p.2)
    have ht := uniform_map G (fun _ _ => rfl) hs F
    have he : ∑ p, F p = ∑ r, ∑ e, f r e := by
      rw [Fintype.sum_prod_type]
      simp only [F]
      simp_rw [fun i => b.sum_comp (f (b i))]
      exact b.sum_comp (fun d => ∑ e, f d e)
    have hcard : Fintype.card (State K a) = 4^a := by simp [State,hk]
    rw [he,hcard,Fintype.card_prod,hk,← (hc.walk hy).sum_comp (fun z => F (G z))] at ht
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ht
    rw [← Fin.sum_univ_eq_sum_range]
    convert ht using 1
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hd,hd,hc.next _ i.isLt,ha']
  refine ⟨⟨Nat.pow_pos (by decide),?_,?_⟩,Nat.pow_le_pow_right (by decide : 0<4) ha,hj⟩
  · intro i _
    simp [readout,sample,hb]
  intro u hu v hv hn f
  have h := hj u hu v hv hn (fun d _ => f d)
  simp only [sum_const,card_univ,show Fintype.card Color=4 by decide,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  norm_num at h
  push_cast
  linarith

/- The implementation uses one stored orbit, not an iteration per lookup. -/
include hc in
theorem Full.lookup {u i : ℕ} (hu : u ≠ 0) (hi : i ≠ 0) :
    sample c (point c u) i = point c (((i-1)+(u-1))%(4^a-1)+1) := by
  have he (j : ℕ) : run c (seed K a) (j*(4^a-1)) = seed K a := by
    induction j with
    | zero => simp [run]
    | succ j ih => rw [Nat.succ_mul,run_add,hc.closes,ih]
  rw [sample,ite_eq_right hi,point,ite_eq_right hu,← run_add,point,ite_eq_right (by omega),Nat.add_sub_cancel]
  let d := i-1+(u-1)
  have h : run c (seed K a) d = run c (seed K a) (d%(4^a-1)) := by
    calc
      _ = run c (seed K a) (d%(4^a-1) + d/(4^a-1)*(4^a-1)) := by
        rw [Nat.mul_comm (d/_),Nat.mod_add_div]
      _ = _ := by rw [run_add,he]
  exact h

abbrev Four := GaloisField 2 2
theorem four_size : Fintype.card Four = 4 := by
  rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
  rfl

def digits : Four ≃ Fin 4 := Fintype.equivOfCardEq (four_size.trans (Fintype.card_fin _).symm)
def colors : Four ≃ Color :=
  let b := Fintype.equivOfCardEq (show Fintype.card Four = Fintype.card Color from
    four_size.trans (by decide))
  b.trans (Equiv.swap (b 0) black)

def index (a : ℕ) : State Four a ≃ Fin (4^a) :=
  (Equiv.piCongrRight fun _ => digits).trans finFunctionFinEquiv

open scoped Classical
def valid (a : ℕ) :=
  univ.filter fun j : Fin (4^a) => Full ((index a).symm j)

theorem available (ha : 2 ≤ a) : (valid a).Nonempty := by
  obtain ⟨c,hc⟩ := exists_full ha
  exact ⟨index a c,by simp [valid,hc]⟩

def taps (ha : 2 ≤ a) := (index a).symm ((valid a).min' (available ha))

theorem first (ha : 2 ≤ a) :
    Full (taps ha) ∧ ∀ c : State Four a, Full c → index a (taps ha) ≤ index a c := by
  constructor
  · exact (mem_filter.mp ((valid a).min'_mem _)).2
  intro c hc
  rw [taps,Equiv.apply_symm_apply]
  exact min'_le _ _ (by simp [valid,hc])

theorem check (c : State Four a) :
    Full c ↔ #(univ.image fun i : Fin (4^a) => point c i) = 4^a ∧
      run c (seed Four a) (4^a-1) = seed Four a := by
  classical
  have he : Function.Bijective (fun i : Fin (4^a) => point c i) ↔
      #(univ.image fun i : Fin (4^a) => point c i) = 4^a := by
    rw [Fintype.bijective_iff_injective_and_card]
    have h : Fintype.card (State Four a) = 4^a := by simp [State,four_size]
    simp only [h,Fintype.card_fin,eq_self,and_true]
    constructor
    · intro hi
      rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    intro h1
    have h2 := card_image_iff.mp (show #(univ.image fun i : Fin (4^a) => point c i) =
        #(univ : Finset (Fin (4^a))) by rw [h1,card_univ,Fintype.card_fin])
    exact fun i j hij => h2 (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) hij
  rw [← he]
  exact ⟨fun h => ⟨h.covers,h.closes⟩,fun h => ⟨h.1,h.2⟩⟩

def canonical : Library where
  table a := if ha : 2 ≤ a then readout ha colors (taps ha) else fun _ _ => black
  ok := by
    intro a ha
    rw [dite_eq_left ha]
    exact (first ha).1.cycle four_size ha colors (by simp [colors])

end InfoTheory.PaperProofs.SymbolPairFCC.Register
end

section
/-! Work on a word RAM. A charged iteration performs a fixed number of
word operations (including quotient and remainder), alphabet operations
or indexed memory accesses. Word width O(log(k+t+2)) suffices. The
costs count the padded loops of a streaming implementation, including
all setup, not time for normalization by the Lean kernel. -/
open Finset Real
namespace InfoTheory.PaperProofs.SymbolPairFCC.Work

variable {a b d p j B t T k N : ℕ}
def depth (t : ℕ) := Nat.log 2 t + 20

/-- Two Euclidean divisions per round, padded to depth. -/
def euclid : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | d+1, a, b => if a=0 then b else if b%a=0 then a else euclid d (a%(b%a)) (b%a)

theorem euclid_exact (ha : a < 2^d) (b : ℕ) : euclid d a b = Nat.gcd a b := by
  induction d generalizing a b with
  | zero =>
    simp only [pow_zero] at ha
    simp [show a=0 by omega,euclid]
  | succ d ih =>
    rw [euclid]
    split
    next h => simp [h]
    next h =>
      rw [Nat.gcd_rec a b]
      split
      next e => simp [e]
      next e =>
        rw [Nat.gcd_rec (b%a) a]
        apply ih
        rw [pow_succ] at ha
        have he := Nat.mod_lt a (Nat.pos_of_ne_zero e)
        by_cases hx : b%a < 2^d
        · omega
        have hb := Nat.mod_lt b (Nat.pos_of_ne_zero h)
        have hh : 1 ≤ a/(b%a) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have ht := Nat.mod_add_div a (b%a)
        have hv := Nat.le_mul_of_pos_right (b%a) hh
        omega

theorem fits (t : ℕ) : 8192*t < 2^depth t := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) t
  rw [depth,show Nat.log 2 t+20 = Nat.log 2 t+1+19 by omega,pow_add]
  omega

theorem depth_pos (t : ℕ) : 2 ≤ depth t := by
  unfold depth;omega

theorem period_cost (hp : p ≤ 8192*t) :
    Nat.totient p = #{j ∈ range p | euclid (depth t) p j = 1} := by
  simp only [Nat.totient,euclid_exact (hp.trans_lt (fits t)),Nat.Coprime]

theorem trial_depth (hp : p ≤ 8192*t) :
    (trial p b).a ≤ depth t := by
  apply (trial_opt _ _).2.2 _ (depth_pos t)
  exact (hp.trans (fits t).le).trans ((Nat.pow_le_pow_left (show 2 ≤ 4 by decide) _).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem depth_log (hb : 2 ≤ b) (hp : p ≤ 8192*t) :
    Nat.log b p < depth t := by
  have h := depth_pos t
  exact Nat.log_lt_of_lt_pow' (by omega) ((hp.trans_lt (fits t)).trans_le
    (Nat.pow_le_pow_left hb _))

/-- Each feedback candidate has one orbit scan, including the
closing edge. State updates, radix indexing and storing the visited
states use a+1 constant-cost iterations per state. -/
def registerWork (B : ℕ) :=
  ∑ a ∈ Icc 2 (Nat.log 4 B), ∑ _ ∈ range (4^a), ∑ _ ∈ range (4^a), (a+1)

theorem cache {o : OrderPair} (ho : 2 ≤ o.a) (hb : o.size ≤ B) :
    o.a ∈ Icc 2 (Nat.log 4 B) := by
  exact mem_Icc.mpr ⟨ho,Nat.le_log_of_pow_le (by decide)
    ((Nat.le_mul_of_pos_right _ (show 0 < 12^o.b by positivity)).trans hb)⟩

theorem cache_cost (hb : B ≤ 8192*t) :
    registerWork B ≤ B^2 * (depth t)^2 := by
  have hd := depth_log (by decide : 2 ≤ 4) hb
  have he (i : ℕ) (hi : i ∈ Icc 2 (Nat.log 4 B)) :
      (∑ _ ∈ range (4^i), ∑ _ ∈ range (4^i), (i+1)) ≤ B^2*depth t := by
    have hl := (mem_Icc.mp hi).2
    have hu : 4^i ≤ B := by
      by_cases hB : B=0
      · simp [hB] at hi
      exact (Nat.pow_le_pow_right (by decide : 0<4) hl).trans (Nat.pow_log_le_self _ hB)
    simp only [sum_const,card_range,smul_eq_mul,← Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hu hu) (by omega)
  apply le_trans (sum_le_sum he)
  rw [sum_const,Nat.card_Icc,smul_eq_mul,Nat.mul_comm]
  rw [pow_two (depth t),← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A scan over candidate b, with up to depth t multiplications
or comparisons for each. -/
def roundWork (t C : ℕ) := ∑ _ ∈ range (Nat.log 12 C+1), depth t

theorem round_cost (h : p ≤ 8192*t) : roundWork t p ≤ (depth t)^2 := by
  have hd := depth_log (by decide : 2 ≤ 12) h
  rw [roundWork,sum_const,card_range,smul_eq_mul,pow_two]
  exact Nat.mul_le_mul_right _ hd

/-- Per period: test all residues, round the order, visit every
column (even for zero repetitions), then emit every requested bit.
Each column uses at most b radix-12 digits and one orbit lookup. -/
def periodWork (t T p k : ℕ) :=
  let o := ET.order T p
  (∑ _ ∈ range p, 2*depth t) + roundWork t (Nat.sqrt T) +
    (∑ _ ∈ range o.size, (o.b+1)) + bitCount o k

def growingWork (k : ℕ) (A : ET.Allocation t T) :=
  k + T + registerWork (8*A.N) + ∑ p ∈ Icc 2 A.N, periodWork t T p (A.reps p)

theorem smallOrders (ht : 1 ≤ T) (hu : T ≤ t) (hp : 2 ≤ p) (hn : p ≤ N)
    (hN : N^2 ≤ 1024*t) :
    (ET.order T p).a ∈ Icc 2 (Nat.log 4 (8*N)) ∧ (ET.order T p).b < depth t ∧
    max 16 p ≤ 8192*t ∧ Nat.sqrt T ≤ 8192*t := by
  obtain ⟨ha,_,_,hb,_⟩ := ET.order_bounds ht hp
  have h1 := (Nat.le_mul_self N).trans (by rw [← pow_two])
  have h2 := Nat.sqrt_le_self T
  have h3 := (search_opt (max 16 p) (Nat.log 12 (Nat.sqrt T))).2.1
  refine ⟨cache ha (hb.trans (Nat.mul_le_mul_left _ hn)),?_,by omega,by omega⟩
  exact h3.trans_lt (depth_log (by decide) (by omega))

theorem period_bound (ht : 1 ≤ T) (hu : T ≤ t) (hp : 2 ≤ p) (hn : p ≤ N)
    (hN : N^2 ≤ 1024*t) (k : ℕ) :
    periodWork t T p k ≤ 11*N*(depth t)^2+bitCount (ET.order T p) k := by
  obtain ⟨_,hb,_,hs⟩ := smallOrders ht hu hp hn hN
  have hl := (ET.order_bounds ht hp).2.2.2.1
  have h1 : depth t ≤ (depth t)^2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have h2 : (depth t)^2 ≤ N*(depth t)^2 := Nat.le_mul_of_pos_left _ (by omega)
  simp only [periodWork,sum_const,card_range,smul_eq_mul]
  have h3 := Nat.mul_le_mul hn (Nat.mul_le_mul_left 2 h1)
  have h5 : (ET.order T p).b+1 ≤ (depth t)^2 := by omega
  have h6 := Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left 8 hn)) h5
  linarith [round_cost hs]

theorem growing_bound (A : ET.Allocation t T) (hu : T ≤ t)
    (hN : A.N^2 ≤ 1024*t) (hr : A.length ≤ 4*t) (k : ℕ) :
    growingWork k A ≤ k+100000*t*(depth t)^2 := by
  have h1 := (Nat.le_mul_self A.N).trans (by rw [← pow_two])
  have h2 := cache_cost (by omega : 8*A.N ≤ 8192*t)
  have h3 := sum_le_sum (s := Icc 2 A.N) (fun p hp =>
    period_bound A.positive hu (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 hN (A.reps p))
  rw [sum_add_distrib,sum_const,Nat.card_Icc,smul_eq_mul] at h3
  unfold ET.Allocation.length at hr
  have h4 := Nat.mul_le_mul_right (11*A.N*depth t^2) (show A.N+1-2 ≤ A.N by omega)
  have h5 := Nat.mul_le_mul_right (depth t^2) hN
  have h6 : t ≤ t*depth t^2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := depth_pos t;omega))
  unfold growingWork
  linarith

variable {s x : ℕ} {ε : ℝ}

def largest (A : Packing s x) := max A.F.K (max A.F.n A.o.size)

theorem range_bound (A : Packing s x) :
    (largest A)^2 ≤ 16*s ∧ x ≤ s ∧ Wide.target s ≤ 2*s+1 := by
  have hx := A.large
  have hh : A.F.n ≤ A.F.L := by
    have h1 := Nat.le_mul_of_pos_left A.F.n A.F.hb.pos
    unfold Frame.L Frame.Q
    omega
  have hb : largest A ≤ 4*x^32 := by
    unfold largest
    have := A.ku
    have := A.pu
    have := A.lu
    have := A.grow (by decide : 24 < 32)
    have := A.grow (by decide : 30 < 32)
    omega
  refine ⟨?_,(le_self_pow₀ (by omega) (by decide : 64 ≠ 0)).trans A.sl,?_⟩
  · apply le_trans (Nat.pow_le_pow_left hb 2)
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ A.sl
  unfold Wide.target
  have := Nat.sqrt_le_self (2*s)
  omega

theorem slots (A : Packing s x) :
    A.m*64*A.F.M*A.F.n*A.F.K + A.q*A.o.size ≤ A.length := by
  obtain ⟨hk,hl,hp⟩ := A.basic
  have h1 : A.F.K*A.F.L ≤ A.F.N := by
    have h2 := Nat.mul_le_mul (show A.F.K ≤ 3*(A.F.K-1)/2 by omega)
      (show A.F.L ≤ 2*(A.F.L-1) by omega)
    rw [← Nat.mul_assoc] at h2
    exact h2.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
  have h2 : A.o.size ≤ A.B := by unfold Packing.B bitCount;omega
  unfold Packing.length
  rw [show A.m*64*A.F.M*A.F.n*A.F.K = A.m*(A.F.K*A.F.L) by unfold Frame.L Frame.Q;ring]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- Exhaustive scans for the integer roots and prime list, cached
registers, the mixed order search, one padded visit per slot, then
the output copies. The tail scans all potential divisors for each
candidate prime. -/
def wideWork (k t T : ℕ) (A : Packing s x) :=
  k + 4*s + (∑ _ ∈ range A.o.size, ∑ _ ∈ range A.o.size, 1) +
    registerWork (largest A) + roundWork t x +
    (A.m*64*A.F.M*A.F.n*A.F.K + A.q*A.o.size) * depth t + T*A.length

theorem wide_cache (A : Packing s x) (h : Wide.UniquePlan Register.canonical A)
    (hs : s ≤ 2*t) (ht : 1 ≤ t) :
    Wide.exponent (x^24) ∈ Icc 2 (Nat.log 4 (largest A)) ∧
    (Wide.fast s x).a ∈ Icc 2 (Nat.log 4 (largest A)) ∧
    A.o.a ∈ Icc 2 (Nat.log 4 (largest A)) ∧
    (Wide.fast s x).b < depth t ∧ Wide.target s ≤ 8192*t := by
  have h1 : A.F.K ≤ largest A := le_max_left _ _
  have h2 : A.F.n ≤ largest A := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : A.o.size ≤ largest A := (le_max_right _ _).trans (le_max_right _ _)
  have h4 : 12^(Wide.fast s x).b ≤ x := by
    have he := A.mu
    rw [h.2.1] at he
    exact he
  rw [h.2.1] at h1 h2
  obtain ⟨_,hx,hg⟩ := range_bound A
  refine ⟨mem_Icc.mpr ⟨(trial_opt _ _).1,Nat.le_log_of_pow_le (by decide) h1⟩,
    mem_Icc.mpr ⟨(search_opt _ _).1,Nat.le_log_of_pow_le (by decide) h2⟩,
    cache A.oa h3,?_,by omega⟩
  exact (Nat.le_log_of_pow_le (by decide) h4).trans_lt (depth_log (by decide) (by omega))

theorem wide_bound (A : Packing (Wide.reduced t T) x)
    (ht : 1 ≤ T) (hu : T ≤ t) (hr : T*A.length ≤ 4*t) (k : ℕ) :
    wideWork k t T A ≤ k+100*t*(depth t)^2 := by
  have hs : Wide.reduced t T ≤ 2*t := by
    have := (Wide.reduction ht t).2.1
    have := Nat.le_mul_of_pos_right (Wide.reduced t T) ht
    omega
  have hl := (Nat.le_mul_of_pos_left _ ht).trans hr
  obtain ⟨hb,hx,_⟩ := range_bound A
  have hm : A.o.size ≤ largest A := (le_max_right _ _).trans (le_max_right _ _)
  have hp := (Nat.pow_le_pow_left hm 2).trans hb
  have hc := (Nat.le_mul_self (largest A)).trans (show largest A*largest A ≤ 16*Wide.reduced t T by
    rw [← pow_two];exact hb)
  have hh := (cache_cost (by omega : largest A ≤ 8192*t)).trans
    (Nat.mul_le_mul_right _ (show largest A^2 ≤ 32*t by omega))
  have hd := depth_pos t
  have h1 : depth t ≤ (depth t)^2 := by rw [pow_two]; exact Nat.le_mul_self _
  have h2 : t ≤ t*depth t^2 := Nat.le_mul_of_pos_right _ (by omega)
  have h3 := Nat.mul_le_mul ((slots A).trans hl) h1
  have h4 := (round_cost (by omega : x ≤ 8192*t)).trans (Nat.le_mul_of_pos_left _ (by omega : 0<t))
  simp only [wideWork,sum_const,card_range,smul_eq_mul]
  linarith

theorem unique_growing (A D : ET.Allocation t T)
    (ha : ∀ i < A.N, ET.cumulative T i < 2*t) (hd : ∀ i < D.N, ET.cumulative T i < 2*t) :
    A = D := by
  have he : A.N = D.N := by
    rcases lt_trichotomy A.N D.N with h|h|h
    · exact False.elim ((hd _ h).not_ge A.reached)
    · exact h
    exact False.elim ((ha _ h).not_ge D.reached)
  cases A;cases D
  congr

theorem unique_wide {y : ℕ} (A : Packing s x) (D : Packing s y)
    (ha : Wide.UniquePlan Register.canonical A) (hd : Wide.UniquePlan Register.canonical D) :
    x=y ∧ A.length=D.length ∧ A.program Register.canonical = D.program Register.canonical := by
  have he : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim (ha.1.not_ge ((Nat.pow_le_pow_left h 64).trans D.sl))
    · exact h
    exact False.elim (hd.1.not_ge ((Nat.pow_le_pow_left h 64).trans A.sl))
  subst y
  have he : A=D := by
    have h1 := ha.2.1.trans hd.2.1.symm
    have h2 := ha.2.2.trans hd.2.2.symm
    cases A;cases D
    congr
  subst D
  exact ⟨rfl,rfl,rfl⟩

theorem all_widths (he : 0 < ε) :
    ∃ S : ℕ, ∀ T ≥ 1, ∀ t : ℕ, S ≤ ET.scale t T →
      ∃ x : ℕ, ∃ A : Packing (Wide.reduced t T) x,
      Wide.UniquePlan Register.canonical A ∧
      (T:ℝ)*A.length ≤ 8/3*t-(4*√2/3-ε)*√((t:ℝ)*T) ∧
      ∀ k ≥ 2, GoodOn (fun x => x.length = k) t T (T*A.length)
        (encode T (stretch T (A.program Register.canonical))) ∧
        redundancy k t T ≤ T*A.length ∧ wideWork k t T A ≤ k+100*t*(depth t)^2 := by
  obtain ⟨S,hS⟩ := Wide.uniform_saving he
  refine ⟨S,?_⟩
  intro T ht t hs
  obtain ⟨x,A,hp,hg,hu,hr,hb⟩ := hS T ht t hs Register.canonical
  exact ⟨x,A,hp,hb,fun k hk => ⟨hg.systematic hk ht,hg.bound hk ht,
    wide_bound A ht hu hr k⟩⟩

theorem growing_widths (he : 0 < ε) :
    ∃ S : ℕ, ∀ T ≥ S, ∀ t : ℕ, S ≤ ET.scale t T →
      ∃ A : ET.Allocation t T, (∀ i < A.N, ET.cumulative T i < 2*t) ∧
      (A.length:ℝ) ≤ 8/3*t-(8*√6/(3*π)-ε)*√((t:ℝ)*T) ∧
      ∀ k ≥ 2, GoodOn (fun x => x.length = k) t T A.length
        (encode T (A.program Register.canonical)) ∧
        redundancy k t T ≤ A.length ∧ growingWork k A ≤ k+100000*t*(depth t)^2 := by
  obtain ⟨S,hS⟩ := ET.growing_saving he
  refine ⟨S+1,?_⟩
  intro T ht t hs
  have hl : (S:ℝ)+1 ≤ ET.scale t T := by exact_mod_cast hs
  obtain ⟨A,ha,hN,hr,hb⟩ := hS T (by omega) t (by linarith)
  have h1 : 1 ≤ ET.scale t T := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hu : T ≤ t := by
    have h2 : 1 ≤ ET.scale t T ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) T)
    exact_mod_cast (show (T:ℝ) ≤ t by linarith [ET.scale_square A.positive t])
  have hg := A.reliable Register.canonical
  exact ⟨A,ha,hb,fun k hk => ⟨hg.systematic hk A.positive,hg.bound hk A.positive,
    growing_bound A hu hN hr k⟩⟩

end InfoTheory.PaperProofs.SymbolPairFCC.Work
end
