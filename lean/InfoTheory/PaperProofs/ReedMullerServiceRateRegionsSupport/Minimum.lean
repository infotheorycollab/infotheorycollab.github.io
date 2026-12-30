module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The optimum using minimum-size flats

In codimension two the allowed second route type consists precisely
of a linear hyperplane containing the requested coordinate flat,
with that coordinate flat removed.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r d : ℕ}

def Small (I : Object r m) (R : Finset (Cube m)) : Prop :=
  R = I.val.powerset ∨ ∃ A : Cube m, A.Nonempty ∧ Disjoint A I.val ∧
    R = plane univ A \ I.val.powerset

def Restricted (μ : Cube m → ℝ) (a : Object r m → ℝ) : Prop :=
  ∃ f : Object r m → Finset (Cube m) → ℝ, (∀ i R, 0 ≤ f i R) ∧
    (∀ i R, ¬ Small i R → f i R = 0) ∧
    (∀ i, ∑ R, f i R = a i) ∧ (∀ x, Load f x ≤ μ x)

def smallTotals (r m : ℕ) : Set ℝ :=
  {z | ∃ a : Object r m → ℝ, Restricted (fun _ => 1) a ∧ ∑ i, a i = z}

theorem plane_contains {I A : Cube m} (h : Disjoint A I) :
    I.powerset ⊆ plane univ A := by
  intro x hx
  have he := disjoint_iff_inter_eq_empty.mp (h.mono_right (mem_powerset.mp hx))
  simp [plane,dot_eq,he]

theorem small_valid (hm : r+2 = m) {I : Object r m} {R : Finset (Cube m)} (h : Small I R) :
    Recover (monomial r m) I R := by
  rcases h with rfl|⟨A,_,ha,rfl⟩
  · exact standard_recovery _
  apply (coset I (by omega)).mpr
  have he : (fun x => bits (plane univ A \ I.val.powerset) x + bits I.val.powerset x) =
      bits (plane univ A) := by
    funext x
    by_cases hi : x ∈ I.val.powerset
    · simp only [bits,mem_sdiff,hi,plane_contains ha hi]; simp
    · simp only [bits,mem_sdiff,hi]; simp
  rw [he]
  have hp := plane_degree univ A
  rw [card_univ,Fintype.card_fin,Nat.sub_self,show 0+1 = m-r-1 by omega] at hp
  exact hp

variable {μ : Cube m → ℝ} {a : Object r m → ℝ}

theorem Restricted.toServes (hm : r+2 = m) (h : Restricted μ a) :
    Serves (monomial r m) μ a := by
  obtain ⟨f,hf,hz,hr,hc⟩ := h
  exact ⟨f,hf,fun i R hr => hz i R (fun h => hr (small_valid hm h)),hr,hc⟩

theorem small_bound (ha : Restricted μ a) (w : Cube m → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ i : Object r m, ∀ R, Small i R → 1 ≤ ∑ x ∈ R,w x) :
    ∑ i, a i ≤ ∑ x,w x*μ x := by
  obtain ⟨f,hf,hz,hr,hc⟩ := ha
  calc
    _ = ∑ i, ∑ R, f i R := by simp_rw [hr]
    _ ≤ ∑ i, ∑ R, ∑ x, w x * (if x ∈ R then f i R else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun R _ => ?_
      by_cases h : Small i R
      · have h' := mul_le_mul_of_nonneg_right (hp i R h) (hf i R)
        rw [sum_mul,one_mul] at h'
        simpa [mul_ite,← sum_filter] using h'
      · simp [hz i R h]
    _ = ∑ x, w x * Load f x := by rw [sum_comm_cycle]; simp only [Load,mul_sum]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc x) (hw x)

theorem small_one {i : Object r m} {R : Finset (Cube m)} (hr : Small i R) {b : ℝ} (hb : 0 ≤ b) :
    Restricted (cost R b) (request i b) := by
  let f (j : Object r m) (T : Finset (Cube m)) := if T = R then request i b j else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro j T
    unfold f request
    split_ifs <;> first | exact hb | exact le_rfl
  · intro j T hn
    by_cases h : T = R
    · subst T
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [f, request, hji]
    · simp [f, h]
  · intro j
    simp [f]
  · intro x
    have term (j : Object r m) :
        (∑ T : Finset (Cube m), if x ∈ T then f j T else 0) =
        if x ∈ R then request i b j else 0 := by
      rw [sum_eq_single_of_mem R (mem_univ _)]
      · simp [f]
      · intro T _ ht
        simp [f, ht]
    unfold Load
    simp_rw [term]
    by_cases hx : x ∈ R <;> simp [hx, request, cost]

theorem Restricted.mono (ha : Restricted μ a) {ν : Cube m → ℝ} (h : ∀ x, μ x ≤ ν x) :
    Restricted ν a := by
  obtain ⟨f, hf, hz, hr, hc⟩ := ha
  exact ⟨f, hf, hz, hr, fun x => (hc x).trans (h x)⟩

theorem Restricted.add (ha : Restricted μ a) {ν : Cube m → ℝ} {b : Object r m → ℝ} (hb : Restricted ν b) :
    Restricted (fun x => μ x + ν x) (fun i => a i + b i) := by
  obtain ⟨f, hf, hz, hr, hc⟩ := ha
  obtain ⟨g, hg, hg0, hgr, hgc⟩ := hb
  refine ⟨fun i R => f i R + g i R, fun i R => add_nonneg (hf i R) (hg i R),
    fun i R h => by simp [hz i R h, hg0 i R h],
    fun i => by rw [sum_add_distrib, hr, hgr], ?_⟩
  intro x
  have h := add_le_add (hc x) (hgc x)
  simpa only [Load, ← sum_add_distrib, ite_add_ite, add_zero] using h

theorem Restricted.sum {Y : Type} (T : Finset Y) (b : Y → Object r m → ℝ) (ν : Y → Cube m → ℝ)
    (h : ∀ y ∈ T, Restricted (ν y) (b y)) :
    Restricted (fun x => ∑ y ∈ T, ν y x) (fun i => ∑ y ∈ T, b y i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl,
      fun _ => by simp, fun _ => by simp [Load]⟩
  | @insert y t hy ih =>
    simp only [sum_insert hy]
    exact (h _ (mem_insert_self _ _)).add (ih fun z hz => h z (mem_insert_of_mem hz))


theorem small_shift (hm : r+2 = m) {u : Fin m × Fin m} (hu : u ∈ distinctPairs m) :
    Small (missingPair hm u) (translateFlat (missingPair hm u).val {u.1}) ∧
    Small (missingPair hm u) (translateFlat (missingPair hm u).val {u.1,u.2}) := by
  have he : u.1 ≠ u.2 := (mem_offDiag.mp hu).2.2
  have hh : (missingPair hm u).val = ({u.1,u.2} : Cube m)ᶜ := by simp [missingPair,he]
  have h (x : Cube m) : x ⊆ (missingPair hm u).val ↔ u.1 ∉ x ∧ u.2 ∉ x := by
    rw [hh]
    constructor
    · intro hs
      exact ⟨fun h => mem_compl.mp (hs h) (by simp),fun h => mem_compl.mp (hs h) (by simp)⟩
    · rintro ⟨h₁,h₂⟩ y hy
      apply mem_compl.mpr
      simp only [mem_insert,mem_singleton]
      grind
  have ht (j : Fin m) (x : Cube m) : mono {j} x = if j ∈ x then 1 else 0 := by simp [mono]
  constructor
  · refine .inr ⟨{u.2},by simp,by simp [hh],?_⟩
    ext x
    rw [(shift_membership hm hu x).1]
    by_cases h₁ : u.1 ∈ x <;> by_cases h₂ : u.2 ∈ x <;> simp [plane,h,dot,ht,h₁,h₂]
  refine .inr ⟨{u.1,u.2},by simp,by simp [hh],?_⟩
  ext x
  rw [(shift_membership hm hu x).2]
  by_cases h₁ : u.1 ∈ x <;> by_cases h₂ : u.2 ∈ x <;>
    simp [plane,h,dot,ht,h₁,h₂,he]; decide

theorem small_even (hm : r+2 = m) :
    Small (origin r m) (evenRoute (∅ : Cube m)) := by
  have h : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  refine .inr ⟨univ,univ_nonempty,by simp [origin],?_⟩
  ext x
  by_cases hx : x = ∅ <;> simp [origin,evenRoute,mem_symmDiff,hx,plane,dot_eq]

noncomputable def amin (m : ℕ) : ℝ := 5 - 4*m/(m+1:ℝ)^2

noncomputable def rhoOdd (r m : ℕ) : ℝ :=
  1 + 1/intercept r m 0 - 1/(m+1:ℝ) + 4/((m+1:ℝ)^2*intercept r m 0)

theorem odd_primal (hm : r+2 = m) (hn : m+1 = 2*d) (ho : Odd d) (hd : 3 ≤ d) :
    amin m ∈ smallTotals r m ∧ rhoOdd r m ∈ monomialRatios r m := by
  let a := (m:ℝ)/(((m:ℝ)-1)*d^2)
  let b := 1/(((m:ℝ)-1)*d^2)
  let c := 1/(d:ℝ)^2
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
  have hp : 0 < (m:ℝ)-1 := by linarith
  have hdp : (0:ℝ) < d := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  let E := evenRoute (∅ : Cube m)
  let μ (t : Fin m × Fin m) (x) :=
    cost (translateFlat (missingPair hm t).val {t.1}) a x +
    cost (translateFlat (missingPair hm t).val {t.1,t.2}) b x
  let g (t : Fin m × Fin m) (i) :=
    request (missingPair hm t) a i + request (missingPair hm t) b i
  have h (t) (ht : t ∈ distinctPairs m) : Restricted (μ t) (g t) :=
    (small_one (small_shift hm ht).1 ha).add (small_one (small_shift hm ht).2 hb)
  have hz := small_one (show Small (origin r m) (origin r m).val.powerset from .inl rfl)
    (zero_le_one (α := ℝ))
  let f (i) := request (origin r m) 1 i + request (origin r m) c i + ∑ t ∈ distinctPairs m, g t i
  have hf : Restricted (fun _ => 1) f := by
    apply ((hz.add (small_one (small_even hm) hc)).add (Restricted.sum _ _ _ h)).mono
    intro x
    unfold μ
    rw [shift_charge hm]
    by_cases he : x = ∅
    · simp [he,cost,origin,evenRoute,mem_symmDiff,plane,dot_eq]
    have hh : (x.card:ℝ)*(m-(x.card:ℝ))*a + x.card*((x.card:ℝ)-1)*b =
        1 - ((x.card:ℝ)-d)^2/(d:ℝ)^2 := by
      unfold a b
      field_simp
      rw [show (m:ℝ) = 2*d-1 by linarith]
      ring
    rw [hh]
    have h₀ : cost (origin r m).val.powerset 1 x = 0 := by simp [cost,origin,he]
    rw [h₀,zero_add]
    by_cases hx : x ∈ E
    · have hne : x.card ≠ d := by
        intro he'
        have h₁ : (d:ZMod 2) = 1 := by
          obtain ⟨i,hi⟩ := ho
          rw [hi,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,show (2:ZMod 2) = 0 by decide]
          simp
        simp [E,evenRoute,mem_symmDiff,plane,dot_eq,he,he',h₁] at hx
      have hsq : (1:ℝ) ≤ ((x.card:ℝ)-d)^2 := by
        rcases lt_or_gt_of_ne hne with h|h
        · have h' : (x.card:ℝ)+1 ≤ d := by exact_mod_cast h
          nlinarith
        · have h' : (d:ℝ)+1 ≤ x.card := by exact_mod_cast h
          nlinarith
      rw [cost,ite_eq_left hx]
      unfold c
      linarith [div_le_div_of_nonneg_right hsq (show 0 ≤ (d:ℝ)^2 by positivity)]
    rw [cost,ite_eq_right hx,zero_add]
    exact sub_le_self _ (by positivity)
  have hcost (p : Object r m → ℝ) (z : ℝ)
      (hp : ∀ i : Object r m, i.val.card = r → p i = z) :
      ∑ i, p i*f i = p (origin r m)*(1+c) + ((m:ℝ)*(m-1:ℝ)*(a+b))*z := by
    unfold f
    simp_rw [mul_add,mul_sum]
    rw [sum_add_distrib,sum_comm (s := univ) (t := distinctPairs m)]
    have he (t) (ht : t ∈ distinctPairs m) :
        ∑ i, p i*g t i = (a+b)*z := by
      simp [g,request,mul_add,mul_ite,sum_add_distrib,hp _ (pair_card hm ht)]
      ring
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,distinctPairs,offDiag_card,card_univ,
      Fintype.card_fin,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
    simp [request,mul_ite,sum_add_distrib]
    ring
  refine ⟨⟨_,hf,?_⟩,⟨_,hf.toServes hm,?_⟩⟩
  · have hu := hcost (fun _ => 1) 1 (fun _ _ => rfl)
    simp only [one_mul,mul_one] at hu
    rw [hu,amin,hn']
    unfold a b c
    field_simp
    rw [show (m:ℝ) = 2*d-1 by linarith]
    ring
  have he : intercept r m r = 4 := by
    unfold intercept
    rw [← hm,pow_add,pow_succ _ r]
    rw [show (2:ℝ)^r*2 - 2^r = 2^r by ring]
    field_simp
    ring
  have hu := hcost (fun i => (intercept r m i.val.card)⁻¹) (4:ℝ)⁻¹ (by
    intro i hi; rw [hi,he])
  simp only [inv_mul_eq_div,origin,card_empty] at hu
  have hi := intercept_pos (show r < m by omega) (Nat.zero_le _)
  rw [hu,rhoOdd,hn']
  unfold a b c
  field_simp
  rw [show (m:ℝ) = 2*d-1 by linarith]
  ring

theorem odd_minimum (hm : r+2 = m) (hn : m+1 = 2*d) (ho : Odd d) (hd : 3 ≤ d) :
    IsGreatest (smallTotals r m) (amin m) := by
  refine ⟨(odd_primal hm hn ho hd).1,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  let M : ℝ := m.choose d
  let a := ((d:ℝ)+1)/(2*d*M)
  let b := (3*(d:ℝ)^2-2*d+1)/(d^2*M)
  have hm' : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < M := by unfold M; exact_mod_cast Nat.choose_pos (show d ≤ m by omega)
  have hdp : (0:ℝ) < d := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 2*a ≤ b := by
    unfold a b
    field_simp
    nlinarith
  have hnn (x : Cube m) : 0 ≤ price3 d a b x := price3_nonneg ha (by linarith) x
  have he : M * (2*(d-1:ℝ)*a + d*b) = 2*m*1 := by
    unfold a b
    field_simp
    rw [show (m:ℝ) = 2*d-1 by linarith]
    ring
  let w (x : Cube m) := (if x = ∅ then 1 else 0) + price3 d a b x
  have hw (x) : 0 ≤ w x := add_nonneg (by split <;> norm_num) (hnn x)
  have htotal : ∑ x,w x * 1 = amin m := by
    have h := full_mass hn hd a b
    simp only [w,mul_one,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have he' := (eq_div_iff (by positivity : (d+1:ℝ) ≠ 0)).mpr h
    rw [he',amin,hm']
    change 1 + M * _ / _ = _
    unfold a b
    field_simp
    rw [show (m:ℝ) = 2*d-1 by linarith]
    ring
  rw [← htotal]
  apply small_bound hf w hw
  intro I R hR
  unfold w
  rw [sum_add_distrib,sum_ite_eq']
  by_cases hz : ∅ ∈ R
  · rw [ite_eq_left hz]
    exact le_add_of_nonneg_right (sum_nonneg (fun x _ => hnn x))
  rw [ite_eq_right hz,zero_add]
  rcases hR with rfl|⟨A,_,ha',rfl⟩
  · simp at hz
  have hs : plane univ A \ I.val.powerset = I.val.powerset ∆ plane univ A := by
    have hsub := plane_contains ha'
    ext x
    simp only [mem_sdiff,mem_symmDiff]
    grind
  rw [hs]
  by_cases hA : A.card < m
  · exact (triple_route hm hn hd ha hb he hA I).1
  have hA' : A = univ := eq_of_subset_of_card_le (subset_univ A) (by
    rw [card_univ,Fintype.card_fin]; omega)
  subst A
  have hI : I.val = ∅ := by simpa only [univ_inter] using disjoint_iff_inter_eq_empty.mp ha'
  rw [← evenRoute,even_route_mass hn hd ho,hI,card_empty]
  have h := (middle_counts hn hd).2
  rw [(middle_counts hn hd).1,Nat.choose_eq_zero_of_lt (by omega : 0 < d-1),
    Nat.choose_eq_zero_of_lt (by omega : 0 < d+1),Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
  simp only [Nat.cast_zero,add_zero,sub_zero,mul_zero]
  apply le_of_eq
  unfold a
  field_simp
  unfold M
  linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
