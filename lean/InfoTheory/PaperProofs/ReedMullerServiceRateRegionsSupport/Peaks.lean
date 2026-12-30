module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Intersection
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Symmetry
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Shears
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Individual rates

A minimum dual flat containing the coordinate flat gives a second,
disjoint route. Under shear-invariant prices, its cost is exactly the
appropriate fraction of the budget outside the coordinate flat.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

noncomputable def intercept (r m l : ℕ) : ℝ :=
  1 + (2 ^ m - 2 ^ l) / (2 ^ (r+1) - 2 ^ l)

theorem pow_step {l : ℕ} (hl : l ≤ r) : (0 : ℝ) < 2 ^ (r+1) - 2 ^ l :=
  sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem intercept_pos {l : ℕ} (hr : r < m) (hl : l ≤ r) : 0 < intercept r m l := by
  have h : (0 : ℝ) < 2 ^ m - 2 ^ l := sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  exact add_pos zero_lt_one (div_pos h (pow_step hl))

theorem nonstandard_size (hr : r < m) {I : Object r m} {R : Finset (Cube m)}
    (h : Recover (monomial r m) I R) (hne : R ≠ I.val.powerset) :
    2 ^ (r+1) ≤ R.card + 2 ^ I.val.card := by
  have h' := min_weight ((coset I hr).mp h) (bits_ne hne)
  rw [show m - (m - r - 1) = r + 1 by omega] at h'
  rw [← card_powerset]
  refine h'.trans (le_trans (card_le_card ?_) (card_union_le _ _))
  intro x hx
  by_contra he
  have h1 : x ∉ R := fun hR => he (mem_union_left _ hR)
  have h2 : x ∉ I.val.powerset := fun hR => he (mem_union_right _ hR)
  exact (mem_filter.mp hx).2 (by simp [bits,h1,h2])

theorem distance_price (hr : r < m) {I : Object r m} {R : Finset (Cube m)}
    (h : Recover (monomial r m) I R) {b : ℝ}
    (hb : 2 ^ (r+1) - 2 * 2 ^ I.val.card ≤ b) (hb0 : 0 ≤ b) :
    2 ^ (r+1) - (2 : ℝ) ^ I.val.card ≤
      ∑ x ∈ R, (1 + if x = ∅ then b else 0) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']
  by_cases he : R = I.val.powerset
  · subst R
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,ite_eq_left (by simp)]
    linarith
  · have hh : (2 : ℝ) ^ (r+1) ≤ R.card + (2 : ℝ) ^ I.val.card := by
      exact_mod_cast nonstandard_size hr h he
    split <;> linarith

theorem monomial_peak_upper (hr : r < m) {I : Object r m} {z : ℝ}
    (hz : z ∈ Peaks (monomial r m) (fun _ => 1) I) :
    z ≤ intercept r m I.val.card := by
  let b : ℝ := 2 ^ (r+1) - 2 * 2 ^ I.val.card
  have hb : 0 ≤ b := by
    have hi := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) I.property
    unfold b
    rw [pow_succ]
    linarith
  have h := peak_bound hz (fun x => 1 + if x = ∅ then b else 0)
    (fun x => add_nonneg zero_le_one (by split <;> first | assumption | exact le_rfl))
    _ (fun _ hr' => distance_price hr hr' le_rfl hb)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',ite_eq_left (mem_univ _)] at h
  have hp := pow_step I.property
  unfold b at h
  unfold intercept
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith

theorem flat_degree (J : Cube m) :
    Degree (m-J.card) (bits J.powerset) := by
  have he : bits J.powerset = fun x => ∑ K ∈ Jᶜ.powerset, mono K x := by
    funext x
    simp only [bits,mem_powerset,sum_mono,compl_compl]
  rw [he]
  apply degree_sum _ (c := mono)
  intro K hk
  have hh := card_le_card (mem_powerset.mp hk)
  rw [card_compl,Fintype.card_fin] at hh
  exact degree_mono hh

theorem complement_route (hr : r < m) (I : Object r m) {J : Cube m}
    (hJ : I.val ⊆ J) (hj : J.card = r+1) :
    Recover (monomial r m) I (J.powerset \ I.val.powerset) := by
  apply (coset I hr).mpr
  have he : (fun x => bits (J.powerset \ I.val.powerset) x + bits I.val.powerset x) =
      bits J.powerset := by
    funext x
    by_cases h : x ∈ I.val.powerset
    · have hh : x ∈ J.powerset := mem_powerset.mpr ((mem_powerset.mp h).trans hJ)
      simp only [bits,mem_sdiff,h,hh,not_true_eq_false,and_false,↓reduceIte,zero_add]
    · simp only [bits, mem_sdiff, h, not_false_eq_true, and_true, ↓reduceIte, add_zero]
  rw [he, show m - r - 1 = m - J.card by omega]
  exact flat_degree _

theorem invariant_outside (hr : r < m) {I : Object r m} {w : Cube m → ℝ} {z : ℝ}
    (hw : Invariant (monomial r m) (request I z) w) {x y : Cube m}
    (hx : x ∉ I.val.powerset) (hy : y ∉ I.val.powerset) : w x = w y := by
  refine constant_off_flat (J := I.val) ?_ (mt mem_powerset.mpr hx) (mt mem_powerset.mpr hy)
  intro a ha j hj
  apply hw (1, change {a} j (by simpa))
  refine ⟨fun _ => rfl, ?_⟩
  intro K hk R hR
  have hki : K = I := by by_contra hn; simp [request,hn] at hk
  subst K
  exact recover_shear hr I a j hj (fun h => (ha h).elim) hR

theorem monomial_peak (hr : r < m) (I : Object r m) :
    IsGreatest (Peaks (monomial r m) (fun _ => 1) I) (intercept r m I.val.card) := by
  refine ⟨peak_test (fun i => ⟨_,standard_recovery i⟩)
    (intercept_pos hr I.property).le ?_, fun _ => monomial_peak_upper hr⟩
  intro w _ hw b hb
  have hi := I.property
  have hout : univ ∉ I.val.powerset := by
    intro h
    have hh := card_le_card (mem_powerset.mp h)
    rw [card_univ,Fintype.card_fin] at hh
    omega
  have weight (T : Finset (Cube m)) (ht : I.val.powerset ⊆ T) :
      ∑ x ∈ T \ I.val.powerset, w x = ((T.card : ℝ) - 2 ^ I.val.card) * w univ := by
    have hh := card_le_card ht
    rw [card_powerset] at hh
    refine (sum_congr rfl (fun x hx => invariant_outside hr hw (mem_sdiff.mp hx).2 hout)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ht,card_powerset,Nat.cast_sub hh,
      Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨J,hJ,_,hj⟩ := exists_subsuperset_card_eq (subset_univ I.val)
    (show I.val.card ≤ r + 1 by omega) (by rw [card_univ,Fintype.card_fin]; omega)
  have h1 := hb _ (standard_recovery I)
  have h2 := hb _ (complement_route hr I hJ hj)
  rw [weight J.powerset (fun _ h => mem_powerset.mpr ((mem_powerset.mp h).trans hJ)),
    card_powerset,hj,Nat.cast_pow,Nat.cast_ofNat] at h2
  rw [← sum_sdiff (subset_univ I.val.powerset),weight _ (subset_univ _),
    card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hp := pow_step hi
  have hn : 0 ≤ (2 : ℝ)^m - 2^I.val.card :=
    sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (hi.trans hr.le))
  unfold intercept
  rw [mul_add,mul_one,add_comm]
  refine add_le_add ?_ h1
  have h := mul_le_mul_of_nonneg_right h2 (div_nonneg hn hp.le)
  apply h.trans
  apply le_of_eq
  field_simp

theorem transport_peak {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] [DecidableEq X] {G : I → X → ZMod 2}
    {H : J → X → ZMod 2} {i : I} {j : J} (hh : Recoverable H) (g : Equiv.Perm X)
    (h : ∀ R, Recover G i R → Recover H j (R.image g)) {z : ℝ}
    (hz : z ∈ Peaks G (fun _ => 1) i) : z ∈ Peaks H (fun _ => 1) j := by
  have hn := Serves.nonneg (show Serves G _ (request i z) from hz) i
  simp [request] at hn
  apply peak_test hh hn
  intro w hw _ b hb
  have he (R) (hR : Recover G i R) : b ≤ ∑ x ∈ R, w (g x) := by
    have h' := hb _ (h R hR)
    rwa [sum_image g.injective.injOn] at h'
  exact (peak_bound hz _ (fun _ => hw _) b he).trans_eq (Equiv.sum_comp g w)

variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Cube m → ZMod 2} {s : I ↪ Cube m}

theorem systematic_peak (hs : Systematic G s) (hg : Generates r G)
    (hr : r < m) (i : I) :
    IsGreatest (Peaks G (fun _ => 1) i) (intercept r m 0) := by
  let J : Object r m := ⟨∅, by simp⟩
  let g := translate (s i)
  have h1 : J.val.powerset.image g = {s i} := by
    simp only [J,g,powerset_empty,image_singleton,translate]
    congr 1
    ext; simp [mem_symmDiff]
  have h2 : ({s i} : Finset _).image g = J.val.powerset := by
    simp [J,g,translate]
  have hsys : Recoverable G := fun j => ⟨{s j},fun k => by simpa using hs j k⟩
  have hm := monomial_peak hr J
  constructor
  · refine transport_peak hsys g (i := J) ?_ hm.1
    intro R hR
    have h := preserve_coset g (fun _ => degree_translate _) ((coset J hr).mp hR)
    rw [h1] at h
    exact (systematic_coset hs hg hr i _).mpr h
  · intro z hz
    apply hm.2
    refine transport_peak (fun j => ⟨_,standard_recovery j⟩) g ?_ hz
    intro R hR
    have h := preserve_coset g (fun _ => degree_translate _) (recovery_dual hs hg hR)
    rw [h2] at h
    exact (coset J hr).mpr h

theorem basis_b_uniform (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m) :
    (∀ i, IsGreatest (Peaks G (fun _ => 1) i) (intercept r m 0)) ∧
    IsGreatest (Totals G (fun _ => 1)) (Fintype.card I : ℝ) ∧
    IsGreatest (Symmetric G (fun _ => 1)) 1 ∧
    IsGreatest (Ratios G (fun _ => 1) (fun _ => intercept r m 0))
      ((Fintype.card I : ℝ) / intercept r m 0) := by
  have : Nonempty I := by
    by_contra! hn
    obtain ⟨u,he⟩ := (hg _).mp (degree_mono (J := ∅) (by simp))
    have h := congrFun he ∅
    simp [Word,mono] at h
  obtain ⟨h1,h2,h3⟩ := uniform_systematic hs (systematic_hit hs hg hm hr)
  exact ⟨systematic_peak hs hg hr,h1,h2,h3 _ (intercept_pos hr (Nat.zero_le _)).le⟩

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
