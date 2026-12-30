module

import Mathlib.Tactic.Linarith
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Boolean
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Slice

/-!
# The support projection and systematic intersection bounds

For the support projection, apply Möbius inversion to the marginal sums on
the coordinates outside a highest-degree monomial. In characteristic two
all those marginal sums equal the same nonzero coefficient.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem projects {c : Cube m → ZMod 2} (hc : Degree r c) (hne : ∃ x, c x ≠ 0) :
    ∃ K : Cube m, K.card = m - r ∧ ∀ y ⊆ K, ∃ x, c x ≠ 0 ∧ x ∩ K = y := by
  let A := univ.filter (fun J : Cube m => anf c J ≠ 0)
  have ha : A.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    rw [← anf_involution c x] at hx
    obtain ⟨J,_,h⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact ⟨J, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image A card ha
  have hj := (mem_filter.mp hJ).2
  obtain ⟨K,hK,hk⟩ := exists_subset_card_eq (show m - r ≤ Jᶜ.card by
    have he : J.card ≤ r := le_of_not_gt fun h => hj (hc J h)
    rw [card_compl, Fintype.card_fin]
    omega)
  refine ⟨K,hk,?_⟩
  intro y hy
  let b (T : Cube m) := ∑ x : Cube m, if x ∩ Jᶜ = T then c x else 0
  have hsum (T : Cube m) : anf b T = anf c (J ∪ T) := by
    unfold anf b
    rw [sum_comm]
    have hset : univ.filter (fun x : Cube m => x ∩ Jᶜ ∈ T.powerset) = (J ∪ T).powerset := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_powerset, Finset.subset_iff,
        mem_inter, mem_compl, mem_union]
      grind
    simp only [sum_ite_eq, ← sum_filter, hset]
  have h0 : b y ≠ 0 := by
    rw [← anf_involution b y]
    change (∑ T ∈ y.powerset, anf b T) ≠ 0
    rw [sum_eq_single_of_mem ∅ (by simp), hsum, union_empty]
    · exact hj
    intro T ht hn
    rw [hsum]
    by_contra he
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have hi' := mem_compl.mp (hK (hy (mem_powerset.mp ht hi)))
    have hlt : J ⊂ J ∪ T :=
      ⟨subset_union_left, fun h => hi' (h (mem_union_right _ hi))⟩
    exact (not_le.mpr (card_lt_card hlt)) (hmax _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h0
  by_cases h : x ∩ Jᶜ = y
  · refine ⟨x, by simpa [h] using hx, ?_⟩
    calc
      _ = x ∩ (Jᶜ ∩ K) := by rw [inter_eq_right.mpr hK]
      _ = y := by rw [← inter_assoc, h, inter_eq_left.mpr hy]
  · simp [h] at hx

theorem min_weight {c : Cube m → ZMod 2} (hc : Degree r c) (hne : ∃ x, c x ≠ 0) :
    2 ^ (m - r) ≤ (univ.filter (fun x => c x ≠ 0)).card := by
  obtain ⟨K,hK,hproj⟩ := projects hc hne
  let S := univ.filter (fun x => c x ≠ 0)
  have h : K.powerset ⊆ S.image (fun x => x ∩ K) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hproj y (mem_powerset.mp hy)
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩,hxy⟩
  rw [← hK, ← card_powerset]
  exact (card_le_card h).trans card_image_le

def small (K : Cube m) (t : ℕ) := K.powerset.filter (fun J => J.card ≤ t)

theorem card_small (K : Cube m) (t : ℕ) :
    (small K t).card = ∑ i ∈ range (t + 1), K.card.choose i := by
  have he : small K t = (range (t+1)).biUnion (fun i => powersetCard i K) := by
    ext x
    simp [small, mem_powersetCard]
    grind
  rw [he, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

def evaluate {T : Finset (Cube m)} (u : T → ZMod 2) (x : Cube m) :=
  ∑ J : T, u J * mono J.val x

theorem coefficient {T : Finset (Cube m)} (u : T → ZMod 2) (J : T) :
    anf (evaluate u) J.val = u J := by
  unfold anf evaluate
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ K : T, u K * anf (mono K.val) J.val) = u J
  simp [anf_mono, mul_ite]

theorem localized {K : Cube m} {t : ℕ} (u : small K t → ZMod 2) (x : Cube m) :
    evaluate u (x ∩ K) = evaluate u x := by
  refine sum_congr rfl fun J _ => ?_
  have h : J.val ⊆ K := mem_powerset.mp (mem_filter.mp J.property).1
  simp [mono, subset_inter_iff, h]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {s : I ↪ Cube m} {G : I → Cube m → ZMod 2}

/-- The projection of the dual support contains the full K-cube.
After multiplication by the dual word, evaluations on the hit systematic
positions still determine every degree-≤t polynomial in those variables. -/
theorem capacity_of_projection (hs : Systematic G s) (hg : Generates r G)
    {c : Cube m → ZMod 2} {d t : ℕ} (hc : Degree d c) (ht : d + t ≤ r)
    {K : Cube m} (proj : ∀ y ⊆ K, ∃ x, c x ≠ 0 ∧ x ∩ K = y) :
    (small K t).card ≤ ((univ.image s).filter (fun x => c x ≠ 0)).card := by
  let S := (univ.image s).filter (fun x => c x ≠ 0)
  let T := small K t
  let e (u : T → ZMod 2) (x : S) := evaluate u x.val
  have inj : Function.Injective e := by
    intro u v he
    let w (J : T) := u J - v J
    have we (x : Cube m) : evaluate w x = evaluate u x - evaluate v x := by
      simp [w, evaluate, sub_mul, sum_sub_distrib]
    have deg : Degree r (fun x => c x * evaluate w x) := by
      have aux (x : Cube m) : c x * evaluate w x =
          ∑ J : T, w J * (c x * mono J.val x) := by
        unfold evaluate
        rw [mul_sum]
        exact sum_congr rfl fun J _ => mul_left_comm _ _ _
      simp_rw [aux]
      refine degree_sum _ (c := fun J x => w J * (c x * mono J.val x)) fun J _ => ?_
      have hcard := (mem_filter.mp J.property).2
      exact degree_smul (degree_mul_mono hc (by omega)) _
    have hz (i : I) : c (s i) * evaluate w (s i) = 0 := by
      by_cases hh : c (s i) = 0
      · rw [hh, zero_mul]
      · have hi : s i ∈ S := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hh⟩
        rw [we, sub_eq_zero.mpr (show evaluate u (s i) = evaluate v (s i)
          from congrFun he ⟨s i, hi⟩), mul_zero]
    have heval (y : Cube m) (hy : y ⊆ K) : evaluate w y = 0 := by
      obtain ⟨x,hx,rfl⟩ := proj y hy
      rw [localized]
      have hx1 : c x = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hx
      simpa [hx1] using determined hs hg deg hz x
    funext J
    apply sub_eq_zero.mp
    change w J = 0
    rw [← coefficient w J]
    exact sum_eq_zero fun y hy => heval y ((mem_powerset.mp hy).trans
      (mem_powerset.mp (mem_filter.mp J.property).1))
  have h := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at h
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h

def B (r m : ℕ) := ∑ i ∈ range (2*r - m + 1 + 1), (r+1).choose i

theorem systematic_intersection (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m)
    {c : Cube m → ZMod 2} (hc : Degree (m-r-1) c) (hne : ∃ x, c x ≠ 0) :
    B r m ≤ ((univ.image s).filter (fun x => c x ≠ 0)).card := by
  obtain ⟨K,hK,proj⟩ := projects hc hne
  have h := capacity_of_projection hs hg hc (t := 2*r-m+1) (by omega) proj
  rw [card_small, hK, show m - (m - r - 1) = r + 1 by omega] at h
  exact h

theorem B_lower (r m : ℕ) : r + 2 ≤ B r m := by
  have h : range 2 ⊆ range (2*r-m+1+1) := range_mono (by omega)
  have he : (∑ i ∈ range 2, (r+1).choose i) = r + 2 := by
    simp [sum_range_succ]
    omega
  exact he.ge.trans (sum_le_sum_of_subset h)

theorem bits_ne {R T : Finset (Cube m)} (h : R ≠ T) :
    ∃ x, bits R x + bits T x ≠ 0 := by
  by_contra! hn
  apply h
  ext x
  specialize hn x
  by_cases hr : x ∈ R <;> by_cases ht : x ∈ T <;> simp_all [bits]

theorem nonsingleton_hit (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m) {R : Finset (Cube m)} {i : I}
    (h : Recover G i R) (hne : R ≠ {s i}) : B r m ≤ (R ∩ univ.image s).card + 1 := by
  have hh := systematic_intersection hs hg hm hr (recovery_dual hs hg h) (bits_ne hne)
  refine hh.trans (le_trans (card_le_card ?_) (card_insert_le (s i) _))
  intro x hx
  obtain ⟨hxS, h⟩ := mem_filter.mp hx
  by_cases he : x = s i
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (mem_inter.mpr ⟨by simpa [bits, he] using h, hxS⟩))

theorem systematic_hit (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m) (i : I) (R : Finset (Cube m)) (h : Recover G i R) :
    (R ∩ univ.image s).Nonempty := by
  by_cases he : R = {s i}
  · exact ⟨s i, mem_inter.mpr ⟨by simp [he], mem_image_of_mem _ (mem_univ i)⟩⟩
  · have h1 := nonsingleton_hit hs hg hm hr h he
    have h2 := B_lower r m
    exact card_pos.mp (by omega)

theorem basis_b_capacity (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m) {μ : Cube m → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (∀ i R, Recover G i R → (R ∩ univ.image s).Nonempty) ∧
    IsGreatest (Totals G μ) (∑ x ∈ univ.image s, μ x) := by
  have hit := systematic_hit hs hg hm hr
  exact ⟨hit, systematic_optimal hs hμ hit⟩

theorem systematic_surcharge (hs : Systematic G s) (hg : Generates r G)
    (hm : m ≤ 2*r) (hr : r < m) {μ : Cube m → ℝ} {a : I → ℝ} (ha : Serves G μ a) :
    (∑ i, a i) + (B r m - (2 : ℝ)) * (∑ i, max (a i - μ (s i)) 0) ≤
    ∑ x ∈ univ.image s, μ x := by
  refine surcharge ha s (sub_nonneg.mpr ?_) ?_
  · exact_mod_cast (show 2 ≤ B r m from le_trans (by omega) (B_lower r m))
  · intro i R h he
    have h' : (B r m : ℝ) ≤ ((R ∩ univ.image s).card : ℝ) + 1 := by
      exact_mod_cast nonsingleton_hit hs hg hm hr h he
    have eq : (univ.image s).filter (fun x => x ∈ R) = R ∩ univ.image s := by
      ext; simp [and_comm]
    rw [← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
    linarith

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
