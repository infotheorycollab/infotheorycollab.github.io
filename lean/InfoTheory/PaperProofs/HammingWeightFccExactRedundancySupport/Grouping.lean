module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Primal

/-! # Grouped sign converse

Normalize by 4t rather than the actual code length. This gives the
same additive deficit on the diagonal, so no preliminary asymptotic
bound or subsequential compactness argument is needed.
-/
@[expose] public section
noncomputable section
open Finset Filter Matrix
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
variable {N m q r : ℕ} {s d : ℝ}

def GramBound (s d : ℝ) (r : ℕ) := ∃ v : ℕ → Fin r → ℝ,
  ∀ i j, (∑ c, v i c * v j c) ≤
    (if i=j then 1 else 0) + (2*|(i:ℝ)-j| / s - d)/(4*s)

def site (i : Fin m) (x : Fin q) := i.val*q+x.val


theorem site_lt {i j : Fin m} (h : i < j) (x y : Fin q) : site i x < site j y := by
  have h1 := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (show i.val < j.val from h))
  rw [Nat.succ_mul] at h1
  unfold site;omega

theorem site_eq (i j : Fin m) (x y : Fin q) : site i x = site j y ↔ i=j ∧ x=y := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hh|hh|hh
    · exact ((site_lt hh x y).ne h).elim
    · subst j
      exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩
    · exact ((site_lt hh y x).ne h.symm).elim
  · rintro ⟨rfl,rfl⟩;rfl

theorem group_avg (i j : Fin m) (q : ℕ) :
    (∑ x : Fin q, ∑ y : Fin q, |(site i x:ℝ)-site j y|) ≤
      (q:ℝ)^3*max 1 |(i.val:ℝ)-j.val| := by
  have he (x y : Fin q) :
      |(site i x:ℝ)-site j y| + |(site i y:ℝ)-site j x| ≤
      2*q*max 1 |(i.val:ℝ)-j.val| := by
    rcases lt_trichotomy i j with h|h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (site_lt h x y).le)),
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (site_lt h y x).le))]
      have ha := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
        (le_max_right (1:ℝ) |(i.val:ℝ)-j.val|)) (Nat.cast_nonneg (α := ℝ) q)
      unfold site;push_cast;linarith
    · subst j
      unfold site
      push_cast
      rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,abs_sub_comm (y.val:ℝ),
        sub_self,abs_zero,max_eq_left (by norm_num)]
      have hh : |(x.val:ℝ)-y.val| ≤ q := by
        rw [abs_le]
        have hx : (x.val:ℝ) < q := Nat.cast_lt.mpr x.isLt
        have hy : (y.val:ℝ) < q := Nat.cast_lt.mpr y.isLt
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x.val,Nat.cast_nonneg (α := ℝ) y.val]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (site_lt h y x).le)),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (site_lt h x y).le))]
      have ha := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (le_max_right (1:ℝ) |(i.val:ℝ)-j.val|)) (Nat.cast_nonneg (α := ℝ) q)
      unfold site;push_cast;linarith
  have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => he x y
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  conv_lhs at hh => rhs;rw [sum_comm]
  linarith only [hh]

theorem diag_sum (i j : Fin m) (q : ℕ) :
    (∑ x : Fin q, ∑ y : Fin q, if site i x = site j y then (1:ℝ) else 0) =
      q*(if i=j then 1 else 0) := by
  by_cases he : i=j <;> simp [site_eq,he]

theorem ceiling_scale (ha : 0 ≤ s) (d : ℝ) (i j : Fin m) :
    ceiling s d i j = (if i=j then 1 else 0) +
      s*(2*(s*max 1 |(i.val:ℝ)-j.val|)-d)/4 := by
  rw [ceiling,lag,abs_mul,abs_of_nonneg ha,mul_max_of_nonneg _ _ ha,mul_one]

theorem grouped (hs : 0 < s) (hq : 0 < q) (h : GramBound s d r) (m : ℕ) :
    ∃ C : Matrix (Fin m) (Fin m) ℝ, C.PosSemidef ∧
      ∀ i j, C i j ≤ ceiling (q/s) d i j := by
  obtain ⟨v,hv⟩ := h
  let W : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i c => ∑ x : Fin q, v (site i x) c
  have hq' : (0:ℝ) < q := by positivity
  refine ⟨_,(posSemidef_self_mul_conjTranspose W).smul
    (show (0:ℝ) ≤ (q:ℝ)⁻¹ by positivity),?_⟩
  intro i j
  have he : (W * Wᴴ) i j = ∑ x : Fin q, ∑ y : Fin q, ∑ c, v (site i x) c * v (site j y) c := by
    rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply,star_trivial,W,Matrix.of_apply,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_;rw [sum_comm]
  rw [Matrix.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hq',he,ceiling_scale (by positivity)]
  apply le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => hv (site i x) (site j y))
  simp only [sum_add_distrib,diag_sum,← sum_div,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith only [group_avg i j q]

theorem above_D (hN : 10 ≤ N) {C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ}
    (hc : C.PosSemidef) (h : ∀ i j, C i j ≤ ceiling (1/N) d i j) : d ≤ D N := by
  by_cases hh : 0 ≤ d
  · exact sdp_le (sdp_iff.mpr ⟨⟨hh,(above_four hN hc h).trans (by norm_num)⟩,C,hc,h⟩)
  exact (not_le.mp hh).le.trans (D_nonneg _)

theorem converse (hN : 10 ≤ N) (hd : D N < d) :
    ∀ᶠ s : ℝ in atTop, ∀ r : ℕ, ¬ GramBound s d r := by
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : 0 < 1/(N:ℝ) := by positivity
  let q (s : ℝ) := ⌊(1/N)*s⌋₊
  have hq : Tendsto (fun s : ℝ => (q s:ℝ)/s) atTop (𝓝 (1/N)) :=
    tendsto_nat_floor_mul_div_atTop ha.le
  have he (i j : Fin (N^2)) :
      ∀ᶠ s : ℝ in atTop, ceiling (q s / s) d i j < ceiling (1/N) b i j := by
    have hh : Continuous (fun a => ceiling a d i j) := by unfold ceiling lag;fun_prop
    have hlt : ceiling (1/N) d i j < ceiling (1/N) b i j := by
      unfold ceiling
      gcongr
    exact (hh.continuousAt.tendsto.comp hq).eventually (gt_mem_nhds hlt)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i)),
    eventually_gt_atTop 0,hq.eventually (lt_mem_nhds ha)] with s hs hp' hq'
  intro r h
  have hqp : 0 < q s := Nat.cast_pos (α := ℝ) |>.mp (by simpa only [zero_mul] using (lt_div_iff₀ hp').mp hq')
  obtain ⟨C,hC,h⟩ := grouped hp' hqp h (N^2)
  exact hb.not_ge (above_D hN hC fun i j => le_trans (h i j) (hs i j).le)
