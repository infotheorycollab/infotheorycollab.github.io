import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Positive
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A killed Markov additive kernel. One slot is recorded as a phase
(possibly outside the box) and an integer increment of the tagged queue. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box
open Set Real Filter Topology Finset Function
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] {x b : ℝ}

def ext (v : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some j => v j

structure Killed (ι Ω : Type*) where
  p : ι → Ω → ℝ
  nn : ∀ i o, 0 ≤ p i o
  total : ∀ i, HasSum (p i) 1
  next : ι → Ω → Option ι
  inc : ι → Ω → ℤ

namespace Killed
variable (K : Killed ι Ω)
def T (x : ℝ) (v : ι → ℝ) (i : ι) :=
  ∑' o, K.p i o*x^(K.inc i o)*ext v (K.next i o)
def FiniteAt (x : ℝ) := ∀ i, Summable (fun o => K.p i o*x^(K.inc i o))
def edge (i j : ι) := ∃ o, 0 < K.p i o ∧ K.next i o = some j

lemma bound (hb : 1 ≤ b) (hx : x ∈ Icc 1 b) (i : ι) (o : Ω) :
    K.p i o*x^(K.inc i o) ≤ K.p i o + K.p i o*b^(K.inc i o) := by
  have hp := K.nn i o
  rcases le_total (K.inc i o) 0 with h|h
  · exact (mul_le_of_le_one_right hp (zpow_le_one_of_nonpos₀ hx.1 h)).trans
      (le_add_of_nonneg_right (mul_nonneg hp (zpow_pos (one_pos.trans_le hb) _).le))
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
  rw [hn,zpow_natCast,zpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hx.1) hx.2 _) hp).trans
    (le_add_of_nonneg_left hp)

lemma smaller (hb : 1 ≤ b) (hf : K.FiniteAt b) (hx : x ∈ Icc 1 b) : K.FiniteAt x :=
  fun i => Summable.of_nonneg_of_le (fun o =>
    mul_nonneg (K.nn i o) (zpow_pos (one_pos.trans_le hx.1) _).le)
    (K.bound hb hx i) ((K.total i).summable.add (hf i))

lemma sum (hx : 0 < x) (hf : K.FiniteAt x) (u : ι → ℝ) (i : ι) :
    HasSum (fun o => K.p i o*x^(K.inc i o)*ext u (K.next i o)) (K.T x u i) := by
  obtain ⟨j,_,hj⟩ := exists_max_image (Finset.univ : Finset ι) (fun k => |u k|) univ_nonempty
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((hf i).mul_right |u j|) ?_
  intro o
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (K.nn i o) (zpow_pos hx _).le)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (K.nn i o) (zpow_pos hx _).le)
  cases K.next i o with
  | none => simp [ext]
  | some k => exact hj k (mem_univ _)

lemma joint (hb : 1 ≤ b) (hf : K.FiniteAt b) : Joint K.T b := by
  classical
  let e := fun (j : ι) k => if k = j then (1:ℝ) else 0
  have ha (j : ι) (o : Option ι) : ext (e j) o ∈ Icc (0:ℝ) 1 := by
    cases o with
    | none => simp [ext]
    | some k => by_cases h : k = j <;> simp [ext,e,h]
  have ht (i j : ι) : ContinuousOn (fun x => K.T x (e j) i) (Icc 1 b) := by
    unfold T
    refine continuousOn_tsum (fun o => ?_) ((K.total i).summable.add (hf i)) ?_
    · fun_prop (disch := intros; first | left;exact (one_pos.trans_le ‹_ ∈ Icc (1:ℝ) b›.1).ne' |
        exact (one_pos.trans_le ‹_ ∈ Icc (1:ℝ) b›.1).ne')
    intro o x hx
    have hp := mul_nonneg (K.nn i o) (zpow_pos (one_pos.trans_le hx.1) (K.inc i o)).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (ha _ _).1)]
    exact (mul_le_of_le_one_right hp (ha _ _).2).trans (K.bound hb hx i o)
  have he (x : ℝ) (hx : x ∈ Icc 1 b) (u : ι → ℝ) (i : ι) :
      K.T x u i = ∑ j, K.T x (e j) i * u j := by
    have hs := K.sum (one_pos.trans_le hx.1) (K.smaller hb hf hx) u i
    apply hs.unique
    convert hasSum_sum (s:=Finset.univ) (fun j _ =>
      (K.sum (one_pos.trans_le hx.1) (K.smaller hb hf hx) (e j) i).mul_right (u j)) using 1
    funext o
    cases K.next i o <;> simp [e,ext]
  apply continuousOn_pi.mpr
  intro i
  refine ContinuousOn.congr (f:=fun z : ℝ × (ι → ℝ) => ∑ j, K.T z.1 (e j) i*z.2 j)
    ?_ (fun z hz => he _ hz.1 _ _)
  apply continuousOn_finsetSum
  intro j _
  refine ContinuousOn.mul ?_ (by fun_prop)
  exact (ht i j).comp continuousOn_fst (fun _ hz => hz.1)

lemma mono (hx : 0 < x) (hf : K.FiniteAt x) : Monotone (K.T x) := by
  intro u v huv i
  refine hasSum_le ?_ (K.sum hx hf u i) (K.sum hx hf v i)
  intro o
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (K.nn i o) (zpow_pos hx _).le)
  cases K.next i o with
  | none => exact le_rfl
  | some k => exact huv k

lemma spread (hx : 0 < x) (hf : K.FiniteAt x) {u v : ι → ℝ} (h : u ≤ v)
    {i j : ι} (he : K.edge i j) (hj : u j < v j) : K.T x u i < K.T x v i := by
  obtain ⟨a,ha,ha'⟩ := he
  refine (K.sum hx hf u i).summable.tsum_lt_tsum ?_ (i:=a) ?_ (K.sum hx hf v i).summable
  · intro o
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (K.nn i o) (zpow_pos hx _).le)
    cases K.next i o with
    | none => exact le_rfl
    | some k => exact h k
  rw [ha']
  exact mul_lt_mul_of_pos_left hj (mul_pos ha (zpow_pos hx _))


def paths := ∀ i j, Relation.ReflTransGen K.edge i j

lemma moves (hx : 0 < x) (hf : K.FiniteAt x) (hl : ∀ i, K.edge i i)
    {i j : ι} (hr : Relation.ReflTransGen K.edge i j) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ι → ℝ, u ≤ v → u j < v j →
      (K.T x)^[n] u i < (K.T x)^[n] v i := by
  induction hr with
  | refl =>
    refine Eventually.of_forall ?_
    intro n u v huv hj
    induction n with
    | zero => exact hj
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact K.spread hx hf ((K.mono hx hf).iterate n huv) (hl _) ih
  | @tail a b _ hab ih =>
    obtain ⟨m,hm⟩ := eventually_atTop.1 ih
    refine eventually_atTop.2 ⟨m+1,?_⟩
    rintro (_|n) hn u v huv hj
    · omega
    rw [iterate_succ_apply,iterate_succ_apply]
    exact hm _ (by omega) _ _ (K.mono hx hf huv) (K.spread hx hf huv hab hj)

lemma primitive (hx : 0 < x) (hf : K.FiniteAt x) (hl : ∀ i, K.edge i i) (hr : K.paths) :
    Primitive (K.T x) := by
  refine ⟨?_,?_,K.mono hx hf,?_⟩
  · funext i
    have he (a : Option ι) : ext 0 a = 0 := by cases a <;> rfl
    simp [T,he]
  · intro a _ u
    funext i
    have he (b : Option ι) : ext (a • u) b = a*ext u b := by cases b <;> simp [ext]
    simp only [T,Pi.smul_apply,smul_eq_mul,he,← tsum_mul_left]
    apply tsum_congr
    intro o;ring
  have he : ∀ᶠ n : ℕ in atTop, ∀ i j, ∀ u v : ι → ℝ, u ≤ v → u j < v j →
      (K.T x)^[n] u i < (K.T x)^[n] v i :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => K.moves hx hf hl (hr i j)
  obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨n,hn,?_⟩
  rintro u v huv ⟨j,hj⟩ i
  exact hg i j u v huv hj

end Killed
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box
end
