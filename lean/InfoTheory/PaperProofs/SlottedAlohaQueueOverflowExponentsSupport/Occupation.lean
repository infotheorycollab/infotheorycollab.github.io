import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Drift
import Mathlib.Topology.Ultrafilter

/-! A constructive drift criterion for existence. The Cesàro averages have
a common ultrafilter limit on bounded positive tests. A Lyapunov function
with finite sublevels proves that the limit is countably additive. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Filter Topology Finset
variable {S : Type*}

structure Operator (S : Type*) where
  T : (S → ℝ) →ₗ[ℝ] S → ℝ
  mono : Monotone T
  const : ∀ r : ℝ, T (fun _ => r) = fun _ => r

namespace Operator
variable (P : Operator S) (u : S) {f V : S → ℝ} {B ρ K : ℝ}

def walk : ℕ → ((S → ℝ) →ₗ[ℝ] ℝ)
  | 0 => LinearMap.proj u
  | n+1 => (walk n).comp P.T

lemma walk_mono (n : ℕ) : Monotone (P.walk u n) := by
  induction n with
  | zero => exact fun _ _ h => h u
  | succ n ih => exact fun _ _ h => ih (P.mono h)

lemma walk_const (n : ℕ) (r : ℝ) : P.walk u n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,LinearMap.comp_apply,P.const,ih]

lemma walk_bound (n : ℕ) (hf : ∀ i, f i ∈ Icc 0 K) : P.walk u n f ∈ Icc 0 K := by
  exact ⟨(P.walk_const u n 0).symm.trans_le (P.walk_mono u n (fun i => (hf i).1)),
    (P.walk_mono u n (fun i => (hf i).2)).trans_eq (P.walk_const u n K)⟩

def avg (n : ℕ) : (S → ℝ) →ₗ[ℝ] ℝ :=
  ((n:ℝ)+1)⁻¹ • (∑ i ∈ range (n+1), P.walk u i)

lemma avg_apply (n : ℕ) (g : S → ℝ) :
    P.avg u n g = ((n:ℝ)+1)⁻¹ * ∑ i ∈ range (n+1), P.walk u i g := by
  simp [avg,LinearMap.sum_apply]

lemma avg_const (n : ℕ) (r : ℝ) : P.avg u n (fun _ => r) = r := by
  simp [avg_apply,walk_const]
  field_simp

lemma avg_mono (n : ℕ) : Monotone (P.avg u n) := by
  intro f g h
  rw [avg_apply,avg_apply]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => P.walk_mono u i h) (by positivity)

lemma avg_bound (n : ℕ) (hf : ∀ i, f i ∈ Icc 0 K) : P.avg u n f ∈ Icc 0 K := by
  exact ⟨(P.avg_const u n 0).symm.trans_le (P.avg_mono u n (fun i => (hf i).1)),
    (P.avg_mono u n (fun i => (hf i).2)).trans_eq (P.avg_const u n K)⟩

lemma shift (n : ℕ) (f : S → ℝ) :
    P.avg u n (P.T f) - P.avg u n f =
      ((n:ℝ)+1)⁻¹ * (P.walk u (n+1) f - f u) := by
  rw [avg_apply,avg_apply,← mul_sub,← sum_sub_distrib]
  congr 1
  exact sum_range_sub (fun i => P.walk u i f) (n+1)

lemma average_drift (hV : ∀ i, 0 ≤ V i) (hρ : ρ < 1) (hB : 0 ≤ B)
    (hd : ∀ i, P.T V i ≤ ρ*V i+B) (n : ℕ) :
    P.avg u n V ≤ (V u+B)/(1-ρ) := by
  have ht : P.T V ≤ ρ • V + (fun _ => B) := hd
  have hm := P.avg_mono u n ht
  rw [map_add,map_smul,smul_eq_mul,avg_const] at hm
  have hw := P.walk_mono u (n+1) (show (fun _ => (0:ℝ)) ≤ V from hV)
  rw [walk_const] at hw
  have hs := P.shift u n V
  have ha : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hl := mul_le_of_le_one_left (hV u) ha
  rw [le_div_iff₀ (sub_pos.mpr hρ)]
  linarith only [hm,hs,hl,mul_nonneg (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity) hw]

def U := Ultrafilter.of (atTop : Filter ℕ)
def m (f : S → ℝ) := limUnder (U : Filter ℕ) (fun n => P.avg u n f)

lemma limit (hf : ∀ i, f i ∈ Icc 0 K) :
    Tendsto (fun n => P.avg u n f) (U : Filter ℕ) (𝓝 (P.m u f)) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun n => P.avg u n f)) (Ultrafilter.mem_map.mpr
      (show {n | P.avg u n f ∈ Icc 0 K} ∈ U from
        Filter.Eventually.of_forall fun n => P.avg_bound u n hf))
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩


lemma monotone_test (hf : ∀ i, f i ∈ Icc 0 K) : ∀ i, P.T f i ∈ Icc 0 K := by
  have h₁ := P.mono (show (fun _ => (0:ℝ)) ≤ f from fun i => (hf i).1)
  have h₂ := P.mono (show f ≤ fun _ => K from fun i => (hf i).2)
  rw [P.const] at h₁ h₂
  exact fun i => ⟨h₁ i,h₂ i⟩

lemma invariant (hf : ∀ i, f i ∈ Icc 0 K) : P.m u (P.T f) = P.m u f := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹*K) (U : Filter ℕ) (𝓝 0) := by
    simpa [one_div,U] using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mono_left
      (Ultrafilter.of_le atTop)).mul_const K)
  have ht := (P.limit u (P.monotone_test hf)).sub (P.limit u hf)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  have h : Tendsto (fun n : ℕ => -(((n:ℝ)+1)⁻¹*K)) (U : Filter ℕ) (𝓝 0) := by
    simpa using hi.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h hi ?_ ?_
  · intro n
    dsimp only; rw [P.shift,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [(P.walk_bound u (n+1) hf).1,(hf u).2])
      (by positivity)
  intro n
  dsimp only; rw [P.shift]
  exact mul_le_mul_of_nonneg_left (by linarith [(P.walk_bound u (n+1) hf).2,(hf u).1])
    (by positivity)

open scoped Classical
def atom (v : S) (s : S) : ℝ := if v = s then 1 else 0
def mass (v : S) := P.m u (atom v)

lemma atom_mem (v : S) : ∀ s, atom v s ∈ Icc (0:ℝ) 1 := by
  intro s; unfold atom; split <;> simp

lemma nonneg (v : S) : 0 ≤ P.mass u v :=
  ge_of_tendsto (P.limit u (atom_mem v)) (Eventually.of_forall
    (fun n => (P.avg_bound u n (atom_mem v)).1))

def truncate (A : Finset S) (f : S → ℝ) := ∑ v ∈ A, f v • atom v

lemma eval (A : Finset S) (s : S) :
    truncate A f s = if s ∈ A then f s else 0 := by
  simp [truncate,Finset.sum_apply,atom]

lemma finite_limit (A : Finset S) (f : S → ℝ) :
    Tendsto (fun n => P.avg u n (truncate A f)) (U : Filter ℕ)
      (𝓝 (∑ v ∈ A, P.mass u v * f v)) := by
  simpa [truncate,map_sum,map_smul,smul_eq_mul,mul_comm,mass] using
    (tendsto_finsetSum A (fun v _ => (P.limit u (atom_mem v)).const_mul (f v)))

structure Tight (P : Operator S) (V : S → ℝ) (ρ B : ℝ) : Prop where
  nn : ∀ i, 0 ≤ V i
  rate : ρ < 1
  off : 0 ≤ B
  drift : ∀ i, P.T V i ≤ ρ*V i+B
  levels : ∀ k : ℝ, ∃ A : Finset S, ∀ i ∉ A, k ≤ V i

lemma integral (h : P.Tight V ρ B) (hf : ∀ i, f i ∈ Icc 0 K) :
    HasSum (fun v => P.mass u v * f v) (P.m u f) := by
  have h₀ (v : S) := mul_nonneg (P.nonneg u v) (hf v).1
  have hb (A : Finset S) : ∑ v ∈ A, P.mass u v * f v ≤ P.m u f := by
    refine le_of_tendsto_of_tendsto' (P.finite_limit u A f) (P.limit u hf) fun n =>
      P.avg_mono u n (fun v => ?_)
    rw [eval]
    split
    · exact le_rfl
    exact (hf v).1
  have hs := summable_of_sum_le h₀ hb
  suffices (∑' v, P.mass u v*f v) = P.m u f by rw [← this]; exact hs.hasSum
  refine le_antisymm (hs.tsum_le_of_sum_le hb) ?_
  by_contra! hn
  let D := (V u+B)/(1-ρ)
  have hD := div_nonneg (add_nonneg (h.nn u) h.off) (sub_nonneg.mpr h.rate.le)
  let ε := (P.m u f - ∑' v, P.mass u v*f v)/(D+1)
  have hd : 0 < D+1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  have he : 0 < ε := div_pos (sub_pos.mpr hn) hd
  obtain ⟨A,hA⟩ := h.levels (K/ε)
  have hm : f ≤ truncate A f + ε • V := by
    intro v
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval]
    split
    · exact le_add_of_nonneg_right (mul_nonneg he.le (h.nn v))
    rename_i hv
    rw [zero_add,mul_comm]
    exact (hf v).2.trans ((div_le_iff₀ he).mp (hA _ hv))
  have hx : P.m u f ≤ ∑ v ∈ A, P.mass u v*f v + ε*D := by
    refine le_of_tendsto_of_tendsto' (P.limit u hf)
      ((P.finite_limit u A f).add tendsto_const_nhds) fun n => ?_
    have hh := P.avg_mono u n hm
    rw [map_add,map_smul,smul_eq_mul] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (P.average_drift u h.nn h.rate h.off h.drift n) he.le))
  have ht := hs.sum_le_tsum A (fun i _ => h₀ i)
  have hid : ε*(D+1) = P.m u f - ∑' v, P.mass u v*f v := div_mul_cancel₀ _ hd.ne'
  linarith only [hx,ht,hid,he]

lemma total (h : P.Tight V ρ B) : HasSum (P.mass u) 1 := by
  have hc (s : S) : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hl := P.limit u (f:=fun _ => 1) hc
  simp only [avg_const] at hl
  have he := tendsto_nhds_unique hl tendsto_const_nhds
  simpa only [mul_one,he] using P.integral u h (f:=fun _ => 1) hc

end Operator
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
