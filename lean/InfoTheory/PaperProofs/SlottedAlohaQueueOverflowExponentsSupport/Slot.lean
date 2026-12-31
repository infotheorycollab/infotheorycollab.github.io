import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CollisionRate
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Occupation

/-! A collision slot. The event records two independent arrivals and
which user, if any, transmits alone. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
open Set Filter Topology Drift
abbrev S := ℕ × ℕ
abbrev Ω := Bool × Bool × Option Bool
variable {a b p q x y r s : ℝ}
def serve (p q : ℝ) (i j : ℕ) := if i = 0 then 0 else if j = 0 then p else p*(1-q)
def bern (p : ℝ) (u : Bool) := if u then p else 1-p
def tx (r s : ℝ) : Option Bool → ℝ
  | none => 1-r-s
  | some true => r
  | some false => s
def prob (a b p q : ℝ) (u : S) (w : Ω) :=
  bern a w.1 * bern b w.2.1 * tx (serve p q u.1 u.2) (serve q p u.2 u.1) w.2.2
def step (u : S) (w : Ω) : S :=
  (u.1-(if w.2.2 = some true then 1 else 0)+w.1.toNat,
   u.2-(if w.2.2 = some false then 1 else 0)+w.2.1.toNat)

structure Inputs (a b p q : ℝ) : Prop where
  ha : a ∈ Ioo (0:ℝ) 1
  hb : b ∈ Ioo (0:ℝ) 1
  hp : p ∈ Ioc (0:ℝ) 1
  hq : q ∈ Ioc (0:ℝ) 1

namespace Inputs
variable (h : Inputs a b p q)
include h
lemma flip : Inputs b a q p := ⟨h.hb,h.ha,h.hq,h.hp⟩

lemma busy : 0 < 1-p*(1-q)-q*(1-p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h.hp.2) (sub_nonneg.mpr h.hq.2),
    mul_pos h.hp.1 h.hq.1]

lemma service (i j : ℕ) : 0 ≤ serve p q i j := by
  unfold serve; split_ifs
  · exact le_rfl
  · exact h.hp.1.le
  exact mul_nonneg h.hp.1.le (sub_nonneg.mpr h.hq.2)

lemma failure (i j : ℕ) : 0 ≤ 1-serve p q i j-serve q p j i := by
  unfold serve
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi,hj,h.hp.2,h.hq.2,h.busy.le]

lemma nn (u : S) (w : Ω) : 0 ≤ prob a b p q u w := by
  have hb' {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (v : Bool) : 0 ≤ bern z v := by
    cases v
    · exact sub_nonneg.mpr hz.2.le
    exact hz.1.le
  apply mul_nonneg (mul_nonneg (hb' h.ha _) (hb' h.hb _))
  cases w.2.2 with
  | none => exact h.failure _ _
  | some v =>
    cases v
    · exact h.flip.service _ _
    exact h.service _ _

omit h in
lemma total (a b p q : ℝ) (u : S) : ∑ w, prob a b p q u w = 1 := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option,prob,bern,tx]
  ring

omit h in
lemma steps (u : S) (w : Ω) :
    (step u w).1 ≤ u.1 + 1 ∧ (step u w).2 ≤ u.2 + 1 ∧
    u.1 ≤ (step u w).1+1 ∧ u.2 ≤ (step u w).2+1 := by
  unfold step; simp only;split_ifs <;> cases h : w.1 <;> cases h' : w.2.1 <;> simp <;> omega

def op (H : Inputs a b p q) : Operator S where
  T := {
    toFun := fun f u => ∑ w, prob a b p q u w*f (step u w)
    map_add' := by
      intro f g;funext u
      simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro k f;funext u
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  mono := fun _ _ hl u => Finset.sum_le_sum (s:=Finset.univ) fun w _ => mul_le_mul_of_nonneg_left (hl (step u w)) (H.nn u w)
  const := by
    intro k;funext u
    change (∑ w, prob a b p q u w*k) = k
    rw [← Finset.sum_mul,total,one_mul]

lemma formula (hx : 1 ≤ x) (hy : 1 ≤ y) (u : S) :
    h.op.T (v Prod.fst Prod.snd x y) u =
      v Prod.fst Prod.snd x y u * face a b p q x y u.1 u.2 := by
  have shift (i j : ℕ) (p q : ℝ) (x : ℝ) (hx : 1 ≤ x) :
      serve p q i j * x^(i-1) = serve p q i j * x^i * x⁻¹ := by
    cases i
    · simp [serve]
    simp [pow_succ]
    have hx₀ := zero_lt_one.trans_le hx
    field_simp
  have hh : face a b p q x y u.1 u.2 = J a b (serve p q u.1 u.2) (serve q p u.2 u.1) x y := by
    unfold serve face;split_ifs <;> rfl
  rw [hh]
  change (∑ w, prob a b p q u w*v Prod.fst Prod.snd x y (step u w)) = _
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option,prob,bern,tx,step,v,pow_succ]
  unfold J M σ
  linear_combination
    (1+(x-1)*a)*(1+(y-1)*b)*y^u.2 * shift u.1 u.2 p q x hx +
    (1+(x-1)*a)*(1+(y-1)*b)*x^u.1 * shift u.2 u.1 q p y hy

lemma first : Moments h.op.T Prod.fst Prod.snd a b p q := by
  refine ⟨⟨h.ha,h.hb⟩,⟨h.hp,h.hq⟩,fun _ _ hx hy => h.formula hx hy,?_⟩
  intro f g k u
  change h.op.T (f+k • g) u = _
  rw [map_add,map_smul]; rfl

lemma second : Moments h.op.T Prod.snd Prod.fst b a q p := by
  refine ⟨⟨h.hb,h.ha⟩,⟨h.hq,h.hp⟩,?_,h.first.add⟩
  intro x y hx hy u
  have he : v (S:=S) Prod.snd Prod.fst x y = v Prod.fst Prod.snd y x := funext fun _ => mul_comm _ _
  rw [he,h.formula hy hx]
  congr 1
  unfold face J
  by_cases hu : u.1 = 0 <;> by_cases hv : u.2 = 0 <;> simp [hu,hv] <;> ring <;> simp


lemma drift (hx : 1 < x) (ht : T a b p q x) (ht' : T b a q p x) :
    ∃ V ρ B, h.op.Tight V ρ B := by
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨V,r,A,⟨hv,_,hr,ha,hd⟩,hhv⟩ := h.first.good hx ht hh
  obtain ⟨W,s,B,⟨hw,_,hs,hb,he⟩,hhw⟩ := h.second.good hx ht' hh
  refine ⟨V+W,max r s,A+B,fun i => add_nonneg (hv _) (hw _),max_lt hr hs,
    add_nonneg ha hb,?_,?_⟩
  · intro i
    rw [map_add,Pi.add_apply,Pi.add_apply]
    linarith only [hd i,he i,mul_le_mul_of_nonneg_right (le_max_left r s) (hv i),
      mul_le_mul_of_nonneg_right (le_max_right r s) (hw i)]
  intro k
  have h₁ := Real.one_lt_rpow hx hh.1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k h₁
  refine ⟨Finset.range n ×ˢ Finset.range n,?_⟩
  intro i hi
  simp only [Finset.mem_product,Finset.mem_range,not_and] at hi
  rcases lt_or_ge i.1 n with hl|hl
  · exact ((hn.le.trans (pow_le_pow_right₀ h₁.le (le_of_not_gt (hi hl)))).trans
      (hhw i)).trans (le_add_of_nonneg_left (hv i))
  exact ((hn.le.trans (pow_le_pow_right₀ h₁.le hl)).trans (hhv i)).trans
    (le_add_of_nonneg_right (hw i))

structure Law (a b p q : ℝ) where
  mass : S → ℝ
  nn : ∀ u, 0 ≤ mass u
  total : HasSum mass 1
  invariant : ∀ (f : S → ℝ) (K : ℝ), (∀ u, f u ∈ Icc 0 K) →
    HasSum (fun u => mass u * ∑ w, prob a b p q u w*f (step u w)) (∑' u, mass u*f u)

theorem existence (hx : 1 < x) (ht : T a b p q x) (ht' : T b a q p x) :
    Nonempty (Law a b p q) := by
  obtain ⟨V,ρ,B,H⟩ := h.drift hx ht ht'
  refine ⟨h.op.mass (0,0),h.op.nonneg _,h.op.total _ H,?_⟩
  intro f K hf
  have he := h.op.integral (0,0) H (h.op.monotone_test hf)
  rw [h.op.invariant _ hf,← (h.op.integral (0,0) H hf).tsum_eq] at he
  exact he

def kernel (H : Inputs a b p q) (L : Law a b p q) : Stationary S Ω where
  mass := L.mass
  nonneg := L.nn
  total := L.total
  prob := prob a b p q
  pos := H.nn
  row := fun u => (total a b p q u) ▸ hasSum_fintype _
  next := step
  invariant := by
    intro f K hf
    simp only [tsum_fintype]
    exact L.invariant f K hf

end Inputs
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
end
