import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FiniteN

/-! A symmetric at-most-one-departure channel, specified by the joint PGFs
of the independent arrivals and the two service indicators (tag and rivals).
Only those indicators enter the required conditional expectations. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology Finset
variable {N : ℕ} {Ω : Type*} {x y d : ℝ}

lemma size_rival (q : State N) (i : Fin N) : q i + size (rival q i) = size q := by
  have he (j : Fin N) : (if i = j then q i else 0) + rival q i j = q j := by
    by_cases h : i = j
    · subst j; simp [rival]
    simp [rival,h,Ne.symm h]
  simpa [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,size] using
    sum_congr (s₁:=Finset.univ) rfl (fun j _ => he j)

lemma active_rival (q : State N) (i : Fin N) : active q ≤ size (rival q i)+1 := by
  classical
  have hh (j : Fin N) : (if 0 < q j then 1 else 0) ≤
      rival q i j + (if i = j then 1 else 0) := by
    by_cases h : i = j
    · subst j; simp [rival];split <;> omega
    simp [rival,h,Ne.symm h];split <;> omega
  simpa [active,size,sum_add_distrib] using sum_le_sum (s:=Finset.univ) (fun j _ => hh j)

lemma term_eq (q : State N) (i : Fin N) (hy : 0 < y) :
    term x y q i = x^(q i)*y^(size (rival q i)) := by
  rw [term,← size_rival q i,pow_add,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hy _).ne']

def arriveTilt (a : State N) (i : Fin N) (x y : ℝ) :=
  x^(a i)*y^(size (rival a i))
def arrPGF (A : ArrivalLaw) (N : ℕ) (x y : ℝ) := A.mgf x*A.mgf y^(N-1)
def rivals (q : State N) (i : Fin N) :=
  if 0 < q i then active q-1 else active q

structure Capture (P : Stationary (State N) Ω) (A : ArrivalLaw) (μ : ℕ → ℝ) where
  arr : Ω → State N
  dep : State N → Ω → State N
  feasible : ∀ q o i, dep q o i ≤ q i
  single : ∀ q o, size (dep q o) ≤ 1
  update : ∀ q o i, P.next q o i + dep q o i = q i + arr o i
  total : ∀ q i (x y : ℝ), 0 < x → ↑x < A.radius → 0 ≤ y → ↑y < A.radius →
    HasSum (fun o => P.prob q o * arriveTilt (arr o) i x y) (arrPGF A N x y)
  tagged : ∀ q i (x y : ℝ), 0 < x → ↑x < A.radius → 0 ≤ y → ↑y < A.radius →
    HasSum (fun o => P.prob q o * arriveTilt (arr o) i x y * (dep q o i : ℝ))
      (arrPGF A N x y * (if 0 < q i then μ (active q-1) else 0))
  others : ∀ q i (x y : ℝ), 0 < x → ↑x < A.radius → 0 ≤ y → ↑y < A.radius →
    HasSum (fun o => P.prob q o * arriveTilt (arr o) i x y * (size (rival (dep q o) i) : ℝ))
      (arrPGF A N x y * (rivals q i : ℝ) * μ (active q-1))

namespace Capture
variable {P : Stationary (State N) Ω} {A : ArrivalLaw} {μ : ℕ → ℝ} (C : Capture P A μ)
include C

lemma update_rival (q : State N) (o : Ω) (i : Fin N) :
    size (rival (P.next q o) i) + size (rival (C.dep q o) i) =
      size (rival q i) + size (rival (C.arr o) i) := by
  have he := sum_congr (s₁:=Finset.univ) rfl (fun j _ => C.update q o j)
  simp only [sum_add_distrib] at he
  change size (P.next q o) + size (C.dep q o) = size q + size (C.arr o) at he
  have := C.update q o i
  have h₁ := size_rival (P.next q o) i
  have h₂ := size_rival (C.dep q o) i
  have h₃ := size_rival q i
  have h₄ := size_rival (C.arr o) i
  omega

lemma skip (q : State N) (o : Ω) (i : Fin N) :
    size (rival q i) ≤ size (rival (P.next q o) i)+1 := by
  have := C.update_rival q o i
  have := size_rival (C.dep q o) i
  have := C.single q o
  omega

lemma z_eq (hx : 0 < x) (hy : 0 < y) (q : State N) (o : Ω) (i : Fin N) :
    z P x y q i o = arriveTilt (C.arr o) i x y *
      (1 - (C.dep q o i : ℝ)*(1-x⁻¹) - (size (rival (C.dep q o) i) : ℝ)*(1-y⁻¹)) := by
  have he : term x y (P.next q o) i * (x^(C.dep q o i)*y^(size (rival (C.dep q o) i))) =
      arriveTilt (C.arr o) i x y * term x y q i := by
    rw [term_eq _ _ hy,term_eq _ _ hy,arriveTilt,mul_mul_mul_comm,← pow_add,← pow_add,
      C.update,C.update_rival,pow_add,pow_add]
    ring
  rw [z]
  have hz : 0 < term x y q i := by rw [term_eq _ _ hy];positivity
  have hd : C.dep q o i + size (rival (C.dep q o) i) ≤ 1 :=
    (size_rival _ i).trans_le (C.single q o)
  have hh : (C.dep q o i = 0 ∧ size (rival (C.dep q o) i) = 0) ∨
      (C.dep q o i = 1 ∧ size (rival (C.dep q o) i) = 0) ∨
      (C.dep q o i = 0 ∧ size (rival (C.dep q o) i) = 1) := by omega
  rcases hh with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] at he ⊢ <;>
    norm_num at he ⊢ <;> field_simp <;> linarith


lemma faces (hx : 0 < x) (hy : 0 < y) (hr : ↑x < A.radius) (hr' : ↑y < A.radius) :
    Faces P x y (fun m => phi1mCapture A N m (μ m) x y)
      (fun m => arrPGF A N x y * (1 - m * μ (m-1) * (1-y⁻¹))) := by
  intro q i
  have ht := C.total q i x y hx hr hy.le hr'
  have hi := C.tagged q i x y hx hr hy.le hr'
  have hj := C.others q i x y hx hr hy.le hr'
  convert (ht.sub (hi.mul_right (1-x⁻¹))).sub (hj.mul_right (1-y⁻¹)) using 1
  · funext o
    change P.prob q o * z P x y q i o = _
    rw [C.z_eq hx hy]
    ring
  by_cases h : 0 < q i <;> simp [h,rivals,arrPGF,phi1mCapture] <;> ring

lemma empty_arr {q : State N} {i : Fin N} {o : Ω} (hi : 0 < q i)
    (he : size (rival (P.next q o) i) = 0) :
    size (rival (C.arr o) i) = 0 ∧
    (active q-1 = 0 ∨
      (active q-1 = 1 ∧ size (rival (C.dep q o) i) = 1 ∧ C.dep q o i = 0)) := by
  have ht := C.update_rival q o i
  have hs := C.single q o
  have hm := size_rival (C.dep q o) i
  have ha := active_rival q i
  have hl : size (rival (C.dep q o) i) ≤ size (rival q i) := by
    apply sum_le_sum
    intro j _
    by_cases h : j = i
    · simp [h,rival]
    simpa [rival,h] using C.feasible q o j
  omega

omit C in
lemma pgf_zero (A : ArrivalLaw) : A.mgf 0 = A.p0 := by
  rw [ArrivalLaw.mgf,tsum_eq_single 0]
  · simp [ArrivalLaw.p0]
  intro j hj
  simp [zero_pow hj]

lemma clear (hx : y < x) (hy : 1 ≤ y) (hr : ↑x < A.radius) (q : State N)
    (i : Fin N) (hi : 0 < q i) {p : ℝ} (hp : μ = collisionMu p) :
    marked P x y q i ≤ Clearing A N p x y (active q-1) := by
  subst μ
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans hx
  have hz := lt_trans (WithTop.coe_lt_coe.mpr (show (0:ℝ)<1 from one_pos)) A.one_lt_radius
  have ht := C.total q i x 0 hx' hr le_rfl hz
  have h₁ := C.tagged q i x 0 hx' hr le_rfl hz
  have h₂ := C.others q i x 0 hx' hr le_rfl hz
  have hn (o : Ω) : 0 ≤ P.prob q o*z P x y q i o*empty (P.next q o) i :=
    mul_nonneg (mul_nonneg (P.pos _ _) (div_pos (term_pos hx hy _ _) (term_pos hx hy _ _)).le)
      (empty_mem _ _).1
  have aux (f : Ω → ℝ) (hf : HasSum f (Clearing A N p x y (active q-1)))
      (hl : ∀ o, P.prob q o*z P x y q i o*empty (P.next q o) i ≤ f o) :
      marked P x y q i ≤ Clearing A N p x y (active q-1) :=
    hasSum_le hl (Summable.of_nonneg_of_le hn hl hf.summable).hasSum hf
  by_cases h : active q-1 = 0
  · refine aux (fun o => P.prob q o * arriveTilt (C.arr o) i x 0 -
      P.prob q o * arriveTilt (C.arr o) i x 0 * (C.dep q o i : ℝ) * (1-x⁻¹)) ?_ ?_
    · convert ht.sub (h₁.mul_right (1-x⁻¹)) using 1
      simp [hi,h,Clearing,arrPGF,pgf_zero,collisionMu,phiStay]
      ring
    intro o
    have hd : C.dep q o i ≤ 1 := by
      have := C.single q o
      have := size_rival (C.dep q o) i
      omega
    have hv : 0 ≤ P.prob q o * arriveTilt (C.arr o) i x 0 := by
      unfold arriveTilt
      have := P.pos q o; positivity
    rw [empty]
    split
    · rename_i he
      obtain ⟨he',_⟩ := C.empty_arr hi he
      rw [C.z_eq hx' hy',arriveTilt,arriveTilt,he',pow_zero,pow_zero]
      have he'' : size (rival (C.dep q o) i) = 0 := by
        have := C.update_rival q o i
        by_contra! hh
        have := two_active hi (show 0 < size (rival q i) by omega)
        omega
      rw [he'']
      exact le_of_eq (by push_cast;ring)
    rw [mul_zero]
    have hr' : (C.dep q o i : ℝ)*(1-x⁻¹) ≤ 1 :=
      mul_le_one₀ (by exact_mod_cast hd) (by linarith [inv_lt_one_of_one_lt₀ (hy.trans_lt hx)])
        (sub_le_self _ (inv_pos.mpr hx').le)
    nlinarith [mul_le_mul_of_nonneg_left hr' hv]
  by_cases h' : active q-1 = 1
  · refine aux (fun o => P.prob q o * arriveTilt (C.arr o) i x 0 *
      (size (rival (C.dep q o) i) : ℝ) / y) ?_ ?_
    · convert h₂.div_const y using 1
      simp [hi,h',Clearing,arrPGF,pgf_zero,collisionMu,rivals]
      ring
    intro o
    rw [empty]
    split
    · rename_i he
      obtain ⟨he',he''⟩ := C.empty_arr hi he
      obtain ⟨_,hu,hv⟩ := he''.resolve_left h
      rw [C.z_eq hx' hy',arriveTilt,arriveTilt,he',pow_zero,pow_zero,hu,hv]
      exact le_of_eq (by push_cast;ring)
    rw [mul_zero]
    unfold arriveTilt
    have := P.pos q o
    positivity
  refine aux (fun _ => 0) (by simp [Clearing,h,h']) ?_
  intro o
  rw [empty,ite_eq_right (show size (rival (P.next q o) i) ≠ 0 from fun he =>
    h' (((C.empty_arr hi he).2.resolve_left h).1)),mul_zero]

end Capture
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
