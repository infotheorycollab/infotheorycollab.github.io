module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.GaussAtlas
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Initial
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Reciprocity
public import Mathlib.Data.Nat.Fib.Basic

/-! Unconditional analytic upper bound. The sharper bound is separated
into a finite leaf-certificate premise and a proved infinite induction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Finset

variable {q a M : ℕ}

theorem arbitrary_sign (ha : 1 ≤ a) (hv : valid q a) (h : ℤ)
    (hh : ∃ k : ℤ, h = ↑a + k*q ∨ h = -(a:ℤ) + k*q)
    (hM : M ≤ q) (b : ℝ) :
    ∃ m ≤ a, ∃ c : ℝ, ‖gaussian M (h/q) b‖ / √q ≤
      ‖gaussian m (-(q:ℝ)/a) c‖ / √a + toll a := by
  have hq : 1 ≤ q := by unfold valid at hv;omega
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  rcases hh with ⟨k,rfl|rfl⟩
  · rw [show ((↑a+k*q : ℤ):ℝ)/q = (a:ℝ)/q+k by push_cast;field_simp,
      gaussian_translate]
    exact pairwise q a ha hv M hM _
  · rw [show ((-(a:ℤ)+k*q : ℤ):ℝ)/q = -((a:ℝ)/q)+k by push_cast;field_simp,
      gaussian_translate,gaussian_neg]
    exact pairwise q a ha hv M hM _

theorem analytic_universal (hv : valid q a) : gauss q a ≤ 3.53 :=
  analytic_gauss pairwise hv

theorem certificate_universal {T : ℕ → ℕ → Prop} (hc : Certification gauss T 2.43)
    (hv : valid q a) : gauss q a ≤ 2.43 :=
  tree_bound (gauss_recurs pairwise) hc hv

def witness (q a : ℕ) := ∑ n ∈ range q, (-1:ℂ)^n * ph (a*n*(n+1)/(2*q))

theorem witness_identity (hq : 0 < q) (a : ℕ) :
    witness q a = gaussian q (a/q) ((q+a)/(2*q)) := by
  have h0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : ph (1/2) = -1 := by
    unfold ph
    rw [show 2*π*(1/2) = π by ring]
    exact Complex.exp_pi_mul_I
  refine sum_congr rfl fun n _ => ?_
  rw [← hh,← ph_scalar, ← ph_add]
  congr 1
  field_simp
  ring

theorem witness_le (hq : 0 < q) (a : ℕ) : ‖witness q a‖/√q ≤ gauss q a := by
  rw [witness_identity hq]
  exact to_gauss le_rfl _ _

theorem fibonacci_witness (m : ℕ) (hm : 1 ≤ m) :
    let q := Nat.fib (2*m+1)
    let a := Nat.fib (2*m-1)
    valid q a ∧ ‖witness q a‖ / √q ≤ gauss q a := by
  let n := 2*m-1
  have hn : n ≠ 0 := by unfold n;omega
  have hn' : 2*m+1 = n+2 := by unfold n;omega
  have hf := Nat.fib_pos.mpr (Nat.pos_of_ne_zero hn)
  have hg := Nat.fib_mono (show n ≤ n+1 by omega)
  dsimp only
  rw [hn',Nat.fib_add_two]
  refine ⟨Or.inr ⟨hf,by change 2*Nat.fib n ≤ _;omega,?_⟩,witness_le (by omega) _⟩
  rw [Nat.add_comm]
  exact (Nat.coprime_add_self_right.mpr (Nat.fib_coprime_fib_succ n)).symm

theorem analytic_shift_bound {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Quadratic p 3.53 := analytic_shifted pairwise hp

theorem certificate_shift_bound {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {T : ℕ → ℕ → Prop} (hc : Certification gauss T 2.43) :
    Quadratic p 2.43 := certified_shifted pairwise hp hc


/-- A finite set of nodes with a stopping threshold in each of the at most
two residue classes. A node value and the first omitted child are the
only comparisons with the numerical bound at each residue. -/
structure FiniteCheck (C : ℝ) where
  nodes : Finset (ℕ × ℕ)
  upper : ℕ → ℕ → ℝ
  stop : ℕ → ℕ → ℕ → ℕ
  root : (1,0) ∈ nodes
  bound : ∀ q a, (q,a) ∈ nodes → gauss q a ≤ upper q a ∧ upper q a ≤ C
  fringe : ∀ q a, (q,a) ∈ nodes → ∀ r < q, (r = a ∨ r = q-a) →
    1 ≤ stop q a r ∧
    upper q a + toll q + tailP (stop q a r) q ≤ C ∧
    ∀ d < stop q a r, valid d q → d%q = r → (d,q) ∈ nodes

theorem finite_certifies {C : ℝ} (c : FiniteCheck C) :
    Certification gauss (fun q a => (q,a) ∈ c.nodes) C := by
  refine ⟨c.root,?_,?_⟩
  · intro q a _ h
    exact (c.bound q a h).1.trans (c.bound q a h).2
  intro q a b ha hq he ht hh
  have hr : q%a = b ∨ q%a = a-b := by
    have := Nat.mod_lt q ha
    rcases he.2 with h|h <;> omega
  obtain ⟨hs,hf,hd⟩ := c.fringe a b hh (q%a) (Nat.mod_lt q ha) hr
  have hu : c.stop a b (q%a) ≤ q :=
    le_of_not_gt fun h => ht (hd q h hq rfl)
  exact le_trans (add_le_add (add_le_add (c.bound a b hh).1 le_rfl) (tail_anti hs hu a)) hf

theorem finite_universal (c : FiniteCheck 2.43) (hv : valid q a) : gauss q a ≤ 2.43 :=
  certificate_universal (finite_certifies c) hv

theorem finite_bracket (c : FiniteCheck 2.43)
    (hw : 2.364510 ≤ ‖witness 1346269 514229‖ / √1346269) :
    2.364510 ≤ sSup {v : ℝ | ∃ q a, valid q a ∧ v = gauss q a} ∧
    sSup {v : ℝ | ∃ q a, valid q a ∧ v = gauss q a} ≤ 2.43 := by
  let S := {v : ℝ | ∃ q a, valid q a ∧ v = gauss q a}
  have hh : ∀ y ∈ S, y ≤ 2.43 := by
    rintro _ ⟨q,a,h,rfl⟩
    exact finite_universal c h
  have hv : valid 1346269 514229 := by unfold valid;decide
  have he : gauss 1346269 514229 ∈ S := ⟨_,_,hv,rfl⟩
  exact ⟨le_trans (hw.trans (witness_le (by decide) _)) (le_csSup ⟨_,hh⟩ he),csSup_le ⟨_,he⟩ hh⟩


theorem analytic_strict : sSup {v : ℝ | ∃ q a, valid q a ∧ v = gauss q a} < 3.53 := by
  apply lt_of_le_of_lt _ (by norm_num : (3.529 : ℝ) < 3.53)
  refine csSup_le ⟨gauss 1 0,1,0,Or.inl ⟨rfl,rfl⟩,rfl⟩ ?_
  rintro _ ⟨q,a,h,rfl⟩
  exact analytic_cutoff (gauss_recurs pairwise) (fun n j _ => gauss_trivial n j) h

theorem odd_endpoints (hc : Nat.Coprime q a) : Odd (a+a*q+q) := by
  have h : Even (a+1) ∨ Even (q+1) := by
    by_contra h
    have hq : 2 ∣ q := by simp only [Nat.even_iff] at h;omega
    have ha : 2 ∣ a := by simp only [Nat.even_iff] at h;omega
    exact absurd (hc.of_dvd hq ha) (by decide)
  have he : Even ((a+1)*(q+1)) := h.elim (fun ha => ha.mul_right _) (fun hq => hq.mul_left _)
  rw [show (a+1)*(q+1) = (a+a*q+q)+1 by ring,Nat.even_add] at he
  simpa using he

theorem witness_endpoint (hq : 0 < q) (hc : Nat.Coprime q a) :
    let x := (a:ℝ)/q
    let b := ((q:ℝ)+a)/(2*q)
    fracE x b 0 0 = 1/2 ∧ fracE x b q a = 1/2 ∧ E x b q a = -E x b 0 0 := by
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  intro x b
  have hl : fracE x b 0 0 = 1/2 := by unfold fracE x b;push_cast;field_simp;ring
  have hr : fracE x b q a = 1/2 := by unfold fracE x b;field_simp;ring
  obtain ⟨k,hk⟩ := odd_endpoints hc
  have hk' : (a:ℝ)+a*q+q = 2*k+1 := by exact_mod_cast hk
  have hd : valE x b q a = valE x b 0 0 + (1/2+((k:ℤ):ℝ)) := by
    have h : valE x b q a = valE x b 0 0 + ((a:ℝ)+a*q+q)/2 := by
      unfold valE x b
      push_cast
      field_simp
      ring
    rw [h,hk']
    push_cast
    ring
  have hh : ph (1/2) = -1 := by
    unfold ph
    rw [show 2*π*(1/2) = π by ring]
    exact Complex.exp_pi_mul_I
  refine ⟨hl,hr,?_⟩
  rw [E,E,hl,hr,hd,ph_add,ph_add,hh,ph_integer]
  ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
