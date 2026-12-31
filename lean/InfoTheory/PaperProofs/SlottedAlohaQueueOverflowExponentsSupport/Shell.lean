import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Drift
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.BoundaryBumpAndShell

/-! From positive finite modifications of the exponential witness to
stationary tails. Active terms can depend on the whole rival configuration. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology
variable {N : ℕ} {Ω : Type*} {x y : ℝ}
variable (P : Stationary (State N) Ω)

theorem weighted_bound (i : Fin N) (hx : y < x) (hy : 1 ≤ y)
    (W : State N → Fin N → ℝ) (hw : ∀ q j, term x y q j ≤ W q j)
    {R M : ℝ} (hr₀ : 0 ≤ R) (hR : R < 1) (hm₀ : 0 ≤ M)
    (rows : ∀ q j, Summable (fun o => P.prob q o * W (P.next q o) j) ∧
      (∑' o, P.prob q o * W (P.next q o) j) ≤ R*W q j + M*y^(size q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.tail (fun q => q i) n ≤ C*x^(-(n:ℝ)) := by
  obtain ⟨K,hK⟩ := thm8_part1_lyapunov_contraction (N:=N) hx hy hR hm₀
  let B := (N:ℝ)*M*y^(N*K)
  let U := fun q => ∑ j, W q j
  have hy₀ := zero_lt_one.trans_le hy
  have hx₀ := hy₀.trans hx
  have hb : 0 ≤ B := by unfold B; positivity
  have hu (q : State N) : V x y q ≤ U q := Finset.sum_le_sum fun j _ => hw q j
  have hv (q : State N) : 0 ≤ U q :=
    (pow_pos hx₀ _).le.trans ((dominates hx hy q i).trans (hu q))
  suffices hd : P.DriftBound U ((1+R)/2) B from
    ⟨B/(1-(1+R)/2),div_nonneg hb (by linarith),
    fun n => (P.markov hd (hy.trans_lt hx) (fun q => q i)
      (fun q => (dominates hx hy q i).trans (hu q)) n).2⟩
  refine ⟨hv,by linarith,by linarith,hb,?_⟩
  intro q
  have hs := hasSum_sum (s:=Finset.univ) (fun j _ => (rows q j).1.hasSum)
  simp only [← Finset.mul_sum] at hs
  refine ⟨hs.summable,hs.tsum_eq.trans_le ?_⟩
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (rows q j).2)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  change R*U q + (N:ℝ)*M*y^(size q) ≤ _
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) q
    ⟨i,Finset.mem_univ _⟩
  rcases le_total K (q j) with hj₀|hj₀
  · have hid : (N:ℝ)*M*y^(size q) = (N:ℝ)*M*(y/x)^(q j)*term x y q j := by
      unfold term
      rw [div_pow,div_pow]
      field_simp
    have ha' := mul_le_mul_of_nonneg_right (hK _ hj₀) (term_pos hx hy q j).le
    rw [← hid] at ha'
    linarith only [ha',hb,mul_le_mul_of_nonneg_left ((term_le hx hy q j).trans (hu q))
      (show 0 ≤ (1-R)/2 by linarith)]
  have hg : size q ≤ N*K := by
    have hl := Finset.sum_le_sum (s:=Finset.univ) (fun k hk => (hj k hk).trans hj₀)
    simpa [size] using hl
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hv q))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hg) (by positivity))

def rival (q : State N) (i : Fin N) : State N := Function.update q i 0

lemma finite_ball (N L : ℕ) : Set.Finite {q : State N | size q ≤ L} := by
  refine (Set.finite_range (fun f : Fin N → Fin (L+1) => fun i => (f i).val)).subset ?_
  intro q h
  have hu (j : Fin N) : q j ≤ L :=
    le_trans (Finset.single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h
  exact ⟨fun j => ⟨q j,Nat.lt_succ_of_le (hu j)⟩,rfl⟩

lemma bounded_ball (N L : ℕ) (f : Fin N → State N → ℝ) (d : ℝ)
    (h : ∀ i q, size q ≤ L → f i q < d) :
    ∃ c < d, ∀ i q, size q ≤ L → f i q ≤ c := by
  classical
  let t := (Set.finite_univ (α:=Fin N)).prod (finite_ball N L)
  by_cases he : t.toFinset.Nonempty
  · obtain ⟨⟨i,q⟩,hq,hmax⟩ := Finset.exists_max_image t.toFinset (Function.uncurry f) he
    refine ⟨f i q,h _ _ (t.mem_toFinset.mp hq).2,fun j r hr => ?_⟩
    exact hmax (j,r) (t.mem_toFinset.mpr ⟨Set.mem_univ _,hr⟩)
  refine ⟨d-1,by linarith,fun j r hr => ?_⟩
  exact False.elim (he ⟨(j,r),t.mem_toFinset.mpr ⟨Set.mem_univ _,hr⟩⟩)


lemma sandwich (f : Fin N → State N → ℝ) (L : ℕ)
    (hp : ∀ j q, 0 < f j q) (hout : ∀ j q, L ≤ size q → f j q = 1) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ j q, k ≤ f j q ∧ f j q ≤ C := by
  obtain ⟨c,hc,hl⟩ := bounded_ball N L (fun j q => -f j q) 0
    (fun j q _ => neg_neg_of_pos (hp j q))
  obtain ⟨d,hd,hu⟩ := bounded_ball N L (fun j q => -(f j q)⁻¹) 0
    (fun j q _ => neg_neg_of_pos (inv_pos.mpr (hp j q)))
  refine ⟨min 1 (-c),max 1 (-d)⁻¹,lt_min one_pos (by linarith),
    one_pos.trans_le (le_max_left _ _),fun j q => ?_⟩
  rcases le_total L (size q) with h|h
  · rw [hout j q h]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  refine ⟨(min_le_right _ _).trans (by linarith [hl j q h]),le_trans ?_ (le_max_right _ _)⟩
  rw [le_inv_comm₀ (hp j q) (by linarith)]
  linarith [hu j q h]

def twist (f : Fin N → State N → ℝ) (x y : ℝ) (q : State N) (j : Fin N) :=
  term x y q j * f j (rival q j)

variable {a b : ℕ → ℝ}

lemma term_sum (hx : y < x) (hy : 1 ≤ y) (hf : Faces P x y a b)
    (q : State N) (i : Fin N) :
    HasSum (fun o => P.prob q o * term x y (P.next q o) i)
      ((if 0 < q i then a (active q - 1) else b (active q)) * term x y q i) := by
  convert (hf q i).mul_right (term x y q i) using 1
  funext o
  rw [mul_assoc,div_mul_cancel₀ _ (term_pos hx hy q i).ne']

theorem finite_modification (i : Fin N) (hx : y < x) (hy : 1 ≤ y)
    (hf : Faces P x y a b) {f : Fin N → State N → ℝ} {L : ℕ}
    (hp : ∀ j q, 0 < f j q) (hout : ∀ j q, L ≤ size q → f j q = 1)
    {R : ℝ} (hr : 0 ≤ R) (hr' : R < 1)
    (hact : ∀ q j, 0 < q j → P.mean (fun t => twist f x y t j) q ≤ R*twist f x y q j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.tail (fun q => q i) n ≤ C*x^(-(n:ℝ)) := by
  obtain ⟨k,C,hk,hC,hw⟩ := sandwich f L hp hout
  obtain ⟨m,_,hm'⟩ := Finset.exists_max_image (Finset.range (N+1)) b
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let M := max 0 (b m)
  have hm : 0 ≤ M := le_max_left _ _
  have hy' := zero_lt_one.trans_le hy
  let W := fun q j => twist f x y q j / k
  have hW (q : State N) (j : Fin N) : term x y q j ≤ W q j := by
    unfold W twist
    rw [le_div_iff₀ hk]
    exact mul_le_mul_of_nonneg_left (hw _ _).1 (term_pos hx hy _ _).le
  refine weighted_bound P i hx hy W hW hr hr' (M:=M*C/k) (by positivity) ?_
  intro q j
  have hs := (term_sum P hx hy hf q j).mul_right C
  have hu (o : Ω) : P.prob q o * twist f x y (P.next q o) j ≤
      P.prob q o * term x y (P.next q o) j * C := by
    unfold twist
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw _ _).2 (mul_nonneg (P.pos _ _) (term_pos hx hy _ _).le)
  have ht := Summable.of_nonneg_of_le (fun o =>
    mul_nonneg (P.pos _ _) (mul_nonneg (term_pos hx hy _ _).le (hp j (rival (P.next q o) j)).le))
    hu hs.summable
  simp only [W,← mul_div_assoc,tsum_div_const]
  refine ⟨ht.div_const k,?_⟩
  by_cases hj : 0 < q j
  · exact (div_le_div_of_nonneg_right (hact q j hj) hk.le).trans
      (le_add_of_nonneg_right (by positivity))
  rw [mul_div_assoc R]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hr ((term_pos hx hy q j).le.trans (hW q j))))
  have ha : active q ≤ N := (Finset.card_filter_le _ _).trans (by simp)
  have hb : b (active q) ≤ M :=
    (hm' _ (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have ht' := (ht.tsum_le_tsum hu hs.summable).trans_eq hs.tsum_eq
  rw [if_neg hj,show term x y q j = y^(size q) by simp [term,show q j = 0 by omega]] at ht'
  rw [div_mul_eq_mul_div,mul_right_comm M]
  exact div_le_div_of_nonneg_right (ht'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) hC.le)) hk.le


lemma two_active {q : State N} {j : Fin N} (hj : 0 < q j) (h : 0 < size (rival q j)) :
    2 ≤ active q := by
  classical
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ Finset.univ, 0 < rival q j k := by
    by_contra! hh
    exact (ne_of_gt h) (Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (hh k hk))
  have hne : k ≠ j := by rintro rfl; simp [rival] at hk'
  simp [rival,hne] at hk'
  have hs : ({k,j} : Finset (Fin N)) ⊆ Finset.univ.filter (fun i => 0 < q i) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [hj,hk']
  simpa [active,hne] using Finset.card_le_card hs

/-- The local row test is the tilted transfer ratio in a finite ball.
The modifier is h divided by the reference exponential. -/
theorem shell_bound (i : Fin N) (hx : y < x) (hy : 1 ≤ y)
    (hf : Faces P x y a b) {f g : Fin N → State N → ℝ} {L : ℕ}
    (hp : ∀ j q, 0 < f j q) (hout : ∀ j q, L ≤ size q → f j q = 1)
    (skip : ∀ q o j, size (rival q j) ≤ size (rival (P.next q o) j)+1)
    (inner : ∀ q j, 0 < q j → size (rival q j) ≤ L →
      P.mean (fun t => twist f x y t j) q = g j (rival q j) * twist f x y q j)
    (test : ∀ j q, size q ≤ L → g j q < 1)
    {r : ℝ} (hr : r < 1) (outer : ∀ m, 1 ≤ m → m ≤ N-1 → a m ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, P.tail (fun q => q i) n ≤ C*x^(-(n:ℝ)) := by
  obtain ⟨c,hc,hg⟩ := bounded_ball N L g 1 test
  let R := max 0 (max c r)
  refine finite_modification P i hx hy hf hp hout (R:=R) (le_max_left _ _)
    (max_lt one_pos (max_lt hc hr)) ?_
  intro q j hj
  rcases le_or_gt (size (rival q j)) L with hl|hl
  · rw [inner q j hj hl]
    exact mul_le_mul_of_nonneg_right
      ((hg _ _ hl).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (mul_nonneg (term_pos hx hy _ _).le (hp _ _).le)
  have he (t : State N) (ht : L ≤ size (rival t j)) : twist f x y t j = term x y t j := by
    rw [twist,hout _ _ ht,mul_one]
  have he' (o : Ω) : twist f x y (P.next q o) j = term x y (P.next q o) j :=
    he _ (by have := skip q o j;omega)
  unfold Stationary.mean
  simp only [he',he q hl.le]
  have hs := (term_sum P hx hy hf q j).tsum_eq
  rw [if_pos hj] at hs
  have ha := two_active hj (by omega)
  have hn : active q ≤ N := (Finset.card_filter_le _ _).trans (by simp)
  exact hs.trans_le (mul_le_mul_of_nonneg_right
    ((outer _ (by omega) (by omega)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (term_pos hx hy q j).le)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
