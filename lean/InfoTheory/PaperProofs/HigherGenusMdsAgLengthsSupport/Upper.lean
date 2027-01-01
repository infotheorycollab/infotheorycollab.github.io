module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Spectrum
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fejer
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical

variable {g k M n : ℕ} {r : ℝ}

def lead (g : ℕ) := ((g:ℝ)-1)/cos (π/(g:ℝ))

def scale (g M : ℕ) := (M:ℝ)*(2+2*(g:ℝ))
def residual (g : ℕ) := scale g (g-2) * (2 * weilFactor g^(g-1)) / cos (π/(g:ℝ))

structure Large (g : ℕ) (r : ℝ) : Prop where
  unit : 1 ≤ r
  genus : 2*(g:ℝ) ≤ r
  size : 2*loss g ≤ r

lemma Large.pos (h : Large g r) : 0 < r := lt_of_lt_of_le one_pos h.unit

lemma weilFactor_pos (hg : 2 ≤ g) : 0 < weilFactor g := by
  unfold weilFactor
  have : (2:ℝ) ≤ g := by exact_mod_cast hg
  linarith

lemma angle_shift (hg : 2 ≤ g) : angle (g-2) = π/(g:ℝ) := by
  rw [angle, Nat.cast_sub hg, Nat.cast_ofNat, sub_add_cancel]

lemma cos_pos (hg : 3 ≤ g) : 0 < cos (π/(g:ℝ)) := by
  rw [← angle_shift (show 2 ≤ g by omega), ← corr_first]
  exact (corr_bound _ _ (by omega)).1

lemma lead_one (hg : 3 ≤ g) : 1 ≤ lead g := by
  rw [lead, le_div_iff₀ (cos_pos hg)]
  have : (3:ℝ) ≤ g := by exact_mod_cast hg
  linarith [cos_le_one (π/(g:ℝ))]

lemma residual_nonneg (hg : 3 ≤ g) : 0 ≤ residual g := by
  have := cos_pos hg
  have := weilFactor_pos (g := g) (by omega)
  unfold residual scale
  positivity

lemma correction_bound (hr : 1 ≤ r) (g M : ℕ) (c : ℕ → ℝ) (hc : ∀ m < M, c (m+1) ≤ 1) :
    correction r g c M ≤ scale g M * r^(M+1) := by
  have hr' : 0 < r := by linarith
  have h (m : ℕ) (hm : m ∈ range M) :
      c (m+1) * (r^(m+2) + 1/r^m + 2*g*r) ≤ (2+2*(g:ℝ))*r^(M+1) := by
    have h' := mem_range.mp hm
    refine (mul_le_of_le_one_left (by positivity) (hc m h')).trans ?_
    have hi : 1/r^m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hr)
    have hl : r ≤ r^(M+1) := by simpa using pow_le_pow_right₀ hr (Nat.le_add_left 1 M)
    nlinarith [pow_le_pow_right₀ hr (show m+2 ≤ M+1 by omega),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) g)]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, scale, mul_assoc]

lemma half_loss (h : Large g r) : 1/2 ≤ 1 - loss g/r := by
  have := (div_le_iff₀ h.pos).mpr (show loss g ≤ 1/2*r by linarith [h.size])
  linarith

variable {ι G : Type*} [Fintype ι] [Group G] [Fintype G] {e : ι → G →* Circle}

lemma spectrum_size (D : CodeData e r g k) (hg : 2 ≤ g) (hr : Large g r) :
    r^(g-1) ≤ (2 * weilFactor g^(g-1)) * (near e (threshold g (Fintype.card ι) k r)).card := by
  have h := (div_le_iff₀ (pow_pos (weilFactor_pos hg) _)).mp
    (spectrum_lower D hg hr.unit hr.genus)
  nlinarith [mul_le_mul_of_nonneg_right (half_loss hr) (pow_nonneg hr.pos.le (g-1))]

omit [Fintype G] in
lemma fejer_bound [Nonempty ι] {β : Type*} [Fintype β] [Nonempty β]
    (D : TraceData e r g) (hg : 1 ≤ g) (hr : 1 ≤ r) (hM : 1 ≤ M) (t : β ↪ G)
    {R : ℝ} (h : ∀ b, deficit e (t b) ≤ R) :
    (Fintype.card ι:ℝ) - 4*R ≤ (g-1:ℝ)/cos (angle M) * r +
      scale g M * r^(M+1) / (cos (angle M) * Fintype.card β) := by
  obtain ⟨_,hb,hn,h1,_⟩ := fejer M
  have hc := (hb 1 hM).1
  let c := corr (weight M) M
  have hf := master_formula D (by linarith) hg t h hM
    (c := c) (fun m hm => (hb _ hm).1.le) hc hn
  have hp : 0 < cos (angle M) := h1 ▸ hc
  change c 1 = _ at h1
  rw [h1] at hf
  apply hf.trans
  apply add_le_add
  · have : 0 ≤ (g:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hg)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_of_le_one_right (by positivity) (by simp)
  · exact div_le_div_of_nonneg_right (correction_bound hr g M c (fun m hm => (hb _ hm).2))
      (by positivity)

/-- Stronger un-divided form of Theorem 1. This holds even at small h. -/
theorem threshold_upper (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r) :
    (Fintype.card ι:ℝ) - 4 * threshold g (Fintype.card ι) k r ≤ lead g * r + residual g := by
  let L := threshold g (Fintype.card ι) k r
  let T := near e L
  let : Nonempty ι := ⟨D.start⟩
  let : Nonempty ↥T := ⟨⟨1, near_one e (threshold_nonneg hr.unit _ _ _)⟩⟩
  have ht : 0 < (T.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1, near_one e (threshold_nonneg hr.unit _ _ _)⟩
  have hf := fejer_bound D.toTraceData (by omega) hr.unit (M := g-2) (by omega)
    (Function.Embedding.subtype (· ∈ T)) (R := L) (fun b => (mem_filter.mp b.2).2)
  rw [angle_shift (by omega), show g-2+1 = g-1 by omega, Fintype.card_coe] at hf
  refine hf.trans (add_le_add le_rfl ?_)
  have hc := cos_pos hg
  have hs := spectrum_size D (by omega) hr
  rw [div_le_iff₀ (by positivity), residual]
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ scale g (g-2) by unfold scale; positivity)).trans_eq ?_
  change _ * (_ * (T.card:ℝ)) = _
  field_simp

def penalty (g n k : ℕ) (r : ℝ) : ℝ :=
  4*((g:ℝ)+5)*Real.log (r^2)/(min k (n-k):ℕ)

lemma threshold_eq (g n k : ℕ) (r : ℝ) : 4*threshold g n k r = penalty g n k r*n := by
  unfold threshold penalty
  ring

/-- Theorem 1, equation (19), with explicit genus-only residual. -/
theorem explicit_formula (D : CodeData e r g k) (hg : 4 ≤ g) (hr : Large g r)
    (hh : 4*((g:ℝ)+5)*Real.log (r^2) < (min k (Fintype.card ι-k):ℕ)) :
    (Fintype.card ι:ℝ) ≤ (1-penalty g (Fintype.card ι) k r)⁻¹ * (lead g * r + residual g) := by
  have hd : 0 < (min k (Fintype.card ι-k):ℕ) := lt_min D.dimension (Nat.sub_pos_of_lt D.codimension)
  have hp : 0 < 1-penalty g (Fintype.card ι) k r :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hh)
  have h := threshold_upper D (by omega) hr
  rw [threshold_eq] at h
  rw [le_inv_mul_iff₀ hp]
  linarith

/-- Growing-dimension estimate, explicit once the logarithmic penalty is at most 1/2. -/
theorem growing (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r)
    (hh : penalty g (Fintype.card ι) k r ≤ 1/2) :
    (Fintype.card ι:ℝ) ≤ lead g * r + 2 * (penalty g (Fintype.card ι) k r * (lead g * r)
      + residual g) := by
  have h := threshold_upper D hg hr
  rw [threshold_eq] at h
  by_cases he : (Fintype.card ι:ℝ) ≤ lead g * r
  · have hp : 0 ≤ penalty g (Fintype.card ι) k r := by
      have := Real.log_nonneg (one_le_pow₀ hr.unit (n := 2))
      unfold penalty
      positivity
    have hc := lead_one hg
    have hr' := hr.pos
    have hr'' := residual_nonneg hg
    exact he.trans (le_add_of_nonneg_right (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (not_le.mp he).le)]

lemma min_dimension {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hk : 0 < k)
    (hkn : k < n) (hrate : k = ⌊ρ*n⌋₊) :
    min ρ (1-ρ) * n ≤ 2 * (min k (n-k):ℕ) := by
  have h1 := Nat.floor_le (show 0 ≤ ρ*n by positivity)
  have h2 := Nat.lt_floor_add_one (ρ*n)
  rw [← hrate] at h1 h2
  have h3 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h4 := mul_le_mul_of_nonneg_right (min_le_left ρ (1-ρ)) (Nat.cast_nonneg (α := ℝ) n)
  have h5 := mul_le_mul_of_nonneg_right (min_le_right ρ (1-ρ)) (Nat.cast_nonneg (α := ℝ) n)
  rw [Nat.cast_min, Nat.cast_sub hkn.le, mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

def rateCost (g : ℕ) (ρ : ℝ) := 8*((g:ℝ)+5)/min ρ (1-ρ)

/-- Equation (20), pointwise for all admissible lengths, so also for a maximum. -/
theorem fixed_rate (D : CodeData e r g k) (hg : 3 ≤ g) (hr : Large g r)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hrate : k = ⌊ρ*Fintype.card ι⌋₊) :
    (Fintype.card ι:ℝ) ≤ lead g * r + residual g + rateCost g ρ * log (r^2) := by
  have h := threshold_upper D hg hr
  have hm := min_dimension hρ hρ' D.dimension D.codimension hrate
  have hμ : 0 < min ρ (1-ρ) := lt_min hρ (sub_pos.mpr hρ')
  have hh : 0 < (min k (Fintype.card ι-k):ℕ) := lt_min D.dimension (Nat.sub_pos_of_lt D.codimension)
  have he : 4 * threshold g (Fintype.card ι) k r ≤ rateCost g ρ * log (r^2) := by
    unfold threshold rateCost
    have hl := log_nonneg (one_le_pow₀ hr.unit (n := 2))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ ((g:ℝ)+5)*log (r^2) by positivity)]
  linarith

/-- C₍g₎ = g-1 + π²/(2g) + O(1/g²), with an explicit remainder. -/
theorem lead_expansion (hg : 4 ≤ g) (hp : π ≤ (g:ℝ)) :
    |lead g - ((g:ℝ)-1 + π^2 / (2*g))| ≤ (2*π^4 + π^2) / (g:ℝ)^2 := by
  let x := π/(g:ℝ)
  have hn : (4:ℝ) ≤ g := by exact_mod_cast hg
  have hpos : 0 < (g:ℝ) := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hpos).mpr hp
  have hb := Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx, abs_le] at hb
  have h2 : x^2 ≤ 1 := by nlinarith
  have h4 : x^4 ≤ 1 := by nlinarith [sq_nonneg x]
  have hc : 1/3 ≤ cos x := by linarith [hb.1]
  have hc' : 0 < cos x := by linarith
  have hrec : |1/cos x - (1+x^2/2)| ≤ 2*x^4 := by
    rw [show 1/cos x - (1+x^2/2) = (1-(1+x^2/2)*cos x)/cos x by field_simp, abs_div, abs_of_pos hc', div_le_iff₀ hc', abs_le]
    have hi := mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 1+x^2/2 by positivity)
    have hj := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 1+x^2/2 by positivity)
    have hu : x^6 ≤ x^4 := by nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hx 4)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg hx 4)]
  have hh : lead g - ((g:ℝ)-1 + π^2 / (2*g)) =
      ((g:ℝ)-1)*(1/cos x - (1+x^2/2)) - x^2/2 := by
    unfold lead x
    field_simp
    ring
  rw [hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (g:ℝ)-1 by linarith),
    abs_of_nonneg (show 0 ≤ x^2/2 by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hrec (show 0 ≤ (g:ℝ)-1 by linarith)) le_rfl).trans ?_
  have hmul : (g:ℝ)-1 ≤ (g:ℝ)^2 := by nlinarith
  refine (add_le_add (mul_le_mul_of_nonneg_right hmul (by positivity)) le_rfl).trans ?_
  unfold x
  field_simp
  nlinarith [sq_nonneg π]

open Filter Topology

/-- Pointwise condition on a sequence of attainable lengths. Includes zero,
the convention for an empty feasible set. -/
def Attainable (g : ℕ) (r ρ : ℝ) (n : ℕ) : Prop :=
  n = 0 ∨ ∃ (G : Type) (_ : Group G) (_ : Fintype G) (e : Fin n → G →* Circle),
    Nonempty (CodeData e r g ⌊ρ*n⌋₊)

lemma attainable_bound (hg : 3 ≤ g) (hr : Large g r) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1) (hA : Attainable g r ρ n) :
    (n:ℝ) ≤ lead g*r + residual g + rateCost g ρ*log (r^2) := by
  rcases hA with rfl | ⟨G,_,_,a,⟨D⟩⟩
  · rw [Nat.cast_zero]
    have hc := lead_one hg
    have hp := hr.pos
    have he := residual_nonneg hg
    have hl := Real.log_nonneg (one_le_pow₀ hr.unit (n := 2))
    have hm : 0 < min ρ (1-ρ) := lt_min hρ (sub_pos.mpr hρ')
    unfold rateCost
    positivity
  · simpa only [Fintype.card_fin] using fixed_rate D hg hr hρ hρ' (by rw [Fintype.card_fin])

/-- Theorem 1, limsup conclusion along any unbounded field sequence
whose square roots tend to infinity, including the square prime powers. -/
theorem rate_limsup {α : Type*} {l : Filter α} [l.NeBot] {a : α → ℝ} {N : α → ℕ}
    (hg : 4 ≤ g) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (ha : Tendsto a l atTop) (hA : ∀ᶠ i in l, Attainable g (a i) ρ (N i)) :
    limsup (fun i => (N i:ℝ) / a i) l ≤ lead g := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  let v (i : α) := lead g + residual g/a i + (2*rateCost g ρ)*(log (a i)/a i)
  have hv : Tendsto v l (𝓝 (lead g)) := by
    have h1 : Tendsto (fun i => residual g / a i) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop ha
    simpa only [mul_zero, add_zero, Function.comp_def, v] using
      ((tendsto_const_nhds (x := lead g)).add h1).add
        ((tendsto_const_nhds (x := 2*rateCost g ρ)).mul (hlog.comp ha))
  have hu : ∀ᶠ i in l, (N i:ℝ) / a i ≤ v i := by
    filter_upwards [hA, ha.eventually (eventually_ge_atTop 1),
      ha.eventually (eventually_ge_atTop (2*(g:ℝ))), ha.eventually (eventually_ge_atTop (2*loss g))]
      with i hi hi1 hi2 hi3
    have hpos : 0 < a i := by linarith
    refine (div_le_div_of_nonneg_right (attainable_bound (by omega : 3 ≤ g)
      ⟨hi1,hi2,hi3⟩ hρ hρ' hi) hpos.le).trans_eq ?_
    rw [log_pow]
    unfold v
    push_cast
    field_simp
  have hl : ∀ᶠ i in l, 0 ≤ (N i:ℝ) / a i := by
    filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi using by positivity
  exact (limsup_le_limsup hu (isCoboundedUnder_le_of_eventually_le _ hl)
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
