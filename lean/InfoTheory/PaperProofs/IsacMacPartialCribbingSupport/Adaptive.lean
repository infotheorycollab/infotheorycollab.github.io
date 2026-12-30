import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.GeneralCapacity
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.InteriorLimit
import Lean.Util.CollectAxioms

/-!
A length-m code on the k-use strategy superchannel chooses each new tree from
the local message and all earlier echo blocks. Its law below is a product of
conditional block probabilities, indexed by the same flat trajectories as the
physical channel. Only the dummy suffix uses reset concatenation.
-/
noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing.GeneralChannel.Adaptive
open Finset Filter Topology Strategy Thinning Decode
open scoped Classical

variable {k m : ℕ} {Z X A D : Type} {C : GeneralChannel}

-- The same flat path indexes both laws. This avoids a bijection on quadruples
-- of words and avoids transporting a strategy along Nat.mul_comm.
def slot (k m : ℕ) : Fin m × Fin k ≃ Fin (k*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m k))

def cut (z : Fin (k*m) → Z) (r : Fin m) (i : Fin k) := z (slot k m (r,i))

def past {n : ℕ} (z : Fin n → Z) (i : Fin n) (j : Fin i.val) :=
  z ⟨j.val, j.isLt.trans i.isLt⟩

abbrev Policy (Z X : Type) (k m : ℕ) := Strat (Fin k → Z) (Strat Z X k) m

def chosen (F : Policy Z X k m) (z : Fin (k*m) → Z) (r : Fin m) :=
  F r (past (cut z) r)

theorem earlier_slot (r : Fin m) (i : Fin k) (q : Fin r.val) (j : Fin k) :
    (slot k m (⟨q.val, q.isLt.trans r.isLt⟩, j)).val < (slot k m (r,i)).val := by
  change j.val + k*q.val < i.val + k*r.val
  have h := Nat.mul_le_mul_left k (show q.val + 1 ≤ r.val from q.isLt)
  rw [Nat.mul_succ] at h
  have hj := j.isLt
  omega

def cell (F : Policy Z X k m) {n : ℕ} (z : Fin n → Z)
    (p : Fin m × Fin k) (h : (slot k m p).val = n) : X :=
  F p.1 (fun q j => z ⟨_, (earlier_slot p.1 p.2 q j).trans_eq h⟩)
    p.2 (fun j => z ⟨(slot k m (p.1, ⟨j.val, j.isLt.trans p.2.isLt⟩)).val, by
      rw [← h]
      exact Nat.add_lt_add_right j.isLt _⟩)

def unroll (F : Policy Z X k m) : Strat Z X (k*m) :=
  fun i z => cell F z ((slot k m).symm i)
    (congrArg Fin.val ((slot k m).apply_symm_apply i))

theorem read_slot (F : Policy Z X k m) (z : Fin (k*m) → Z) (r : Fin m) (i : Fin k) :
    unroll F (slot k m (r,i)) (past z (slot k m (r,i))) =
      chosen F z r i (past (cut z r) i) := by
  have aux (p : Fin m × Fin k) (e : (slot k m p).val = (slot k m (r,i)).val)
      (hp : p = (r,i)) :
      cell F (past z (slot k m (r,i))) p e = chosen F z r i (past (cut z r) i) := by
    subst p
    rfl
  exact aux _ (congrArg Fin.val ((slot k m).apply_symm_apply (slot k m (r,i))))
    ((slot k m).symm_apply_apply _)

def piece (t : Traj C (k*m)) (r : Fin m) : Traj C k :=
  (cut t.1 r, cut t.2.1 r, cut t.2.2.1 r, cut t.2.2.2 r)

-- Independent specification, using only block kernels and previous echo blocks.
def mass (F : Policy C.Z₁ C.X₁ k m) (G : Policy C.Z₂ C.X₂ k m)
    (t : Traj C (k*m)) : ℝ :=
  ∏ r : Fin m, (C.trajDist (chosen F t.2.2.1 r) (chosen G t.2.2.2 r)).pmf (piece t r)

theorem unroll_pmf (F : Policy C.Z₁ C.X₁ k m) (G : Policy C.Z₂ C.X₂ k m)
    (t : Traj C (k*m)) :
    (C.trajDist (unroll F) (unroll G)).pmf t = mass (C := C) F G t := by
  let v : Fin m × Fin k → ℝ := fun p =>
    C.stepPmf (chosen F t.2.2.1 p.1) (chosen G t.2.2.2 p.1) (piece t p.1) p.2
  change (∏ i, C.stepPmf (unroll F) (unroll G) t i) =
    ∏ r : Fin m, ∏ i : Fin k, v (r,i)
  rw [← Fintype.prod_prod_type v]
  symm
  refine Fintype.prod_equiv (slot k m) v _ ?_
  rintro ⟨r,i⟩
  have h₁ := read_slot F t.2.2.1 r i
  have h₂ := read_slot G t.2.2.2 r i
  unfold past at h₁ h₂
  simp only [v, stepPmf, h₁, h₂]
  rfl

-- Estimates depend on the entire local transcript and recomputed trees.
structure Code (C : GeneralChannel) (k m : ℕ) (A D : Type) where
  f : A → Policy C.Z₁ C.X₁ k m
  g : D → Policy C.Z₂ C.X₂ k m
  dec : (Fin m → (Fin k → C.Y) × (Fin k → C.S)) → A × D
  a : A → (Fin m → Strat C.Z₁ C.X₁ k) → (Fin m → Fin k → C.Z₁) → Fin m → Fin k → C.S₁
  b : D → (Fin m → Strat C.Z₂ C.X₂ k) → (Fin m → Fin k → C.Z₂) → Fin m → Fin k → C.S₂

def flat (v : Fin m → Fin k → Z) (j : Fin (k*m)) :=
  v ((slot k m).symm j).1 ((slot k m).symm j).2

def mean (v : Fin m → Fin k → ℝ) : ℝ :=
  (∑ r, (∑ i, v r i) / (k:ℝ)) / (m:ℝ)

theorem mean_flat (v : Fin m → Fin k → ℝ) :
    (∑ j, flat v j) / ((k*m:ℕ):ℝ) = mean v := by
  have h : (∑ j, flat v j) = ∑ r, ∑ i, v r i := by
    rw [← Fintype.sum_prod_type (fun p : Fin m × Fin k => v p.1 p.2)]
    symm
    refine Fintype.sum_equiv (slot k m) _ _ fun p => ?_
    simp [flat]
  rw [h, mean, ← Finset.sum_div, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable (P : Code C k m A D)

def embed : MatrixCode (C.experiment (k*m)) A D where
  u x := unroll (P.f x)
  v y := unroll (P.g y)
  d z := P.dec (fun r => (cut z.1 r, cut z.2 r))
  a x z := flat (P.a x (chosen (P.f x) z) (cut z))
  b y z := flat (P.b y (chosen (P.g y) z) (cut z))

def error (x : A) (y : D) : ℝ :=
  ∑ t : Traj C (k*m), mass (C := C) (P.f x) (P.g y) t *
    miss (P.dec (fun r => (cut t.2.1 r, cut t.1 r))) (x,y)

def lossL (x : A) (y : D) : ℝ :=
  ∑ t : Traj C (k*m), mass (C := C) (P.f x) (P.g y) t *
    mean (fun r i => C.d₁ (cut t.1 r i)
      (P.a x (chosen (P.f x) t.2.2.1) (cut t.2.2.1) r i))

def lossR (x : A) (y : D) : ℝ :=
  ∑ t : Traj C (k*m), mass (C := C) (P.f x) (P.g y) t *
    mean (fun r i => C.d₂ (cut t.1 r i)
      (P.b y (chosen (P.g y) t.2.2.2) (cut t.2.2.2) r i))

theorem error_eq : (embed P).err = error P := by
  funext x y
  unfold MatrixCode.err error
  refine (sum_map_eq (C.trajDist (unroll (P.f x)) (unroll (P.g y)))
    (fun t => (t.2.1, t.1))
    (fun z => miss (P.dec (fun r => (cut z.1 r, cut z.2 r))) (x,y))).trans ?_
  simp only [unroll_pmf]

theorem lossL_eq : (embed P).left = lossL P := by
  funext x y
  simp only [MatrixCode.left, embed, experiment, lossL, unroll_pmf]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun b => mass (C := C) (P.f x) (P.g y) t * b) ?_
  let w := P.a x (chosen (P.f x) t.2.2.1) (cut t.2.2.1)
  rw [← mean_flat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change C.d₁ (t.1 j) (flat w j) =
    flat (fun r i => C.d₁ (cut t.1 r i) (w r i)) j
  simp [flat, cut]

theorem lossR_eq : (embed P).right = lossR P := by
  funext x y
  simp only [MatrixCode.right, embed, experiment, lossR, unroll_pmf]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun b => mass (C := C) (P.f x) (P.g y) t * b) ?_
  let w := P.b y (chosen (P.g y) t.2.2.2) (cut t.2.2.2)
  rw [← mean_flat]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change C.d₂ (t.1 j) (flat w j) =
    flat (fun r i => C.d₂ (cut t.1 r i) (w r i)) j
  simp [flat, cut]

def size (down : Bool) (s : ℝ) (m : ℕ) : ℕ :=
  if down then ⌊(2:ℝ)^((m:ℝ)*s)⌋₊ else count s m

/-- Rates here are per physical use. Each block carries k times the rate.
The cost matrices average over independent uniform messages. The estimators may
ignore their message arguments as in Liu et al., Definition 1. -/
def achievable (C : GeneralChannel) (k : ℕ) (down : Bool) : Set Point :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∃ T : Code C k m (Fin (size down (k*x.1) m)) (Fin (size down (k*x.2.1) m)),
        matrix (error T) ≤ ε ∧ matrix (lossL T) ≤ x.2.2.1 + ε ∧ matrix (lossR T) ≤ x.2.2.2 + ε}

-- Scale before thinning. A spare bit in the exponent suffices even with a floor.
theorem size_fits (down : Bool) {r a : ℝ} (hr : 0 ≤ r) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ m in atTop, fits (a*r) m (size down r m) := by
  cases down
  · simpa [size] using fits_padding hr ha 1 (by decide)
  rcases hr.eq_or_lt with h|h
  · exact Eventually.of_forall fun m => by simp [size, fits, ← h, count]
  have hd : 0 < r - a*r := by nlinarith [ha.2]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(r-a*r)))] with n hn
  have he : (n:ℝ)*(a*r)+1 ≤ (n:ℝ)*r := by linarith only [(div_le_iff₀ hd).mp hn]
  refine ⟨?_, fun h0 => False.elim ((mul_pos ha.1 h).ne' h0)⟩
  simp only [size, count, ite_true]
  apply Nat.le_floor
  have hu : 1 ≤ (2:ℝ)^((n:ℝ)*(a*r)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mul_pos ha.1 h).le)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith

-- Finite padding step. No floor-to-ceiling conversion is needed here.
theorem pad [Fintype A] [Fintype D] [Nonempty A] [Nonempty D]
    (hk : 0 < k) (hm : 0 < m) (u : ℕ) (hu : u < k) :
    ∃ T : MatrixCode (C.experiment (k*m+u)) A D,
      matrix T.err ≤ matrix (error P) ∧
      matrix T.left ≤ matrix (lossL P) + C.costBound / (m:ℝ) ∧
      matrix T.right ≤ matrix (lossR P) + C.costBound / (m:ℝ) := by
  rw [← error_eq, ← lossL_eq, ← lossR_eq]
  have hB : 0 ≤ C.costBound := le_trans zero_le_one (le_max_left _ _)
  have hkm := Nat.mul_pos hk hm
  rcases Nat.eq_zero_or_pos u with rfl | hu'
  · exact ⟨embed P, le_rfl, le_add_of_nonneg_right (by positivity),
      le_add_of_nonneg_right (by positivity)⟩
  let R := C.reset_experiment hkm hu'
  let Q : MatrixCode (C.experiment u) (Fin 1) (Fin 1) :=
    ⟨fun _ _ _ => Classical.arbitrary C.X₁, fun _ _ _ => Classical.arbitrary C.X₂,
     fun _ => (0,0), fun _ _ _ => Classical.arbitrary C.S₁,
     fun _ _ _ => Classical.arbitrary C.S₂⟩
  let i := (Equiv.prodUnique A (Fin 1)).symm
  let j := (Equiv.prodUnique D (Fin 1)).symm
  have hq : matrix Q.err = 0 := by
    simp [matrix, Thinning.avg, MatrixCode.err, Q, miss]
  have hp (f : A → D → ℝ) (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ matrix f := by
    unfold matrix Thinning.avg
    exact div_nonneg (sum_nonneg fun x _ =>
      div_nonneg (sum_nonneg fun y _ => hf x y) (by positivity)) (by positivity)
  have hw (d e : ℝ) (hd : 0 ≤ d) (he : e ≤ C.costBound) :
      ((k*m:ℕ)*d + u*e)/((k*m+u:ℕ):ℝ) ≤ d + C.costBound/(m:ℝ) := by
    have h₁ : (u:ℝ) ≤ k := by exact_mod_cast hu.le
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (m:ℝ)*u by positivity),
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m:ℝ)*C.costBound by positivity),
      show 0 ≤ (m:ℝ)*u*d by positivity, show 0 ≤ (u:ℝ)*C.costBound by positivity]
  have hl := C.limited_experiment hkm
  have hq' := C.limited_experiment hu'
  refine ⟨R.join (embed P) Q i j, ?_, ?_, ?_⟩
  · simpa only [hq, add_zero] using R.joint_error (embed P) Q i j
  · rw [R.joint_left]
    apply hw _ _ (hp (embed P).left (fun x y =>
      (hl.2.1 ((embed P).u x) ((embed P).v y) ((embed P).a x)).1))
    simpa [matrix, Thinning.avg, Fin.sum_univ_one, MatrixCode.left] using
      (hq'.2.1 (Q.u 0) (Q.v 0) (Q.a 0)).2
  · rw [R.joint_right]
    apply hw _ _ (hp (embed P).right (fun x y =>
      (hl.2.2 ((embed P).v y) ((embed P).u x) ((embed P).b y)).1))
    simpa [matrix, Thinning.avg, Fin.sum_univ_one, MatrixCode.right] using
      (hq'.2.2 (Q.v 0) (Q.u 0) (Q.b 0)).2

/-- Pad the unrolled code, then thin both message alphabets simultaneously,
preserving error and both distortions up to arbitrary slack. The block count
m indexes the target message sizes in Strategy.blocks, even though the code
itself runs for k*m+u physical uses. -/
theorem scaled_blocks {down : Bool} (hk : 0 < k) {x : Point}
    (hx : x ∈ achievable C k down) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    blocks C.experiment (scaledRates x a) k C.costBound := by
  obtain ⟨hr, hs, _, _, hc⟩ := hx
  intro δ hδ
  have hp : 0 < δ/4 := by positivity
  have ht : Tendsto (fun m : ℕ => C.costBound / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hf {r : ℝ} (h : 0 ≤ r) :
      ∀ᶠ m in atTop, fits (k*(a*r)) m (size down (k*r) m) := by
    rw [mul_left_comm (k:ℝ) a]
    exact size_fits down (by positivity) ha
  have ha0 := ha.1
  filter_upwards [hf hr, hf hs, ht.eventually (gt_mem_nhds hp), hc _ hp,
    eventually_ge_atTop 1,
    slack_count (show 0 ≤ (k:ℝ)*(a*x.1) by positivity) hp C.costBound,
    slack_count (show 0 ≤ (k:ℝ)*(a*x.2.1) by positivity) hp C.costBound]
    with m h₁ h₂ h₃ h₄ hm h₅ h₆
  intro u hu
  obtain ⟨T, hx, hy, hz⟩ := h₄
  have hlim := C.limited_experiment (show 0 < k*m+u from
    Nat.add_pos_left (Nat.mul_pos hk hm) u)
  let _ : NeZero (size down (k*x.1) m) :=
    ⟨(lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne (count (k*(a*x.1)) m))) h₁.1).ne'⟩
  let _ : NeZero (size down (k*x.2.1) m) :=
    ⟨(lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne (count (k*(a*x.2.1)) m))) h₂.1).ne'⟩
  obtain ⟨U, he, hl, hr'⟩ := pad T hk hm u hu
  obtain ⟨e, herr, hreal⟩ := U.realize_subset (n := m)
    (r := k*(a*x.1)) (s := k*(a*x.2.1))
    (by simpa using h₁.1) (by simpa using h₂.1) (U.bounded hlim) hp.le
    (by simpa using h₅ _ h₁) (by simpa using h₆ _ h₂)
  obtain ⟨V, hv, hl', hr''⟩ := MatrixCode.unpack hreal
  have hB : 0 ≤ C.costBound := zero_le_one.trans hlim.1
  have ht' : 0 ≤ C.costBound*k/((k*m+u:ℕ):ℝ) := by positivity
  change C.costBound / (m:ℝ) < δ/4 at h₃
  refine ⟨V, V.bounded hlim, ?_, ?_, ?_⟩
  · exact hv.le.trans (herr.trans (by linarith only [he, hx, hδ]))
  · exact hl'.trans (by simp only [scaledRates]; linarith only [hl, hy, h₃, ht'])
  · exact hr''.trans (by simp only [scaledRates]; linarith only [hr', hz, h₃, ht'])

theorem achievable_operational {down : Bool} (hk : 0 < k) :
    achievable C k down ⊆ operational C.experiment := by
  intro x hx
  exact scaled_mem fun _ ha => padded_operational (fun n _ => C.nonempty_experiment n) hk
    (mul_nonneg ha.1.le hx.1) (mul_nonneg ha.1.le hx.2.1) hx.2.2.1 hx.2.2.2.1
    (scaled_blocks hk hx ha)

open Lean in
run_cmd do
  for n in #[``unroll_pmf, ``error_eq, ``lossL_eq, ``lossR_eq, ``size_fits, ``pad,
      ``scaled_blocks, ``achievable_operational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing.GeneralChannel.Adaptive
end
