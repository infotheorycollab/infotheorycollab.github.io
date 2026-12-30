import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Channel
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ent3

/-! # Local conditional mask entropies (Lemma 2 (i)-(iii)). -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- The first mask bit `A₁` (`false` for the empty word). -/
def A1 {m : ℕ} (h : Fin m → Option Bool) : Bool := decide ((List.ofFn h).head? = some none)

/-- `H_n(x) = H(A | Y, X = x)` in nats. -/
def HH (p : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ := cent (hw p) mask (out x)

/-- `g_m(x) = H(A₁ | Y, X = x)` in nats. -/
def gg (p : ℝ) {m : ℕ} (x : Fin m → Bool) : ℝ := cent (hw p) A1 (out x)

/-- `f_m(x) = H(A₁ | Y_{1:m}, X = x)` in nats. -/
def ff (p : ℝ) {m : ℕ} (x : Fin m → Bool) : ℝ := cent (hw p) A1 (fun h => (out x h).take m)

theorem A1_cons {n : ℕ} (s : Option Bool) (h : Fin n → Option Bool) :
    A1 (Fin.cons s h : Fin (n + 1) → Option Bool) = s.isNone := by
  cases s <;> simp [A1, List.ofFn_succ]

theorem A1_append {u v : ℕ} (hu : 0 < u) (h : Fin u → Option Bool) (k : Fin v → Option Bool) :
    A1 (Fin.append h k) = A1 h := by
  unfold A1
  rw [List.ofFn_fin_append, List.head?_append_of_ne_nil]
  simp; omega

theorem mask_cons {n : ℕ} (s : Option Bool) (h : Fin n → Option Bool) :
    mask (Fin.cons s h : Fin (n + 1) → Option Bool) = Fin.cons s.isNone (mask h) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [mask]

theorem mask_append {u v : ℕ} (h : Fin u → Option Bool) (k : Fin v → Option Bool) :
    mask (Fin.append h k) = Fin.append (mask h) (mask k) := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [mask, Fin.append_left, Fin.append_right]

theorem append_inj {α : Type*} {u v : ℕ} {a a' : Fin u → α} {b b' : Fin v → α} :
    Fin.append a b = Fin.append a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro e
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have := congrFun e (Fin.castAdd v i); simpa [Fin.append_left] using this
    · have := congrFun e (Fin.natAdd u j); simpa [Fin.append_right] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem cons_toList_iff (b : Bool) (s s' : Option Bool) (L L' : List Bool) :
    (b :: (s.toList ++ L) = b :: (s'.toList ++ L') ∧ s.isNone = s'.isNone) ↔
      (s = s' ∧ L = L') := by
  cases s <;> cases s' <;> simp

variable {p : ℝ}

/-- The product form of the prior after splitting off the first site. -/
theorem hw_comp_cons (p : ℝ) (n : ℕ) :
    (hw p ∘ (Fin.consEquiv fun _ : Fin (n + 1) => Option Bool)) =
      fun ω => sw p ω.1 * hw p ω.2 := by
  funext ω; simp [Fin.consEquiv_apply, hw_cons]

theorem hw_comp_append (p : ℝ) (u v : ℕ) :
    (hw p ∘ (appendEquiv (α := Option Bool) u v)) = fun ω => hw p ω.1 * hw p ω.2 := by
  funext ω; simp [appendEquiv, hw_append]

/-- Lemma 2(i), one step: `H_{n+1}(bx) = g_{n+1}(bx) + H_n(x)`. -/
theorem HH_cons (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    HH p (Fin.cons b x : Fin (n + 1) → Bool) = gg p (Fin.cons b x : Fin (n + 1) → Bool) +
      HH p x := by
  set e := Fin.consEquiv fun _ : Fin (n + 1) => Option Bool
  have he : ∀ ω, e ω = Fin.cons ω.1 ω.2 := fun ω => rfl
  unfold HH gg
  rw [← cent_equiv e mask, ← cent_equiv e A1, hw_comp_cons]
  have hY : (out (Fin.cons b x : Fin (n + 1) → Bool) ∘ e) =
      fun ω => b :: (ω.1.toList ++ out x ω.2) := by
    funext ω; simp [he, out_cons]
  have hA : (A1 ∘ e) = fun ω => ω.1.isNone := by funext ω; simp [he, A1_cons]
  rw [hY, hA]
  have hM : cent (fun ω : Option Bool × (Fin n → Option Bool) => sw p ω.1 * hw p ω.2)
      (mask ∘ e) (fun ω => b :: (ω.1.toList ++ out x ω.2)) =
      cent (fun ω : Option Bool × (Fin n → Option Bool) => sw p ω.1 * hw p ω.2)
      (fun ω => (ω.1.isNone, mask ω.2)) (fun ω => b :: (ω.1.toList ++ out x ω.2)) := by
    refine cent_congr (fun _ _ => Iff.rfl) fun ω ω' => ?_
    simp only [Function.comp, he, mask_cons, Fin.cons_inj, Prod.mk.injEq]
  rw [hM, cent_pair]
  congr 1
  have h2 : cent (fun ω : Option Bool × (Fin n → Option Bool) => sw p ω.1 * hw p ω.2)
      (fun ω => mask ω.2) (fun ω => (b :: (ω.1.toList ++ out x ω.2), ω.1.isNone)) =
      cent (fun ω : Option Bool × (Fin n → Option Bool) => sw p ω.1 * hw p ω.2)
      (fun ω => ((fun _ : Option Bool => ()) ω.1, mask ω.2)) (fun ω => (id ω.1, out x ω.2)) := by
    refine cent_congr (fun ω ω' => ?_) fun ω ω' => ?_
    · simp only [Prod.mk.injEq, id]; exact cons_toList_iff b _ _ _ _
    · simp only [Prod.mk.injEq, id, true_and]
      rw [and_comm (a := mask ω.2 = mask ω'.2), and_comm (a := mask ω.2 = mask ω'.2)]
      exact and_congr_left fun _ => cons_toList_iff b _ _ _ _
  rw [h2, cent_prod (fun s => (sw_pos hp hp1 s).le) (hw_nonneg hp hp1)
    (fun _ : Option Bool => ()) id mask (out x), cent_const, sum_hw, sum_sw]
  ring

/-- Lemma 2(i): `H_n(x) ≥ 0`. -/
theorem HH_nonneg (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (x : Fin n → Bool) : 0 ≤ HH p x :=
  cent_nonneg (hw_nonneg hp hp1) _ _

theorem gg_nonneg (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (x : Fin n → Bool) : 0 ≤ gg p x :=
  cent_nonneg (hw_nonneg hp hp1) _ _

theorem ff_nonneg (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (x : Fin n → Bool) : 0 ≤ ff p x :=
  cent_nonneg (hw_nonneg hp hp1) _ _

/-- Lemma 2(ii): superadditivity. -/
theorem HH_append (hp : 0 < p) (hp1 : p < 1) {u v : ℕ} (x : Fin u → Bool) (z : Fin v → Bool) :
    HH p x + HH p z ≤ HH p (Fin.append x z) := by
  set e := appendEquiv (α := Option Bool) u v
  have he : ∀ ω, e ω = Fin.append ω.1 ω.2 := fun ω => rfl
  unfold HH
  rw [← cent_equiv e mask, hw_comp_append]
  have hμ : ∀ ω : (Fin u → Option Bool) × (Fin v → Option Bool), 0 ≤ hw p ω.1 * hw p ω.2 :=
    fun ω => mul_nonneg (hw_nonneg hp hp1 _) (hw_nonneg hp hp1 _)
  refine le_trans ?_ (cent_le_of_finer hμ (mask ∘ e) (G := out (Fin.append x z) ∘ e)
    (G' := fun ω => ((out (Fin.append x z) ∘ e) ω, (out x ω.1).length))
    (fun ω ω' h => (Prod.mk.inj h).1))
  have hc : cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) => hw p ω.1 * hw p ω.2)
      (mask ∘ e) (fun ω => ((out (Fin.append x z) ∘ e) ω, (out x ω.1).length)) =
      cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) => hw p ω.1 * hw p ω.2)
      (fun ω => (mask ω.1, mask ω.2)) (fun ω => (out x ω.1, out z ω.2)) := by
    have key : ∀ ω ω' : (Fin u → Option Bool) × (Fin v → Option Bool),
        ((out (Fin.append x z) ∘ e) ω = (out (Fin.append x z) ∘ e) ω' ∧
          (out x ω.1).length = (out x ω'.1).length) ↔
        (out x ω.1 = out x ω'.1 ∧ out z ω.2 = out z ω'.2) := by
      intro ω ω'
      simp only [Function.comp, he, out_append]
      constructor
      · rintro ⟨h1, h2⟩; exact List.append_inj h1 h2
      · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨rfl, rfl⟩
    refine cent_congr (fun ω ω' => ?_) fun ω ω' => ?_
    · simp only [Prod.mk.injEq]; exact key ω ω'
    · simp only [Prod.mk.injEq]
      rw [key]
      simp only [Function.comp, he, mask_append, append_inj]
  rw [hc, cent_prod (hw_nonneg hp hp1) (hw_nonneg hp hp1) mask (out x) mask (out z),
    sum_hw, sum_hw]
  simp

/-- Lemma 2(iii), first inequality. -/
theorem gg_le_append (hp : 0 < p) (hp1 : p < 1) {u v : ℕ} (hu : 0 < u) (x : Fin u → Bool)
    (z : Fin v → Bool) : gg p x ≤ gg p (Fin.append x z) := by
  set e := appendEquiv (α := Option Bool) u v
  have he : ∀ ω, e ω = Fin.append ω.1 ω.2 := fun ω => rfl
  unfold gg
  rw [← cent_equiv e A1, hw_comp_append]
  have hμ : ∀ ω : (Fin u → Option Bool) × (Fin v → Option Bool), 0 ≤ hw p ω.1 * hw p ω.2 :=
    fun ω => mul_nonneg (hw_nonneg hp hp1 _) (hw_nonneg hp hp1 _)
  refine le_trans ?_ (cent_le_of_finer hμ (A1 ∘ e) (G := out (Fin.append x z) ∘ e)
    (G' := fun ω => ((out (Fin.append x z) ∘ e) ω, (out x ω.1).length))
    (fun ω ω' h => (Prod.mk.inj h).1))
  have hc : cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) => hw p ω.1 * hw p ω.2)
      (A1 ∘ e) (fun ω => ((out (Fin.append x z) ∘ e) ω, (out x ω.1).length)) =
      cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) => hw p ω.1 * hw p ω.2)
      (fun ω => (A1 ω.1, (fun _ => ()) ω.2)) (fun ω => (out x ω.1, out z ω.2)) := by
    have key : ∀ ω ω' : (Fin u → Option Bool) × (Fin v → Option Bool),
        ((out (Fin.append x z) ∘ e) ω = (out (Fin.append x z) ∘ e) ω' ∧
          (out x ω.1).length = (out x ω'.1).length) ↔
        (out x ω.1 = out x ω'.1 ∧ out z ω.2 = out z ω'.2) := by
      intro ω ω'
      simp only [Function.comp, he, out_append]
      constructor
      · rintro ⟨h1, h2⟩; exact List.append_inj h1 h2
      · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨rfl, rfl⟩
    refine cent_congr (fun ω ω' => ?_) fun ω ω' => ?_
    · simp only [Prod.mk.injEq]; exact key ω ω'
    · simp only [Prod.mk.injEq, and_true]
      rw [key]
      simp only [Function.comp, he, A1_append hu]
  rw [hc, cent_prod (hw_nonneg hp hp1) (hw_nonneg hp hp1) A1 (out x)
    (fun _ : Fin v → Option Bool => ()) (out z), sum_hw, sum_hw, cent_const]
  simp

/-- Lemma 2(iii), second inequality. -/
theorem gg_append_le_ff (hp : 0 < p) (hp1 : p < 1) {u v : ℕ} (hu : 0 < u) (x : Fin u → Bool)
    (z : Fin v → Bool) : gg p (Fin.append x z) ≤ ff p x := by
  set e := appendEquiv (α := Option Bool) u v
  have he : ∀ ω, e ω = Fin.append ω.1 ω.2 := fun ω => rfl
  unfold gg ff
  rw [← cent_equiv e A1, hw_comp_append]
  have hμ : ∀ ω : (Fin u → Option Bool) × (Fin v → Option Bool), 0 ≤ hw p ω.1 * hw p ω.2 :=
    fun ω => mul_nonneg (hw_nonneg hp hp1 _) (hw_nonneg hp hp1 _)
  refine le_trans (cent_le_of_finer hμ (A1 ∘ e) (G := fun ω => (out x ω.1).take u)
    (G' := out (Fin.append x z) ∘ e) (fun ω ω' h => ?_)) ?_
  · simp only [Function.comp, he, out_append] at h
    have l1 := le_length_out x ω.1
    have l2 := le_length_out x ω'.1
    have := congrArg (List.take u) h
    rwa [List.take_append_of_le_length l1, List.take_append_of_le_length l2] at this
  · have hc : cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) =>
          hw p ω.1 * hw p ω.2) (A1 ∘ e) (fun ω => (out x ω.1).take u) =
        cent (fun ω : (Fin u → Option Bool) × (Fin v → Option Bool) => hw p ω.1 * hw p ω.2)
        (fun ω => (A1 ω.1, (fun _ => ()) ω.2))
        (fun ω => ((out x ω.1).take u, (fun _ => ()) ω.2)) := by
      refine cent_congr (fun ω ω' => ?_) fun ω ω' => ?_
      · simp
      · simp only [Prod.mk.injEq, and_true, Function.comp, he, A1_append hu]
    rw [hc, cent_prod (hw_nonneg hp hp1) (hw_nonneg hp hp1) A1 (fun h => (out x h).take u)
      (fun _ : Fin v → Option Bool => ()) (fun _ : Fin v → Option Bool => ()), sum_hw, sum_hw,
      cent_const]
    simp

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
