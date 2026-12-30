import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Reading

/-! The row type is the union of the five data sets. The column type consists of
all stored lines outside the five used lines. Both can be arbitrary finite types. -/
open Finset
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R]

lemma supportSum {V : Type*} [AddCommGroup V] [Module Bit V]
    (v : L → V) (c : L → Bit) :
    (∑ i ∈ univ.filter (fun i ↦ c i = 1), v i) = ∑ i, c i • v i := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bitCases (c i) with h | h <;> simp [h]

lemma dualSupport (f : Module.Dual Bit (R → Bit)) :
    ∃ Y : Finset R, ∀ v : R → Bit, f v = ∑ x ∈ Y, v x := by
  refine ⟨univ.filter (fun i ↦ f (delta i) = 1), fun v ↦ ?_⟩
  have h : ∑ i, v i • delta i = v := by
    ext x
    simp [delta, mul_ite]
  calc
    f v = f (∑ i, v i • delta i) := congrArg f h.symm
    _ = ∑ i, f (delta i) • v i := by simp [map_sum, mul_comm]
    _ = _ := (supportSum v (fun i ↦ f (delta i))).symm

theorem binaryAlternative (A : L → R → Bit) (b : R → Bit) :
    (∃ E : Finset L, ∀ x, ∑ l ∈ E, A l x = b x) ↔
    ¬∃ Y : Finset R, (∑ x ∈ Y, b x) = 1 ∧ ∀ l, ∑ x ∈ Y, A l x = 0 := by
  constructor
  · rintro ⟨E,he⟩ ⟨Y,hy,hz⟩
    simp_rw [← he] at hy
    rw [sum_comm, sum_eq_zero (fun l _ ↦ hz l)] at hy
    exact zero_ne_one hy
  · intro h
    have hb : b ∈ Submodule.span Bit (Set.range A) := by
      by_contra hn
      obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
      obtain ⟨Y,hY⟩ := dualSupport f
      refine h ⟨Y, (hY b).symm.trans ((bitCases _).resolve_left hf), fun l ↦ ?_⟩
      rw [← hY]
      have hm : f (A l) ∈ (Submodule.span Bit (Set.range A)).map f :=
        ⟨A l, Submodule.subset_span (Set.mem_range_self l), rfl⟩
      rwa [hz, Submodule.mem_bot] at hm
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).mp hb
    refine ⟨univ.filter (fun i ↦ c i = 1), fun x ↦ ?_⟩
    simpa using congrFun ((supportSum A c).trans hc) x

/-- Line incidence indexed by the available columns. The right-hand side
has ones precisely at the two requested points. -/
theorem fredholm33 (onLine : L → R → Prop) [∀ l x, Decidable (onLine l x)]
    (P Q : R) (hne : P ≠ Q) :
    (∃ E : Finset L, ∀ x, (∑ l ∈ E, if onLine l x then (1 : Bit) else 0) =
      if x = P ∨ x = Q then 1 else 0) ↔
    ¬∃ Y : Finset R, ((P ∈ Y ∧ Q ∉ Y) ∨ (P ∉ Y ∧ Q ∈ Y)) ∧
      ∀ l, Even (Y.filter (onLine l)).card := by
  have ht : (fun x ↦ if x = P ∨ x = Q then (1 : Bit) else 0) =
      fun x ↦ delta P x + delta Q x := by
    funext x
    by_cases hp : x = P
    · subst x; simp [delta,hne]
    · simp [delta,hp]
  have hy (Y : Finset R) : (∑ x ∈ Y, (delta P x + delta Q x)) = 1 ↔
      (P ∈ Y ∧ Q ∉ Y) ∨ (P ∉ Y ∧ Q ∈ Y) := by
    by_cases p : P ∈ Y <;> by_cases q : Q ∈ Y <;>
      simp [sum_add_distrib, delta, p, q, cancelBit]
  have he (Y : Finset R) (l : L) :
      (∑ x ∈ Y, if onLine l x then (1 : Bit) else 0) = 0 ↔ Even (Y.filter (onLine l)).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have h := binaryAlternative (fun l x ↦ if onLine l x then (1 : Bit) else 0)
    (fun x ↦ if x = P ∨ x = Q then (1 : Bit) else 0)
  rw [ht] at h
  simp only [hy, he] at h
  simpa only [← ht] using h

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
