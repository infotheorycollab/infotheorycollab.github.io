import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Defs

/-! Costs of a *cumulative* auxiliary sequence (each `V_u` is a function of every later `V_v`).
For such a sequence `V_{<t+1}` carries the same information as `V_t`, so every cost reduces to
entropies of `(X, Y, V_t)`, `(Y, V_t)` and `(X, V_t)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

namespace AuxSeq

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ)

/-- Every earlier component is a function of every later one. -/
def Cumulative : Prop := ∀ u v : Fin A.m, u ≤ v → ∃ π : A.β → A.β, ∀ ω, A.V u ω = π (A.V v ω)

/-- Choice of the projection maps of a cumulative sequence. -/
def proj (hc : A.Cumulative) (u v : Fin A.m) : A.β → A.β :=
  if h : u ≤ v then Classical.choose (hc u v h) else id

lemma proj_spec (hc : A.Cumulative) {u v : Fin A.m} (h : u ≤ v) (ω : A.Ω) :
    A.V u ω = A.proj hc u v (A.V v ω) := by
  unfold proj; rw [dif_pos h]; exact Classical.choose_spec (hc u v h) ω

/-- The prefix `V_{<t}` is a function of `V_s` whenever `t ≤ s + 1`. -/
lemma pre_eq (hc : A.Cumulative) (t s : Fin A.m) (hts : t.val ≤ s.val + 1) (ω : A.Ω) :
    A.pre t ω = fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ s (A.V s ω) := by
  funext u
  exact A.proj_spec hc (show (⟨u, lt_trans u.2 t.2⟩ : Fin A.m) ≤ s from by
    change u.val ≤ s.val; have := u.2; omega) ω

lemma pre_last (t s : Fin A.m) (hts : t.val = s.val + 1) (ω : A.Ω) :
    A.V s ω = A.pre t ω ⟨s.val, by omega⟩ := by
  unfold pre; rfl

variable (f : 𝒳 → 𝒴 → Bool)

/-- `a_{s+1} = H(X,Y,V_s) + H(Y,V_{s+1}) - H(X,Y,V_{s+1}) - H(Y,V_s)`. -/
lemma a_succ (hc : A.Cumulative) (t s : Fin A.m) (hts : t.val = s.val + 1) :
    A.a t = ent A.P (fun ω => (A.X ω, A.Y ω, A.V s ω)) + ent A.P (fun ω => (A.Y ω, A.V t ω))
      - ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) - ent A.P (fun ω => (A.Y ω, A.V s ω)) := by
  unfold a
  rw [condMutualInfo_map]
  have h1 : ent A.P (fun ω => (A.X ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V s ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ s q.2.2))
      (fun q => (q.1, q.2.1, q.2.2 ⟨s.val, by omega⟩))
      (fun ω => by rw [A.pre_eq hc t s (by omega)])
      (fun ω => by rw [A.pre_last t s hts])
  have h2 : ent A.P (fun ω => (A.V t ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => (A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2, q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ t q.2))
      (fun q => (q.2.1, q.1))
      (fun ω => by rw [A.pre_eq hc t t (by omega)]) (fun _ => rfl)
  have h3 : ent A.P (fun ω => (A.X ω, A.V t ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2.2, q.2.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ t q.2.2))
      (fun q => (q.1, q.2.2.1, q.2.1))
      (fun ω => by rw [A.pre_eq hc t t (by omega)]) (fun _ => rfl)
  have h4 : ent A.P (fun ω => (A.Y ω, A.pre t ω)) = ent A.P (fun ω => (A.Y ω, A.V s ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ s q.2))
      (fun q => (q.1, q.2 ⟨s.val, by omega⟩))
      (fun ω => by rw [A.pre_eq hc t s (by omega)])
      (fun ω => by rw [A.pre_last t s hts])
  rw [h1, h2, h3, h4]

/-- `b_{s+1} = H(X,Y,V_s) + H(X,V_{s+1}) - H(X,Y,V_{s+1}) - H(X,V_s)`. -/
lemma b_succ (hc : A.Cumulative) (t s : Fin A.m) (hts : t.val = s.val + 1) :
    A.b t = ent A.P (fun ω => (A.X ω, A.Y ω, A.V s ω)) + ent A.P (fun ω => (A.X ω, A.V t ω))
      - ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) - ent A.P (fun ω => (A.X ω, A.V s ω)) := by
  unfold b
  rw [condMutualInfo_map]
  have h1 : ent A.P (fun ω => (A.Y ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V s ω)) :=
    ent_congr A.P _ _ (fun q => (q.2.1, q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ s q.2.2))
      (fun q => (q.2.1, q.1, q.2.2 ⟨s.val, by omega⟩))
      (fun ω => by rw [A.pre_eq hc t s (by omega)])
      (fun ω => by rw [A.pre_last t s hts])
  have h2 : ent A.P (fun ω => (A.V t ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2, q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ t q.2))
      (fun q => (q.2.1, q.1))
      (fun ω => by rw [A.pre_eq hc t t (by omega)]) (fun _ => rfl)
  have h3 : ent A.P (fun ω => (A.Y ω, A.V t ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2.1, q.2.2, q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ t q.2.2))
      (fun q => (q.2.2.1, q.1, q.2.1))
      (fun ω => by rw [A.pre_eq hc t t (by omega)]) (fun _ => rfl)
  have h4 : ent A.P (fun ω => (A.X ω, A.pre t ω)) = ent A.P (fun ω => (A.X ω, A.V s ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, fun (u : Fin t) => A.proj hc ⟨u, lt_trans u.2 t.2⟩ s q.2))
      (fun q => (q.1, q.2 ⟨s.val, by omega⟩))
      (fun ω => by rw [A.pre_eq hc t s (by omega)])
      (fun ω => by rw [A.pre_last t s hts])
  rw [h1, h2, h3, h4]

lemma pre_zero_eq (t : Fin A.m) (ht : t.val = 0) (ω ω' : A.Ω) : A.pre t ω = A.pre t ω' := by
  funext u; exact absurd u.2 (by omega)

/-- `a_0 = H(X,Y) + H(Y,V_0) - H(X,Y,V_0) - H(Y)`. -/
lemma a_zero (t : Fin A.m) (ht : t.val = 0) :
    A.a t = ent A.P (fun ω => (A.X ω, A.Y ω)) + ent A.P (fun ω => (A.Y ω, A.V t ω))
      - ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) - ent A.P A.Y := by
  unfold a
  rw [condMutualInfo_map]
  have e : ∀ ω, A.pre t ω = (fun u : Fin t => absurd u.2 (by omega)) := fun ω => by
    funext u; exact absurd u.2 (by omega)
  have h1 : ent A.P (fun ω => (A.X ω, A.Y ω, A.pre t ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.1, q.2.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h2 : ent A.P (fun ω => (A.V t ω, A.Y ω, A.pre t ω)) = ent A.P (fun ω => (A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2, q.1, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.2.1, q.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h3 : ent A.P (fun ω => (A.X ω, A.V t ω, A.Y ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2.2, q.2.1, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.1, q.2.2.1, q.2.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h4 : ent A.P (fun ω => (A.Y ω, A.pre t ω)) = ent A.P A.Y :=
    ent_congr A.P _ _ (fun q => (q, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => q.1) (fun ω => by rw [e ω]) (fun _ => rfl)
  rw [h1, h2, h3, h4]

/-- `b_0 = H(X,Y) + H(X,V_0) - H(X,Y,V_0) - H(X)`. -/
lemma b_zero (t : Fin A.m) (ht : t.val = 0) :
    A.b t = ent A.P (fun ω => (A.X ω, A.Y ω)) + ent A.P (fun ω => (A.X ω, A.V t ω))
      - ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) - ent A.P A.X := by
  unfold b
  rw [condMutualInfo_map]
  have e : ∀ ω, A.pre t ω = (fun u : Fin t => absurd u.2 (by omega)) := fun ω => by
    funext u; exact absurd u.2 (by omega)
  have h1 : ent A.P (fun ω => (A.Y ω, A.X ω, A.pre t ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr A.P _ _ (fun q => (q.2, q.1, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.2.1, q.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h2 : ent A.P (fun ω => (A.V t ω, A.X ω, A.pre t ω)) = ent A.P (fun ω => (A.X ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2, q.1, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.2.1, q.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h3 : ent A.P (fun ω => (A.Y ω, A.V t ω, A.X ω, A.pre t ω)) =
      ent A.P (fun ω => (A.X ω, A.Y ω, A.V t ω)) :=
    ent_congr A.P _ _ (fun q => (q.2.1, q.2.2, q.1, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => (q.2.2.1, q.1, q.2.1)) (fun ω => by rw [e ω]) (fun _ => rfl)
  have h4 : ent A.P (fun ω => (A.X ω, A.pre t ω)) = ent A.P A.X :=
    ent_congr A.P _ _ (fun q => (q, fun u : Fin t => absurd u.2 (by omega)))
      (fun q => q.1) (fun ω => by rw [e ω]) (fun _ => rfl)
  rw [h1, h2, h3, h4]

/-- For a cumulative sequence the whole `V` is equivalent to its last component. -/
lemma hY_eq (hc : A.Cumulative) (last : Fin A.m) (hl : last.val + 1 = A.m) :
    A.hY f = ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.Y ω, A.V last ω))
      - ent A.P (fun ω => (A.Y ω, A.V last ω)) := by
  unfold hY
  rw [condEntropy_map]
  have hle : ∀ u : Fin A.m, u ≤ last := fun u => by change u.val ≤ last.val; omega
  have e1 : ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.Y ω, A.full ω)) =
      ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.Y ω, A.V last ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2.1, fun u => A.proj hc u last q.2.2))
      (fun q => (q.1, q.2.1, q.2.2 last))
      (fun ω => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun u => A.proj_spec hc (hle u) ω)))
      (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.Y ω, A.full ω)) = ent A.P (fun ω => (A.Y ω, A.V last ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, fun u => A.proj hc u last q.2)) (fun q => (q.1, q.2 last))
      (fun ω => Prod.ext rfl (funext fun u => A.proj_spec hc (hle u) ω)) (fun _ => rfl)
  rw [e1, e2]

lemma hX_eq (hc : A.Cumulative) (last : Fin A.m) (hl : last.val + 1 = A.m) :
    A.hX f = ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.X ω, A.V last ω))
      - ent A.P (fun ω => (A.X ω, A.V last ω)) := by
  unfold hX
  rw [condEntropy_map]
  have hle : ∀ u : Fin A.m, u ≤ last := fun u => by change u.val ≤ last.val; omega
  have e1 : ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.X ω, A.full ω)) =
      ent A.P (fun ω => (f (A.X ω) (A.Y ω), A.X ω, A.V last ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, q.2.1, fun u => A.proj hc u last q.2.2))
      (fun q => (q.1, q.2.1, q.2.2 last))
      (fun ω => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun u => A.proj_spec hc (hle u) ω)))
      (fun _ => rfl)
  have e2 : ent A.P (fun ω => (A.X ω, A.full ω)) = ent A.P (fun ω => (A.X ω, A.V last ω)) :=
    ent_congr A.P _ _ (fun q => (q.1, fun u => A.proj hc u last q.2)) (fun q => (q.1, q.2 last))
      (fun ω => Prod.ext rfl (funext fun u => A.proj_spec hc (hle u) ω)) (fun _ => rfl)
  rw [e1, e2]

/-- `L ≥ 0` for every auxiliary sequence. -/
lemma L_nonneg (c : OutConv) : 0 ≤ A.L f c := by
  have ha : ∀ t, 0 ≤ A.a t := fun t => condMutualInfo_nonneg _
  have hb : ∀ t, 0 ≤ A.b t := fun t => condMutualInfo_nonneg _
  have hh : 0 ≤ A.h f c := by
    cases c
    · exact condEntropy_nonneg _
    · exact le_trans (condEntropy_nonneg _) (le_max_left _ _)
  unfold L
  exact add_nonneg hh (Finset.sum_nonneg fun t _ => le_min (ha t) (hb t))

end AuxSeq

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
