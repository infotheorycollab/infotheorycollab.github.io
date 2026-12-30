import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBounds

/-! The four-column stripe-fallback rule for simultaneous use on every row. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V]

private def activeImageEquiv (active : Finset I) (f : I → V)
    (hf : Set.InjOn f ↑active) :
    {i // i ∈ active} ≃ {v // v ∈ active.image f} :=
  Equiv.ofBijective (fun i => ⟨f i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩) <| by
    constructor
    · intro i j h
      exact Subtype.ext (hf i.2 j.2 (congrArg Subtype.val h))
    · intro v
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp v.2
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩

/-- A finite family of transmissions with distinct sender and receiver
roles and no interfering cross edges is a collision-free schedule. -/
theorem collisionMatchingNumber_ge_of_active_links (G : SimpleGraph V) (active : Finset I)
    (send receive : I → V) (hadj : ∀ i ∈ active, G.Adj (send i) (receive i))
    (hroles : ∀ i ∈ active, ∀ j ∈ active, send i ≠ receive j)
    (hinterfere : ∀ i ∈ active, ∀ j ∈ active, G.Adj (send i) (receive j) → i = j) :
    active.card ≤ collisionMatchingNumber G := by
  have hs : Set.InjOn send ↑active := by
    intro i hi j hj hij
    exact hinterfere i hi j hj (hij ▸ hadj j hj)
  have hr : Set.InjOn receive ↑active := by
    intro i hi j hj hij
    exact hinterfere i hi j hj (hij ▸ hadj i hi)
  let es := activeImageEquiv active send hs
  let er := activeImageEquiv active receive hr
  let schedule : OrientedMatching G := {
    senders := active.image send
    receivers := active.image receive
    disjoint := by
      apply Finset.disjoint_left.mpr
      intro v hsend hrecv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hsend
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hrecv
      exact hroles i hi j hj he.symm
    partner := es.symm.trans er
    adjacent := by
      intro s
      obtain ⟨i, rfl⟩ := es.surjective s
      change G.Adj (send i.1) (er (es.symm (es i))).1
      rw [es.symm_apply_apply]
      exact hadj i.1 i.2 }
  have hfree : schedule.CollisionFree := by
    intro s r he
    obtain ⟨i, rfl⟩ := es.surjective s
    obtain ⟨j, rfl⟩ := er.surjective r
    have hij : i = j := Subtype.ext (hinterfere i.1 i.2 j.1 j.2 he)
    change er (es.symm (es i)) = er j
    rw [es.symm_apply_apply, hij]
  have hcard : schedule.senders.card = active.card := Finset.card_image_of_injOn hs
  unfold collisionMatchingNumber
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨S, -, rfl⟩
    have h := S.twice_card_le
    omega
  · exact ⟨schedule, hfree, hcard⟩

/-- A column is represented by its residue modulo four and its stripe
index. The third coordinate is the cyclic row. -/
abbrev FadingStripeVertex (B R : Type*) := Fin 4 × B × R

variable {B R : Type*}

def stripeEast (nextBlock : Equiv.Perm B) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  (v.1 + 1, if v.1 = 3 then nextBlock v.2.1 else v.2.1, v.2.2)

def stripeWest (nextBlock : Equiv.Perm B) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  (v.1 - 1, if v.1 = 0 then nextBlock.symm v.2.1 else v.2.1, v.2.2)

def stripeNorth (nextRow : Equiv.Perm R) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  (v.1, v.2.1, nextRow v.2.2)

def stripeSouth (nextRow : Equiv.Perm R) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  (v.1, v.2.1, nextRow.symm v.2.2)

private theorem stripeEast_ne (nextBlock : Equiv.Perm B) (v : FadingStripeVertex B R) :
    stripeEast nextBlock v ≠ v := by
  intro h
  have h' := congrArg Prod.fst h
  have h₄ : ∀ c : Fin 4, c + 1 ≠ c := by decide
  exact h₄ v.1 h'

/-- ON horizontal bonds are indexed by their western endpoints, and ON
vertical bonds by their southern endpoints, with toroidal successors. -/
def fadingStripeGraph (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (hrow : ∀ r, nextRow r ≠ r) (horizontal vertical : FadingStripeVertex B R → Bool) :
    SimpleGraph (FadingStripeVertex B R) where
  Adj v w := (stripeEast nextBlock v = w ∧ horizontal v = true) ∨
    (stripeEast nextBlock w = v ∧ horizontal w = true) ∨
    (stripeNorth nextRow v = w ∧ vertical v = true) ∨
    (stripeNorth nextRow w = v ∧ vertical w = true)
  symm := ⟨by intro v w; tauto⟩
  loopless := ⟨by
    intro v h
    have he := stripeEast_ne nextBlock v
    have hn : stripeNorth nextRow v ≠ v := fun h => hrow v.2.2 (congrArg (fun v => v.2.2) h)
    tauto⟩

/-- Origins at residues 1 and 3 are primary bonds. Origins at residues
0 and 2 use the adjacent-primary and vertical-interference guards. -/
def fadingStripeActive (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
    (horizontal vertical : FadingStripeVertex B R → Bool) (v : FadingStripeVertex B R) : Prop :=
  horizontal v = true ∧
    (if v.1 = 0 then
      horizontal (stripeWest nextBlock v) = false ∧ horizontal (stripeEast nextBlock v) = false ∧
      (vertical (stripeEast nextBlock v) = false ∨
        horizontal (stripeNorth nextRow (stripeEast nextBlock v)) = false) ∧
      (vertical (stripeSouth nextRow (stripeEast nextBlock v)) = false ∨
        horizontal (stripeSouth nextRow (stripeEast nextBlock v)) = false)
    else if v.1 = 2 then
      horizontal (stripeWest nextBlock v) = false ∧ horizontal (stripeEast nextBlock v) = false ∧
      (vertical v = false ∨ horizontal (stripeWest nextBlock (stripeNorth nextRow v)) = false) ∧
      (vertical (stripeSouth nextRow v) = false ∨
        horizontal (stripeWest nextBlock (stripeSouth nextRow v)) = false)
    else True)

def fadingStripeSender (nextBlock : Equiv.Perm B) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  if v.1 = 3 then stripeEast nextBlock v else v

def fadingStripeReceiver (nextBlock : Equiv.Perm B) (v : FadingStripeVertex B R) : FadingStripeVertex B R :=
  if v.1 = 3 then v else stripeEast nextBlock v

variable (nextBlock : Equiv.Perm B) (nextRow : Equiv.Perm R)
  (horizontal vertical : FadingStripeVertex B R → Bool)

private theorem fadingStripe_roles (i j : FadingStripeVertex B R)
    (hi : fadingStripeActive nextBlock nextRow horizontal vertical i)
    (hj : fadingStripeActive nextBlock nextRow horizontal vertical j) :
    fadingStripeSender nextBlock i ≠ fadingStripeReceiver nextBlock j := by
  rcases i with ⟨ci, bi, yi⟩
  rcases j with ⟨cj, bj, yj⟩
  fin_cases ci <;> fin_cases cj <;>
    norm_num [fadingStripeSender, fadingStripeReceiver, fadingStripeActive, stripeEast, stripeWest,
      stripeNorth, stripeSouth, Prod.mk.injEq] at hi hj ⊢ <;> grind

private theorem fadingStripe_interference (hrow : ∀ r, nextRow r ≠ r) (i j : FadingStripeVertex B R)
    (hi : fadingStripeActive nextBlock nextRow horizontal vertical i)
    (hj : fadingStripeActive nextBlock nextRow horizontal vertical j)
    (he : (fadingStripeGraph nextBlock nextRow hrow horizontal vertical).Adj
      (fadingStripeSender nextBlock i) (fadingStripeReceiver nextBlock j)) : i = j := by
  rcases i with ⟨ci, bi, yi⟩
  rcases j with ⟨cj, bj, yj⟩
  fin_cases ci <;> fin_cases cj <;>
    norm_num [fadingStripeGraph, fadingStripeSender, fadingStripeReceiver, fadingStripeActive,
      stripeEast, stripeWest, stripeNorth, stripeSouth, Prod.mk.injEq] at hi hj he <;>
    simp only [Prod.mk.injEq] <;> grind

open Classical in
/-- The all-row fallback schedule has one valid directed transmission for
every active horizontal origin. -/
theorem fadingStripe_card_le_matching [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (hrow : ∀ r, nextRow r ≠ r) :
    (Finset.univ.filter (fadingStripeActive nextBlock nextRow horizontal vertical)).card ≤
      collisionMatchingNumber (fadingStripeGraph nextBlock nextRow hrow horizontal vertical) := by
  classical
  apply collisionMatchingNumber_ge_of_active_links _ _ (fadingStripeSender nextBlock)
    (fadingStripeReceiver nextBlock)
  · intro v hv
    have hon := (Finset.mem_filter.mp hv).2.1
    by_cases hc : v.1 = 3
    · exact Or.inr (Or.inl (by simpa [fadingStripeSender, fadingStripeReceiver, hc] using hon))
    · exact Or.inl (by simpa [fadingStripeSender, fadingStripeReceiver, hc] using hon)
  · intro i hi j hj
    exact fadingStripe_roles nextBlock nextRow horizontal vertical i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · intro i hi j hj he
    exact fadingStripe_interference nextBlock nextRow horizontal vertical hrow i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he

/-- A retained subfamily of the stripe schedule transports across an
embedding that preserves adjacency on its transmitter and receiver pairs. -/
theorem fadingStripe_selection_le_matching (hrow : ∀ r, nextRow r ≠ r)
    (selected : Finset (FadingStripeVertex B R))
    (hselected : ∀ v ∈ selected, fadingStripeActive nextBlock nextRow horizontal vertical v)
    (G : SimpleGraph V) (e : FadingStripeVertex B R ↪ V)
    (hadj : ∀ i ∈ selected, ∀ j ∈ selected,
      G.Adj (e (fadingStripeSender nextBlock i)) (e (fadingStripeReceiver nextBlock j)) ↔
        (fadingStripeGraph nextBlock nextRow hrow horizontal vertical).Adj
          (fadingStripeSender nextBlock i) (fadingStripeReceiver nextBlock j)) :
    selected.card ≤ collisionMatchingNumber G := by
  apply collisionMatchingNumber_ge_of_active_links G selected (e ∘ fadingStripeSender nextBlock)
    (e ∘ fadingStripeReceiver nextBlock)
  · intro v hv
    apply (hadj v hv v hv).mpr
    have hon := (hselected v hv).1
    by_cases hc : v.1 = 3
    · exact Or.inr (Or.inl (by simpa [fadingStripeSender, fadingStripeReceiver, hc] using hon))
    · exact Or.inl (by simpa [fadingStripeSender, fadingStripeReceiver, hc] using hon)
  · intro i hi j hj h
    exact fadingStripe_roles nextBlock nextRow horizontal vertical i j (hselected i hi) (hselected j hj) (e.injective h)
  · intro i hi j hj he
    exact fadingStripe_interference nextBlock nextRow horizontal vertical hrow i j
      (hselected i hi) (hselected j hj) ((hadj i hi j hj).mp he)

open Lean Elab Command in
run_cmd do
  for theoremName in [``collisionMatchingNumber_ge_of_active_links, ``fadingStripe_card_le_matching,
      ``fadingStripe_selection_le_matching] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
