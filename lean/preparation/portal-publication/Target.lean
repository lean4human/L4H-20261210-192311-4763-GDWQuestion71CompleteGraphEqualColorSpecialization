import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

open Finset

def GDW71.children {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (upper : Finset V) : Finset P.parts :=
  P.parts.attach.filter fun lower => lower.val ⊆ upper

theorem GDW71.children_self
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (upper : P.parts) :
    GDW71.children P upper.val = {upper} := by
  ext lower
  simp only [GDW71.children, mem_filter, mem_attach, true_and, mem_singleton]
  constructor
  · intro hle
    apply Subtype.ext
    exact P.disjoint.eq_of_le lower.property upper.property
      (P.ne_bot lower.property) hle
  · rintro rfl
    exact Subset.rfl

/- Refinement gives every lower block a unique containing upper block. -/
noncomputable def GDW71.parentBlock
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hPQ : P ≤ Q)
    (lower : P.parts) : Q.parts :=
  ⟨(hPQ lower.property).choose, (hPQ lower.property).choose_spec.1⟩

theorem GDW71.parentBlock_eq_of_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Finpartition (univ : Finset V)} (hPQ : P ≤ Q)
    (lower : P.parts) (upper : Q.parts) (hsub : lower.val ⊆ upper.val) :
    GDW71.parentBlock hPQ lower = upper := by
  apply Subtype.ext
  by_contra hne
  have hdisjoint := Q.disjoint (GDW71.parentBlock hPQ lower).property upper.property hne
  obtain ⟨vertex, hvertex⟩ := nonempty_iff_ne_empty.mpr (P.ne_bot lower.property)
  exact Finset.disjoint_left.mp hdisjoint
    ((hPQ lower.property).choose_spec.2 hvertex) (hsub hvertex)

theorem GDW71.parentBlock_trans
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (lower : P.parts) :
    GDW71.parentBlock hQR (GDW71.parentBlock hPQ lower) = GDW71.parentBlock (hPQ.trans hQR) lower := by
  apply Subtype.ext
  by_contra hne
  have hdisjoint := R.disjoint
    (GDW71.parentBlock hQR (GDW71.parentBlock hPQ lower)).property
    (GDW71.parentBlock (hPQ.trans hQR) lower).property hne
  obtain ⟨vertex, hvertex⟩ := nonempty_iff_ne_empty.mpr (P.ne_bot lower.property)
  exact Finset.disjoint_left.mp hdisjoint
    ((hQR (GDW71.parentBlock hPQ lower).property).choose_spec.2
      ((hPQ lower.property).choose_spec.2 hvertex))
    ((hPQ.trans hQR lower.property).choose_spec.2 hvertex)

theorem GDW71.parentBlock_mem_children
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (upper : R.parts)
    {lower : P.parts} (hlower : lower ∈ GDW71.children P upper.val) :
    GDW71.parentBlock hPQ lower ∈ GDW71.children Q upper.val := by
  simp only [GDW71.children, mem_filter, mem_attach, true_and] at hlower ⊢
  have hparent : GDW71.parentBlock (hPQ.trans hQR) lower = upper :=
    GDW71.parentBlock_eq_of_subset (hPQ.trans hQR) lower upper
      hlower
  rw [← hparent, ← GDW71.parentBlock_trans hPQ hQR lower]
  exact (hQR (GDW71.parentBlock hPQ lower).property).choose_spec.2

theorem GDW71.children_parent_fiber
    {V : Type*} [Fintype V] [DecidableEq V]
    {P Q R : Finpartition (univ : Finset V)}
    (hPQ : P ≤ Q) (upper : R.parts) {middle : Q.parts}
    (hmiddle : middle ∈ GDW71.children Q upper.val) :
    (GDW71.children P upper.val).filter (fun lower => GDW71.parentBlock hPQ lower = middle) =
      GDW71.children P middle.val := by
  ext lower
  simp only [mem_filter, GDW71.children, mem_attach, true_and]
  simp only [GDW71.children, mem_filter, mem_attach, true_and] at hmiddle
  constructor
  · rintro ⟨_, heq⟩
    rw [← heq]
    exact (hPQ lower.property).choose_spec.2
  · intro hsub
    exact ⟨hsub.trans hmiddle, GDW71.parentBlock_eq_of_subset hPQ lower middle hsub⟩

/-- Each actual block is connected in isolation and has a weak composition of
its cardinality minus one. Each coordinate is bounded by the ambient cardinality.
Weights off the actual blocks have a unique zero representation. -/
structure GDW71.MultiweightedBond {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (G : SimpleGraph V) where
  partition : Finpartition (univ : Finset V)
  weight : Finset V → Fin r → Fin (Fintype.card V + 1)
  weight_sum : ∀ B ∈ partition.parts, (∑ c, (weight B c : ℕ)) = B.card - 1
  weight_off : ∀ B ∉ partition.parts, ∀ c, weight B c = 0
  connected : ∀ B ∈ partition.parts, (G.induce (B : Set V)).Connected

theorem GDW71.data_injective
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V} :
    Function.Injective (fun P : GDW71.MultiweightedBond r G => (P.partition, P.weight)) := by
  rintro ⟨p, w, hs, hz, hc⟩ ⟨q, v, hs', hz', hc'⟩ h
  change (p, w) = (q, v) at h
  cases h
  rfl

noncomputable instance GDW71.decidableEq
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) :
    DecidableEq (GDW71.MultiweightedBond r G) :=
  GDW71.data_injective.decidableEq

noncomputable instance GDW71.fintype
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : Fintype (GDW71.MultiweightedBond r G) :=
  Fintype.ofInjective _ GDW71.data_injective

theorem GDW71.ext_weights
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    {P Q : GDW71.MultiweightedBond r G} (hp : P.partition = Q.partition)
    (hw : ∀ B ∈ P.partition.parts, ∀ c, P.weight B c = Q.weight B c) : P = Q := by
  apply GDW71.data_injective
  refine Prod.ext hp ?_
  funext B c
  change P.weight B c = Q.weight B c
  by_cases hb : B ∈ P.partition.parts
  · exact hw B hb c
  · rw [P.weight_off B hb, Q.weight_off B (hp ▸ hb)]

noncomputable def GDW71.childSum
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    (P : GDW71.MultiweightedBond r G) (B : Finset V) (c : Fin r) : ℕ :=
  ∑ A ∈ GDW71.children P.partition B, (P.weight A.val c : ℕ)

noncomputable def GDW71.Refines
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    (P Q : GDW71.MultiweightedBond r G) : Prop :=
  P.partition ≤ Q.partition ∧
    ∀ B : Q.partition.parts, ∀ c, GDW71.childSum P B.val c ≤ (Q.weight B.val c : ℕ)

noncomputable instance GDW71.instLE
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) :
    LE (GDW71.MultiweightedBond r G) :=
  ⟨GDW71.Refines⟩

theorem GDW71.childSum_self
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    (P : GDW71.MultiweightedBond r G) (B : P.partition.parts)
    (c : Fin r) : GDW71.childSum P B.val c = (P.weight B.val c : ℕ) := by
  rw [GDW71.childSum, GDW71.children_self, sum_singleton]

theorem GDW71.childSum_decompose
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    (P Q R : GDW71.MultiweightedBond r G)
    (hPQ : P.partition ≤ Q.partition) (hQR : Q.partition ≤ R.partition)
    (B : R.partition.parts) (c : Fin r) :
    GDW71.childSum P B.val c =
      ∑ A ∈ GDW71.children Q.partition B.val, GDW71.childSum P A.val c := by
  classical
  symm
  calc
    _ = ∑ A ∈ GDW71.children Q.partition B.val,
          ∑ D ∈ (GDW71.children P.partition B.val).filter (fun D => GDW71.parentBlock hPQ D = A),
            (P.weight D.val c : ℕ) := by
      apply sum_congr rfl
      intro A hA
      rw [GDW71.children_parent_fiber hPQ B hA]
      rfl
    _ = _ := sum_fiberwise_of_maps_to
      (fun _ hD => GDW71.parentBlock_mem_children hPQ hQR B hD) _

noncomputable instance GDW71.instPartialOrder
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : PartialOrder (GDW71.MultiweightedBond r G) where
  le_refl P := ⟨le_rfl, fun B c => (GDW71.childSum_self P B c).le⟩
  le_trans P Q R hPQ hQR := by
    change GDW71.Refines P Q at hPQ
    change GDW71.Refines Q R at hQR
    refine ⟨hPQ.1.trans hQR.1, fun B c => ?_⟩
    rw [GDW71.childSum_decompose P Q R hPQ.1 hQR.1 B c]
    exact (sum_le_sum fun A _ => hPQ.2 A c).trans (hQR.2 B c)
  le_antisymm P Q hPQ hQP := by
    change GDW71.Refines P Q at hPQ
    change GDW71.Refines Q P at hQP
    have hp := le_antisymm hPQ.1 hQP.1
    apply GDW71.ext_weights hp
    intro B hB c
    have hBQ : B ∈ Q.partition.parts := hp ▸ hB
    have hp1 := hPQ.2 ⟨B, hBQ⟩ c
    have hp2 := hQP.2 ⟨B, hB⟩ c
    change GDW71.childSum P B c ≤ _ at hp1
    change GDW71.childSum Q B c ≤ _ at hp2
    rw [GDW71.childSum_self P ⟨B, hB⟩ c] at hp1
    rw [GDW71.childSum_self Q ⟨B, hBQ⟩ c] at hp2
    exact Fin.ext (le_antisymm hp1 hp2)

noncomputable def GDW71.singletonZero
    {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (G : SimpleGraph V) : GDW71.MultiweightedBond r G where
  partition := ⊥
  weight := fun _ _ => 0
  weight_sum := by
    intro B hB
    obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    simp
  weight_off := by simp
  connected := by
    intro block hblock
    change block ∈ (⊥ : Finpartition (univ : Finset V)).parts at hblock
    obtain ⟨vertex, _, rfl⟩ := Finpartition.mem_bot_iff.mp hblock
    refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨vertex, by simp⟩⟩
    intro left right
    have heq : left = right := Subtype.ext (by
      have hleft : left.val = vertex := by simpa using left.property
      have hright : right.val = vertex := by simpa using right.property
      exact hleft.trans hright.symm)
    subst right
    exact SimpleGraph.Reachable.rfl

noncomputable instance GDW71.instOrderBot
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : OrderBot (GDW71.MultiweightedBond r G) where
  bot := GDW71.singletonZero r G
  bot_le P := by
    change GDW71.Refines (GDW71.singletonZero r G) P
    refine ⟨bot_le, fun B c => ?_⟩
    simp [GDW71.childSum, GDW71.singletonZero]

noncomputable instance GDW71.instLocallyFiniteOrder
    {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V) : LocallyFiniteOrder (GDW71.MultiweightedBond r G) := by
  classical
  exact Fintype.toLocallyFiniteOrder

abbrev GDW71.CompleteBond (n r : ℕ) :=
  GDW71.MultiweightedBond r (SimpleGraph.completeGraph (Fin n))

/-- The finite-color form of the specialization in equation (7.1). -/
noncomputable def GDW71.specialization (n r : ℕ) : Polynomial ℚ :=
  ∑ P : GDW71.CompleteBond n r,
    Polynomial.C (((IncidenceAlgebra.mu ℤ) (⊥ : GDW71.CompleteBond n r) P : ℤ) : ℚ) *
      Polynomial.X ^ (n - P.partition.parts.card)

abbrev GDW71.Marker := Polynomial ℚ

/-- For r = q + 2 this is P_r, viewed as a series in the coefficient variable. -/
noncomputable def GDW71.inverseFactor (q : ℕ) : PowerSeries GDW71.Marker :=
  PowerSeries.mk fun j =>
    algebraMap ℚ GDW71.Marker ((q.choose j : ℚ) / ((j + 1).factorial : ℚ))

noncomputable def GDW71.reciprocalFactor (q : ℕ) (t : GDW71.Marker) :
    PowerSeries GDW71.Marker :=
  PowerSeries.invOfUnit (PowerSeries.rescale t (GDW71.inverseFactor q)) 1

/-- The source question has n + 1 vertices and q + 3 colors. -/
def wishpool_target_prop : Prop :=
  ∀ n q : ℕ,
    GDW71.specialization (n + 1) (q + 3) =
      (n.factorial : GDW71.Marker) *
        PowerSeries.coeff n
          (PowerSeries.rescale (1 - (n + 1 : GDW71.Marker) * Polynomial.X)
              (PowerSeries.exp GDW71.Marker) *
            GDW71.reciprocalFactor (q + 1) Polynomial.X ^ (n + 1))
