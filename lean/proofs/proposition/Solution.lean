-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.WeightedBond.CompleteGraphSpecialization

open D5.S3.Combinatorics.WeightedBond

private noncomputable def gdw71CompleteOrderIso (n r : ℕ) :
    GDW71.CompleteBond n r ≃o CompleteBond n r where
  toFun P := ⟨P.partition, P.weight, P.weight_sum, P.weight_off, P.connected⟩
  invFun P := ⟨P.partition, P.weight, P.weight_sum, P.weight_off, P.connected⟩
  left_inv P := by
    cases P
    rfl
  right_inv P := by
    cases P
    rfl
  map_rel_iff' := by
    intro P Q
    change MultiweightedBond.Refines _ _ ↔ GDW71.Refines P Q
    simp only [MultiweightedBond.Refines, GDW71.Refines,
      MultiweightedBond.childSum, GDW71.childSum, GDW71.children,
      D5.S0.Certificates.GonzalezDLeonWachsWeightedBondSource.children] <;> rfl

private theorem gdw71Specialization_eq (n r : ℕ) :
    GDW71.specialization n r = psiComplete n r := by
  unfold GDW71.specialization psiComplete
  apply Fintype.sum_equiv (gdw71CompleteOrderIso n r).toEquiv
  intro P
  rw [MultiweightedBond.mu_bot_orderIso (gdw71CompleteOrderIso n r) P] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n q
  rw [gdw71Specialization_eq, ← sourceSpecialization_eq]
  exact (result n (q + 1)).1
