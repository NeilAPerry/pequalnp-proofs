import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_18928 : (have x1 : Fin (12 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 : Fin (12 : ℕ)) (x2 : Fin (13 : ℕ)) => x1.succ = x2 ∨ x1.succ = x2 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x1.succ = x2 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x1.succ = x2 + (9 : Fin ((12 : ℕ) + (1 : ℕ))); have x2 : (Fin (25 : ℕ) → Bool) → Prop := fun (x2 : Fin (25 : ℕ) → Bool) => ∃ (x3 : Fin (12 : ℕ)) (x4 : Fin (13 : ℕ)), x1 x3 x4 ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (12 : ℕ) x4) = Bool.true; have x3 : PEqualNP.CircuitLowerBounds.Circuit → ℕ → (Fin (25 : ℕ) → Bool) → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : ℕ) (x5 : Fin (25 : ℕ) → Bool) => (x3.wires (List.ofFn x5)).getD x4 Bool.false; have x4 : Fin (25 : ℕ) → Fin (25 : ℕ) → Bool := fun (x4 x5 : Fin (25 : ℕ)) => Decidable.decide (x5 = x4); ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ) (x8 : Fin (25 : ℕ)), PEqualNP.MetaComplexity.Monotone2 x5 → (∀ (x10 : Fin (25 : ℕ) → Bool), (x3 x5 x6 x10 && x3 x5 x7 x10) = Bool.true ↔ x2 x10) → (∀ (x11 : Fin (25 : ℕ)), x3 x5 x6 (x4 x11) = Bool.true ↔ x11 = x8) → (∃ (x12 : Fin (25 : ℕ)), x3 x5 x7 (x4 x12) = Bool.true) → (∀ (x13 : Fin (25 : ℕ)), x3 x5 x7 (x4 x13) = Bool.true → x2 fun (x15 : Fin (25 : ℕ)) => Decidable.decide (x15 = x8 ∨ x15 = x13)) → (57 : ℕ) ≤ x5.size) := by
    dsimp only
    intro c u v k hm hf hu hex hn
    first
    | exact?
    | apply? <;> first | assumption | decide | omega | solve_by_elim
    | let g : PEqualNP.CircuitLowerBounds.Gate := by
        first | exact .and u v | exact .andGate u v
      let d : PEqualNP.CircuitLowerBounds.Circuit := by
        first
        | exact { c with gates := c.gates ++ [g], output := 25 + c.size }
        | exact { c with gates := c.gates ++ [g], out := 25 + c.size }
        | exact { c with gates := c.gates ++ [g] }
      have hd : PEqualNP.MetaComplexity.Monotone2 d := by
        first
        | simpa [d, g, PEqualNP.MetaComplexity.Monotone2] using hm
        | simp_all [d, g, PEqualNP.MetaComplexity.Monotone2] <;> aesop
      have hlen {G : Type} (gs : List G) (op : List Bool → G → Bool) (bs : List Bool) :
          (gs.foldl (fun ws t => ws ++ [op ws t]) bs).length = bs.length + gs.length := by
        induction gs generalizing bs with
        | nil => simp
        | cons t ts ih => simp [List.foldl, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      have hcLen (x : Fin 25 → Bool) : (c.wires (List.ofFn x)).length = 25 + c.size := by
        unfold PEqualNP.CircuitLowerBounds.Circuit.wires
        rw [hlen] <;> simp [PEqualNP.CircuitLowerBounds.Circuit.size]
      have hw (x : Fin 25 → Bool) : d.wires (List.ofFn x) = c.wires (List.ofFn x) ++
          [(c.wires (List.ofFn x)).getD u false && (c.wires (List.ofFn x)).getD v false] := by
        simp [d, g, PEqualNP.CircuitLowerBounds.Circuit.wires, List.foldl_append] <;> rfl
      have hout (x : Fin 25 → Bool) : (d.wires (List.ofFn x)).getD (25 + c.size) false =
          ((c.wires (List.ofFn x)).getD u false && (c.wires (List.ofFn x)).getD v false) := by
        rw [hw x, ← hcLen x]
        first | simpa [List.getD] | simp [List.getD, List.getElem?_append]
      have hcomputes := hf
      simp_rw [← hout] at hcomputes
      have hlower : 58 ≤ d.size := by
        first
        | exact?
        | apply? <;> first | assumption | decide | omega | solve_by_elim
        | grind +suggestions
      simp [d, PEqualNP.CircuitLowerBounds.Circuit.size] at hlower ⊢ <;> omega
    | by_contra! hsmall
      have hs : c.size ≤ 56 := by omega
      obtain ⟨j, hj⟩ := hex
      have hk := (hu k).2 rfl
      have he := hn j hj
      first | exact? | grind +suggestions [PEqualNP.MetaComplexity.Monotone2, PEqualNP.CircuitLowerBounds.Circuit.size]
