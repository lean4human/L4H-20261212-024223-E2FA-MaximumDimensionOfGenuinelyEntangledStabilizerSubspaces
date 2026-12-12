import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (N d : ℕ), 2 ≤ N → ∀ prime : Nat.Prime d,
    letI : NeZero d := ⟨prime.ne_zero⟩
    let Index := Fin N → ZMod d
    let Word := ZMod d × Index × Index
    let root : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
    let operator (w : Word) : Matrix Index Index ℂ :=
      Matrix.of fun u v =>
        if u = (fun n => v n + w.2.1 n) then
          root ^ (w.1 + Finset.sum Finset.univ (fun n : Fin N => w.2.2 n * v n)).val
        else 0
    let fixedSpace (k : ℕ) (G : Fin k → Word) : Submodule ℂ (Index → ℂ) :=
      ⨅ i, LinearMap.fixedSubmodule (operator (G i)).mulVecLin
    let admissible (k : ℕ) (G : Fin k → Word) : Prop :=
      (∀ i j, Commute (operator (G i)) (operator (G j))) ∧
      (∀ c : ℂ,
        Matrix.scalar Index c ∈ Submonoid.closure (Set.range (fun i => operator (G i))) →
        c = 1) ∧
      fixedSpace k G ≠ ⊥ ∧
      (∀ ψ ∈ fixedSpace k G, ψ ≠ 0 →
        ∀ Q : Set (Fin N), Q.Nonempty → Qᶜ.Nonempty →
          ¬ (∃ a : (Q → ZMod d) → ℂ, ∃ b : ((Qᶜ : Set (Fin N)) → ZMod d) → ℂ,
            ∀ u : Index, ψ u = a (fun i => u i.1) * b (fun i => u i.1)))
    let rankBound := (N - 1 + (d - 2)) / (d - 1)
    let kMin := (Nat.sqrt (8 * rankBound) + 3) / 2
    let candidate := d ^ (N - kMin)
    (∃ (k : ℕ) (G : Fin k → Word),
      admissible k G ∧ Module.finrank ℂ (fixedSpace k G) = candidate) ∧
    (∀ (k : ℕ) (G : Fin k → Word),
      admissible k G → Module.finrank ℂ (fixedSpace k G) ≤ candidate)
