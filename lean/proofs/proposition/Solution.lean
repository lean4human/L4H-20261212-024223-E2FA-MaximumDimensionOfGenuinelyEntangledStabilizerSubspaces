-- trureturing-ref: dd88aae470f1c0ccd0de1763c71247e320b1b0e4
import Target
import Stabilizer

open D5.S3.Quantum.Codes.StabilizerGenuineEntanglementCommutationRank
open Module E2FA

theorem wishpool_solution : wishpool_target_prop := by
  intro N d hN prime
  let : Fact d.Prime := ⟨prime⟩
  let fixed (k : ℕ) (G : Fin k → Word N d) :=
    ⨅ i, LinearMap.fixedSubmodule (op (G i)).mulVecLin
  have eq (k : ℕ) (G : Fin k → Word N d) :
      fixed k G = stabilizerSubspace (ofWord ∘ G) := by
    unfold fixed stabilizerSubspace
    simp only [back, Function.comp_apply]
  constructor
  · obtain ⟨k,G,hs,hv,he,hd⟩ := construction N d hN prime
    have ef : fixed k (toWord ∘ G) = stabilizerSubspace G := eq k (toWord ∘ G)
    refine ⟨k, toWord ∘ G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      change Commute (op (toWord (G i))) (op (toWord (G j)))
      rw [← bridge, ← bridge]
      exact hs.1 i j
    · intro c hc
      change Matrix.scalar (Idx N d) c ∈ Submonoid.closure
        (Set.range fun i => op (toWord (G i))) at hc
      simp only [← bridge] at hc
      exact hs.2 _ hc c rfl
    · exact show fixed k (toWord ∘ G) ≠ ⊥ by rwa [ef]
    · change ent (fixed k (toWord ∘ G))
      rwa [ef]
    · change finrank ℂ (fixed k (toWord ∘ G)) = d ^ (N - threshold N d)
      rwa [ef]
  · intro k G ha
    have hv : fixed k G ≠ ⊥ := ha.2.2.1
    have he : ent (fixed k G) := ha.2.2.2
    change finrank ℂ (fixed k G) ≤ d ^ (N - threshold N d)
    rw [eq] at hv he ⊢
    exact upper hN (ofWord ∘ G) hv he
