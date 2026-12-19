import Mathlib
import D5.S3.Quantum.Codes.StabilizerGenuineEntanglementCommutationRank

/- Makuta, Kuzaka and Augusiak, Quantum 7, 915 (2023), Conjecture 2.
The commutation rank bound is the Trureturing theorem for Conjecture 1.
The construction uses differences of consecutive alternating forms. -/
open D5.S3.Quantum.Codes.StabilizerGenuineEntanglementCommutationRank
open D5.S3.Observer.WindowRegister
open D5.S3.Quantum.Algebra.WeylDisplacement
open D5.S3.Quantum.Algebra.WeylPhaseArithmetic
open Module

-- Integer ceiling and triangular capacity in equations (42) and (43).
namespace E2FA
def count (n p : ℕ) := (n - 1 + (p - 2)) / (p - 1)
def threshold (n p : ℕ) := (Nat.sqrt (8 * count n p) + 3) / 2

theorem count_le {n p k : ℕ} (hp : 2 ≤ p) :
    count n p ≤ k ↔ n - 1 ≤ (p - 1) * k := by
  rw [count, Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p - 1)]
  omega

theorem sqrt_threshold {r k : ℕ} (hr : 0 < r) :
    (Nat.sqrt (8 * r) + 3) / 2 ≤ k ↔ 2 * r ≤ k * (k - 1) := by
  have hlo := Nat.sqrt_le (8 * r)
  have hhi := Nat.lt_succ_sqrt (8 * r)
  cases k with
  | zero => simp [hr.ne']
  | succ k =>
    rw [Nat.succ_sub_one]
    constructor
    · intro h
      have hs : Nat.sqrt (8 * r) + 1 ≤ 2 * k + 1 := by omega
      have hsq := Nat.mul_self_le_mul_self hs
      nlinarith
    · intro h
      by_contra! hbad
      have hs : 2 * k + 1 ≤ Nat.sqrt (8 * r) := by omega
      have hsq := Nat.mul_self_le_mul_self hs
      nlinarith

theorem threshold_le {n p k : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    threshold n p ≤ k ↔ count n p ≤ k.choose 2 := by
  have hr : 0 < count n p := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    have := (count_le (n := n) (k := 0) hp).mp h.le
    simp at this
    omega
  rw [threshold, sqrt_threshold hr, Nat.choose_two_right]
  omega

theorem threshold_iff {n p k : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    threshold n p ≤ k ↔ n - 1 ≤ (p - 1) * k.choose 2 :=
  (threshold_le hn hp).trans (count_le hp)

theorem threshold_bounds {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    2 ≤ threshold n p ∧ threshold n p ≤ n := by
  constructor
  · by_contra! h
    have := (threshold_iff (k := 1) hn hp).mp (by omega)
    simp at this
    omega
  · rw [threshold_iff hn hp]
    have h : n - 1 ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      have := Nat.mul_le_mul_right (n - 1) hn
      omega
    exact h.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem dimension_le {n p k : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p)
    (h : count n p ≤ k.choose 2) :
    p ^ (n-k) ≤ p ^ (n-threshold n p) :=
  Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left ((threshold_le hn hp).mpr h) _)

end E2FA

-- Relate the two Pauli conventions and count unordered commutation vectors.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

abbrev Idx (n p : ℕ) := Fin n → ZMod p
abbrev Word (n p : ℕ) := ZMod p × Idx n p × Idx n p
def ofWord (w : Word n p) : PauliWord n p := ⟨w.1,w.2.1,w.2.2⟩
def toWord (w : PauliWord n p) : Word n p := (w.phase,w.x,w.z)

def op (w : Word n p) : Matrix (Idx n p) (Idx n p) ℂ :=
  Matrix.of fun u v =>
    if u = (fun i => v i + w.2.1 i) then
      windowRoot p ^ (w.1 + ∑ i, w.2.2 i * v i).val
    else 0

lemma shift_entry (m : ℕ) (u v : ZMod p) :
    (shiftMatrix p ^ m) u v = if u = v + m then 1 else 0 := by
  induction m generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (u - 1)]
    · rw [ih]
      simp only [shiftMatrix, Matrix.circulant_apply, sub_sub_cancel, ite_true, one_mul,
        Nat.cast_succ, ← add_assoc, eq_comm (a := u - 1), eq_sub_iff_add_eq]
      simp only [eq_comm (a := u)]
    · intro b _ hb
      have : u - b ≠ 1 := by
        intro he
        exact hb (by rw [eq_sub_iff_add_eq, add_comm, ← he, sub_add_cancel])
      simp [shiftMatrix, Matrix.circulant_apply, this]
    · simp

lemma local_entry (x z u v : ZMod p) :
    displacement p x z u v = if u = v + x then windowRoot p ^ (z * v).val else 0 := by
  rw [displacement, clockMatrix, Matrix.diagonal_pow, Matrix.mul_diagonal, shift_entry,
    ZMod.natCast_zmod_val]
  split
  · rw [one_mul, Pi.pow_apply, ← pow_mul, ZMod.val_mul, mul_comm v.val]
    have h := pow_mod_orderOf (windowRoot p) (z.val * v.val)
    rw [← (windowRoot_isPrimitiveRoot p).eq_orderOf] at h
    exact h.symm
  · simp

lemma phaseSum {α : Type} (s : Finset α) (f : α → ZMod p) :
    windowRoot p ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, windowRoot p ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, windowRoot_pow_val_add, ih]

lemma bridge (w : PauliWord n p) : pauliWordOperator w = op (toWord w) := by
  ext u v
  change _ = if u = fun i => v i + w.x i then windowRoot p ^ (w.phase + ∑ i, w.z i * v i).val else 0
  simp only [pauliWordOperator, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, local_entry]
  by_cases h : u = fun i => v i + w.x i
  · subst u
    simp only [ite_true, windowRoot_pow_val_add, phaseSum]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change u i ≠ v i + w.x i at hi
    suffices (∏ j, if u j = v j + w.x j then windowRoot p ^ (w.z j * v j).val else (0 : ℂ)) = 0 by rw [this, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

lemma pairs_card (k : ℕ) : (pairs k).card = k.choose 2 := by
  let s := pairs k
  let t := s.image Prod.swap
  have ht : t.card = s.card := Finset.card_image_of_injective _ Prod.swap_injective
  have hd : Disjoint s t := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ hs ht'
    obtain ⟨⟨a,b⟩, hab, h⟩ := Finset.mem_image.mp ht'
    cases h
    exact (lt_asymm (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hab).2)
  have hu : s ∪ t = (Finset.univ : Finset (Fin k)).offDiag := by
    ext ⟨i,j⟩
    simp [s, t, pairs, Finset.mem_offDiag, -lt_or_lt_iff_ne, ne_iff_lt_or_gt, and_comm]
  have h := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd, ht, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at h
  rw [Nat.choose_two_right]
  change s.card = _
  have he : k * (k-1) = k*k-k := by rw [Nat.mul_sub, mul_one]
  omega

def reps (G : Fin k → PauliWord n p) :=
  (pairs k).image (fun ij => commutationVector (G ij.1) (G ij.2))

lemma sub_span (G : Fin k → PauliWord n p) :
    commutationSpace G ≤ Submodule.span (ZMod p) (reps G : Set (Idx n p)) := by
  let f : Fin k × Fin k → Idx n p := fun ij => commutationVector (G ij.1) (G ij.2)
  let S := (pairs k).image f
  have le : commutationSpace G ≤ Submodule.span (ZMod p) (S : Set (Idx n p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change commutationVector (G i) (G j) ∈ Submodule.span (ZMod p) (S : Set (Idx n p))
    have hs (a b : Fin k) (h : a < b) :
        commutationVector (G a) (G b) ∈ Submodule.span (ZMod p) (S : Set (Idx n p)) :=
      Submodule.subset_span (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
    rcases lt_trichotomy i j with h|h|h
    · exact hs _ _ h
    · subst j
      have he : commutationVector (G i) (G i) = 0 := by
        ext a
        change (G i).z a * (G i).x a - (G i).x a * (G i).z a = 0
        ring
      rw [he]
      exact Submodule.zero_mem _
    · have he : commutationVector (G i) (G j) = - commutationVector (G j) (G i) := by
        ext a
        change (G i).z a * (G j).x a - (G i).x a * (G j).z a =
          -((G j).z a * (G i).x a - (G j).x a * (G i).z a)
        ring
      rw [he]
      exact Submodule.neg_mem _ (hs _ _ h)
  exact le

lemma spanBound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Submodule F V) (s : Finset V)
    (hs : S ≤ Submodule.span F (s : Set V)) : finrank F S ≤ s.card := by
  apply (Submodule.finrank_mono hs).trans
  simpa only [Finset.toFinset_coe] using (finrank_span_le_card (R := F) (s : Set V))

lemma comm_rank (G : Fin k → PauliWord n p) :
    finrank (ZMod p) (commutationSpace G) ≤ k.choose 2 := by
  have hcard : (reps G).card ≤ (pairs k).card := Finset.card_image_le
  exact (spanBound (commutationSpace G) (reps G) (sub_span G)).trans
    (hcard.trans (pairs_card k).le)

lemma generator_lower (hn : 2 ≤ n) (G : Fin k → PauliWord n p)
    (hs : IsStabilizer G) (he : genuinelyEntangled G) :
    threshold n p ≤ k := by
  have hp := Fact.out (p := p.Prime)
  exact (threshold_le hn hp.two_le).mpr
    ((result n p k (by omega) hp G hs he).trans (comm_rank G))

end
end E2FA

-- All labels fixing a nonzero subspace form a vector space with unique phases.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

abbrev Label (n p : ℕ) := Idx n p × Idx n p
abbrev Space (n p : ℕ) := Submodule ℂ (Idx n p → ℂ)
def mat (r : ZMod p) (a : Label n p) := pauliWordOperator (PauliWord.mk r a.1 a.2)
def cross (a b : Label n p) := ∑ i, a.2 i * b.1 i

lemma mat_zero : mat (0 : ZMod p) (0 : Label n p) = 1 := by
  ext i j
  rw [mat, bridge]
  simp [op, toWord, Matrix.one_apply]

lemma mat_mul (r s : ZMod p) (a b : Label n p) :
    mat r a * mat s b = mat (r+s+cross a b) (a+b) := by
  unfold mat
  rw [pauli_word_mul]
  ext i j
  simp only [pauliWordOperator, wordMul, cross, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, windowRoot_pow_val_add, Prod.fst_add, Prod.snd_add]
  ring

def fixes (V : Space n p) (A : Matrix (Idx n p) (Idx n p) ℂ) :=
  ∀ v ∈ V, A.mulVecLin v = v

lemma fix_one (V : Space n p) : fixes V 1 := by
  intro v _
  rw [Matrix.mulVecLin_one]
  rfl

lemma fix_mul {V : Space n p} {A B : Matrix (Idx n p) (Idx n p) ℂ}
    (ha : fixes V A) (hb : fixes V B) : fixes V (A * B) := by
  intro v hv
  rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, hb v hv, ha v hv]

lemma fix_unique {V : Space n p} (hv : V ≠ ⊥) {a : Label n p} {r s : ZMod p}
    (hr : fixes V (mat r a)) (hs : fixes V (mat s a)) : r = s := by
  obtain ⟨v,hv',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  let A := Matrix.of fun u w : Idx n p =>
    ∏ i, displacement p (a.1 i) (a.2 i) (u i) (w i)
  have h (t : ZMod p) (ht : fixes V (mat t a)) :
      windowRoot p ^ t.val • A.mulVec v = v := by
    have hh := ht v hv'
    change (windowRoot p ^ t.val • A).mulVec v = v at hh
    rwa [Matrix.smul_mulVec] at hh
  have hA : A.mulVec v ≠ 0 := by
    intro hz
    exact hne ((h r hr).symm.trans (by rw [hz, smul_zero]))
  exact ZMod.val_injective p ((windowRoot_isPrimitiveRoot p).pow_inj
    r.val_lt s.val_lt (smul_left_injective ℂ hA ((h r hr).trans (h s hs).symm)))

def labels (V : Space n p) : Submodule (ZMod p) (Label n p) where
  carrier := {a | ∃ r, fixes V (mat r a)}
  zero_mem' := ⟨0, by rw [mat_zero]; exact fix_one V⟩
  add_mem' := by
    rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨_, mat_mul r s a b ▸ fix_mul hr hs⟩
  smul_mem' := by
    rintro t a ⟨r,hr⟩
    have h : ∀ m : ℕ, ∃ s, fixes V (mat s (m • a)) := by
      intro m
      induction m with
      | zero => exact ⟨0, by rw [zero_smul, mat_zero]; exact fix_one V⟩
      | succ m ih =>
        obtain ⟨s,hs⟩ := ih
        rw [succ_nsmul]
        exact ⟨_, mat_mul s r (m • a) a ▸ fix_mul hs hr⟩
    change ∃ s, fixes V (mat s (t • a))
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using h t.val

variable {V : Space n p}

def phase (a : labels V) : ZMod p := Classical.choose a.property
def rep (a : labels V) := mat (phase a) a.val

lemma rep_fix (a : labels V) : fixes V (rep a) := Classical.choose_spec a.property

lemma rep_mul (hv : V ≠ ⊥) (a b : labels V) :
    rep (a+b) = rep a * rep b := by
  unfold rep
  rw [mat_mul, Submodule.coe_add]
  congr 1
  apply fix_unique hv (rep_fix (a+b))
  rw [Submodule.coe_add, ← mat_mul]
  exact fix_mul (rep_fix a) (rep_fix b)

lemma rep_zero (hv : V ≠ ⊥) : rep (0 : labels V) = 1 := by
  have h : phase (0 : labels V) = 0 :=
    fix_unique hv (rep_fix 0) (by rw [Submodule.coe_zero, mat_zero]; exact fix_one V)
  rw [rep, h, Submodule.coe_zero, mat_zero]

lemma fix_scalar (hv : V ≠ ⊥) (c : ℂ) (hc : fixes V (Matrix.scalar (Idx n p) c)) :
    c = 1 := by
  obtain ⟨v,hv',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  apply smul_left_injective ℂ hne
  simpa [Matrix.scalar_apply, Matrix.mulVecLin_apply, funext_iff,
    Matrix.mulVec_diagonal, Pi.smul_apply] using hc v hv'

lemma fix_span (hv : V ≠ ⊥) {ι : Type} (b : ι → labels V)
    (hb : Submodule.span (ZMod p) (Set.range b) = ⊤)
    (v : Idx n p → ℂ) (h : ∀ i, (rep (b i)).mulVecLin v = v) (a : labels V) :
    (rep a).mulVecLin v = v := by
  have ha : a ∈ Submodule.span (ZMod p) (Set.range b) := hb.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => rw [rep_zero hv, Matrix.mulVecLin_one]; rfl
  | add x y _ _ hx hy =>
    rw [rep_mul hv, Matrix.mulVecLin_mul, LinearMap.comp_apply, hy, hx]
  | smul t x _ hx =>
    have hm (m : ℕ) : (rep (m • x)).mulVecLin v = v := by
      induction m with
      | zero => rw [zero_smul, rep_zero hv, Matrix.mulVecLin_one]; rfl
      | succ m ih =>
        rw [succ_nsmul, rep_mul hv, Matrix.mulVecLin_mul, LinearMap.comp_apply, hx, ih]
    simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using hm t.val

end
end E2FA

-- Apply the rank bound to a basis and compute dimension by the trace of the average.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def full (V : Space n p) :=
  ∀ v : Idx n p → ℂ, (∀ a : labels V, (rep a).mulVecLin v = v) → v ∈ V

lemma full_stab (G : Fin k → PauliWord n p) (hv : stabilizerSubspace G ≠ ⊥) :
    full (stabilizerSubspace G) := by
  intro v h
  simp only [stabilizerSubspace, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff]
  intro i
  have hg : fixes (stabilizerSubspace G) (pauliWordOperator (G i)) := by
    intro w hw
    simp only [stabilizerSubspace, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff] at hw
    exact hw i
  let a : labels (stabilizerSubspace G) := ⟨((G i).x, (G i).z), (G i).phase, hg⟩
  have he : phase a = (G i).phase := fix_unique hv (rep_fix a) hg
  specialize h a
  rw [rep, he] at h
  exact h

variable {V : Space n p}

def generator (a : labels V) : PauliWord n p := ⟨phase a, a.val.1, a.val.2⟩

lemma reduced (hv : V ≠ ⊥) (hf : full V) (b : Fin k → labels V)
    (hb : Submodule.span (ZMod p) (Set.range b) = ⊤) :
    stabilizerSubspace (generator ∘ b) = V := by
  ext v
  simp only [stabilizerSubspace, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff]
  exact ⟨fun h => hf v (fix_span hv b hb v h), fun h i => rep_fix (b i) v h⟩

lemma stab_of_fix (hv : V ≠ ⊥) (G : Fin k → PauliWord n p)
    (hc : ∀ i j, Commute (pauliWordOperator (G i)) (pauliWordOperator (G j)))
    (hf : ∀ i, fixes V (pauliWordOperator (G i))) : IsStabilizer G := by
  refine ⟨hc, ?_⟩
  intro A hA c heq
  apply fix_scalar hv
  rw [← heq]
  clear heq
  induction hA using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hf i
  | one => exact fix_one _
  | mul _ _ _ _ h₁ h₂ => exact fix_mul h₁ h₂

def ent (V : Space n p) :=
  ∀ ψ ∈ V, ψ ≠ 0 → ∀ Q : Set (Fin n), Q.Nonempty → Qᶜ.Nonempty → ¬ productAcross Q ψ

lemma label_rank (hn : 2 ≤ n) (hv : V ≠ ⊥) (hf : full V) (he : ent V) :
    threshold n p ≤ finrank (ZMod p) (labels V) := by
  let b := finBasis (ZMod p) (labels V)
  let G := generator ∘ b
  have hs : IsStabilizer G := by
    apply stab_of_fix hv G _ (fun i => rep_fix (b i))
    intro i j
    change rep (b i) * rep (b j) = rep (b j) * rep (b i)
    rw [← rep_mul hv, ← rep_mul hv, add_comm]
  apply generator_lower hn G hs
  change ent (stabilizerSubspace (generator ∘ b))
  rw [reduced hv hf b b.span_eq]
  exact he

lemma nonzero_trace_shift (r : ZMod p) (a : Label n p) (ha : a ≠ 0) :
    Matrix.trace (mat r a) = 0 := by
  rw [mat, bridge, Matrix.trace]
  by_cases hx : a.1 = 0
  · have hz : a.2 ≠ 0 := fun h => ha (Prod.ext hx h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    change a.2 i ≠ 0 at hi
    let t : Idx n p := Pi.single i 1
    let f (u : Idx n p) := windowRoot p ^ (r + ∑ j, a.2 j * u j).val
    have hne : windowRoot p ^ (a.2 i).val ≠ 1 := by
      intro h
      apply hi
      apply ZMod.val_injective p
      exact (windowRoot_isPrimitiveRoot p).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
        (by simpa using h)
    have hsum : (∑ u, f u) = (windowRoot p ^ (a.2 i).val) * ∑ u, f u := by
      conv => lhs; rw [← Equiv.sum_comp (Equiv.addRight t) f]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      have hsingle : ∑ j, a.2 j * t j = a.2 i := by
        rw [Finset.sum_eq_single i]
        · simp [t]
        · intro j _ hj
          simp [t, Pi.single_eq_of_ne hj]
        · simp
      simp only [Equiv.coe_addRight, f, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        hsingle, ← add_assoc]
      rw [windowRoot_pow_val_add, mul_comm]
    have hf : ∑ u, f u = 0 := by
      by_contra h
      exact hne (mul_right_cancel₀ h (hsum.symm.trans (one_mul _).symm))
    simpa [op, toWord, hx, f] using hf
  · apply Finset.sum_eq_zero
    intro u _
    have hne : u ≠ fun i => u i + a.1 i := by
      intro h
      apply hx
      ext i
      exact add_left_cancel (show u i + a.1 i = u i + 0 by rw [← congrFun h i, add_zero])
    simp [op, toWord, hne]

lemma trace_mat {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    LinearMap.trace ℂ _ A.mulVecLin = Matrix.trace A := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  change Matrix.trace (LinearMap.toMatrix' A.mulVecLin) = _
  have h : LinearMap.toMatrix' A.mulVecLin = A := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h]

lemma average_dimension {ι H : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Fintype H]
    (M : H → Matrix ι ι ℂ) (hM : M 0 = 1)
    (hm : ∀ a b, M (a+b) = M a * M b)
    (ht : ∀ a, a ≠ 0 → Matrix.trace (M a) = 0)
    (U : Submodule ℂ (ι → ℂ))
    (hf : ∀ v, v ∈ U ↔ ∀ a, (M a).mulVecLin v = v) :
    Fintype.card H * finrank ℂ U = Fintype.card ι := by
  classical
  let m : ℂ := Fintype.card H
  have hn : m ≠ 0 := by unfold m; exact_mod_cast Fintype.card_ne_zero
  let P : Module.End ℂ (ι → ℂ) := m⁻¹ • ∑ a, (M a).mulVecLin
  have hP : LinearMap.IsProj U P := by
    constructor
    · intro v
      apply (hf _).mpr
      intro a
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      simpa only [hm, Matrix.mulVecLin_mul, LinearMap.comp_apply, Equiv.coe_addLeft]
        using Equiv.sum_comp (Equiv.addLeft a) (fun b => (M b).mulVecLin v)
    · intro v hv
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, (hf v).mp hv,
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      exact inv_smul_smul₀ hn _
  have ht' := hP.trace
  unfold P at ht'
  rw [map_smul, map_sum, Finset.sum_eq_single (0 : H)] at ht'
  · rw [trace_mat, hM, Matrix.trace_one, smul_eq_mul] at ht'
    have he : m * (finrank ℂ U : ℂ) = Fintype.card ι := by
      rw [← ht', mul_inv_cancel_left₀ hn]
    unfold m at he
    exact_mod_cast he
  · intro a _ ha
    rw [trace_mat, ht a ha]
  · simp

lemma dim_eq (hv : V ≠ ⊥) (hf : full V) :
    p ^ finrank (ZMod p) (labels V) * finrank ℂ V = p ^ n := by
  classical
  let : Fintype (labels V) := Fintype.ofFinite (labels V)
  have h := average_dimension (rep (V := V)) (rep_zero hv) (rep_mul hv)
    (fun a ha => nonzero_trace_shift _ _ (fun hx => ha (Subtype.ext hx))) V
    (fun v => ⟨fun h a => rep_fix a v h, hf v⟩)
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := labels V), ZMod.card] at h
  simpa [Idx, Fintype.card_fun, ZMod.card] using h

theorem upper (hn : 2 ≤ n) (G : Fin k → PauliWord n p)
    (hv : stabilizerSubspace G ≠ ⊥) (he : genuinelyEntangled G) :
    finrank ℂ (stabilizerSubspace G) ≤ p ^ (n - threshold n p) := by
  have hp := Fact.out (p := p.Prime)
  have h := label_rank hn hv (full_stab G hv) he
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos (threshold n p))
  rw [← pow_add, Nat.add_sub_of_le (threshold_bounds hn hp.two_le).2]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos h)).trans
    (dim_eq hv (full_stab G hv)).le

end
end E2FA

-- Definitions for the extremal witness.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def attained (n p : ℕ) [Fact p.Prime] :=
  ∃ k, ∃ G : Fin k → PauliWord n p, IsStabilizer G ∧ stabilizerSubspace G ≠ ⊥ ∧
    genuinelyEntangled G ∧ finrank ℂ (stabilizerSubspace G) = p ^ (n - threshold n p)

lemma back (w : Word n p) : op w = pauliWordOperator (ofWord w) := (bridge (ofWord w)).symm

end
end E2FA

-- Fourier projections onto cyclic eigenspaces.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def chi (r : ZMod p) : ℂ := windowRoot p ^ r.val
lemma chi_add (r s : ZMod p) : chi (r+s) = chi r * chi s :=
  windowRoot_pow_val_add _ _
lemma chi_zero : chi (0 : ZMod p) = 1 := by simp [chi]
lemma chi_inj : Function.Injective (chi (p := p)) :=
  fun a b h => ZMod.val_injective p ((windowRoot_isPrimitiveRoot p).pow_inj
    a.val_lt b.val_lt h)
lemma chi_sum (t : ZMod p) (ht : t ≠ 0) : (∑ r : ZMod p, chi (r*t)) = 0 := by
  let f (r : ZMod p) := chi (r*t)
  have h : chi t * ∑ r, f r = ∑ r, f r := by
    rw [Finset.mul_sum]
    simpa only [f, Equiv.coe_addLeft, add_mul, one_mul, chi_add]
      using Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) f
  by_contra hne
  exact ht (chi_inj ((mul_right_cancel₀ hne (h.trans (one_mul _).symm)).trans chi_zero.symm))

variable {E : Type} [AddCommGroup E] [Module ℂ E]
def proj (A : ZMod p → Module.End ℂ E) (r : ZMod p) : Module.End ℂ E :=
  ∑ t, chi (r*t) • A t

lemma proj_sum (A : ZMod p → Module.End ℂ E) (h0 : A 0 = 1) :
    ∑ r, proj A r = (p : ℂ) • (1 : Module.End ℂ E) := by
  unfold proj
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : ZMod p)]
  · simp [h0, chi_zero, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  · intro t _ ht
    rw [← Finset.sum_smul, chi_sum t ht, zero_smul]
  · simp

lemma proj_fix (A : ZMod p → Module.End ℂ E) (ha : ∀ s t, A (s+t) = A s * A t)
    (r : ZMod p) : (chi r • A 1) * proj A r = proj A r := by
  unfold proj
  rw [Finset.mul_sum]
  simpa only [Equiv.coe_addLeft, mul_add, mul_one, chi_add, ha,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (chi r)]
    using Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun t => chi (r*t) • A t)

lemma big_piece [FiniteDimensional ℂ E] (U : Submodule ℂ E) (A : ZMod p → Module.End ℂ E)
    (h0 : A 0 = 1) (ha : ∀ s t, A (s+t) = A s * A t)
    (hi : ∀ t, ∀ v ∈ U, A t v ∈ U) :
    ∃ r : ZMod p, finrank ℂ U ≤ p * finrank ℂ
      (U ⊓ LinearMap.fixedSubmodule (chi r • A 1) : Submodule ℂ E) := by
  classical
  let S (r : ZMod p) := U ⊓ LinearMap.fixedSubmodule (chi r • A 1)
  have hS (r : ZMod p) (v : U) : proj A r v.val ∈ S r := by
    constructor
    · simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply]
      exact U.sum_mem (fun t _ => U.smul_mem _ (hi t _ v.property))
    · apply LinearMap.mem_fixedSubmodule_iff.mpr
      rw [← Module.End.mul_apply, proj_fix A ha]
  let L : U →ₗ[ℂ] (∀ r, S r) := LinearMap.pi fun r =>
    ((proj A r).comp U.subtype).codRestrict (S r) (hS r)
  have hL : Function.Injective L := by
    intro v w h
    have hs : (∑ r, proj A r) v.val = (∑ r, proj A r) w.val := by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun r _ => congrArg Subtype.val (congrFun h r))
    rw [proj_sum A h0, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply] at hs
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    exact Subtype.ext (smul_right_injective E hp hs)
  have hdim := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_pi_fintype] at hdim
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (fun r => finrank ℂ (S r))
    Finset.univ_nonempty
  refine ⟨r, hdim.trans ?_⟩
  simpa [ZMod.card, S] using (Finset.sum_le_sum hr :
    ∑ s, finrank ℂ (S s) ≤ ∑ _s : ZMod p, finrank ℂ (S r))

end
end E2FA

-- Choose phases one generator at a time while preserving a large common eigenspace.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def comm (a b : Label n p) (i : Fin n) := a.2 i * b.1 i - a.1 i * b.2 i

def family (A : Fin k → Label n p) (r : Fin k → ZMod p) (i : Fin k) :
    PauliWord n p := ⟨r i, (A i).1, (A i).2⟩

lemma mat_comm {a b : Label n p} (h : ∑ i, comm a b i = 0) (r s : ZMod p) :
    Commute (mat r a) (mat s b) := by
  have he : cross a b = cross b a := by
    unfold comm at h
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h
    exact h.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  unfold Commute SemiconjBy
  rw [mat_mul, mat_mul, he, add_comm r, add_comm a]

lemma mat_phase (t : ZMod p) (a : Label n p) :
    (mat t a).mulVecLin = chi t • (mat 0 a).mulVecLin := by
  have he : mat t a = chi t • mat 0 a := by
    simp [mat, pauliWordOperator, chi]
  rw [he]
  apply LinearMap.ext
  intro v
  exact Matrix.smul_mulVec _ _ _

lemma mat_action (a : Label n p) (ha : cross a a = 0) (s t : ZMod p) :
    mat 0 ((s+t) • a) = mat 0 (s • a) * mat 0 (t • a) := by
  have hz : cross (s • a) (t • a) = 0 := by
    calc
      _ = (s*t)*cross a a := by
        unfold cross
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_mul_mul_comm]
      _ = 0 := by rw [ha, mul_zero]
  rw [mat_mul, hz, add_smul, zero_add, zero_add]

def common (A : Fin k → Label n p) (r : Fin k → ZMod p) (s : Finset (Fin k)) :
    Space n p := ⨅ i ∈ s, (mat (r i) (A i)).mulVecLin.fixedSubmodule

lemma mem_common (A : Fin k → Label n p) (r : Fin k → ZMod p) (s : Finset (Fin k))
    (v : Idx n p → ℂ) :
    v ∈ common A r s ↔ ∀ i ∈ s, (mat (r i) (A i)).mulVecLin v = v := by
  simp only [common, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff]

lemma family_dim (A : Fin k → Label n p)
    (hc : ∀ i j, ∑ l, comm (A i) (A j) l = 0) (hz : ∀ i, cross (A i) (A i) = 0)
    (s : Finset (Fin k)) :
    ∃ r, p ^ n ≤ p ^ s.card * finrank ℂ (common A r s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    have he : common A 0 ∅ = ⊤ := by
      ext v
      simp [mem_common]
    rw [he]
    simp [Idx, ZMod.card]
  | @insert j s hj ih =>
    obtain ⟨r,hr⟩ := ih
    let T (t : ZMod p) := (mat 0 (t • A j)).mulVecLin
    have t0 : T 0 = 1 := by
      unfold T
      rw [zero_smul, mat_zero, Matrix.mulVecLin_one]
      rfl
    have ta (u v : ZMod p) : T (u+v) = T u * T v := by
      unfold T
      rw [mat_action _ (hz j), Matrix.mulVecLin_mul]
      rfl
    have hi (t : ZMod p) (v) (hv : v ∈ common A r s) : T t v ∈ common A r s := by
      apply (mem_common _ _ _ _).mpr
      intro i his
      have ht : ∑ l, comm (A i) (t • A j) l = 0 := by
        convert congrArg (t * ·) (hc i j) using 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          simp [comm]
          ring
        · simp
      have hm := congrArg (fun M => M.mulVecLin v) (mat_comm ht (r i) 0).eq
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, (mem_common _ _ _ _).mp hv i his] at hm
      exact hm
    obtain ⟨u, hu⟩ := big_piece (common A r s) T t0 ta hi
    have he : common A (Function.update r j u) (insert j s) =
        common A r s ⊓ LinearMap.fixedSubmodule (chi u • T 1) := by
      ext v
      rw [mem_common, Submodule.mem_inf, mem_common, LinearMap.mem_fixedSubmodule_iff]
      simp only [Finset.forall_mem_insert, Function.update_self, T, one_smul]
      rw [mat_phase u]
      have hf : ∀ i ∈ s, Function.update r j u i = r i := fun i his =>
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      grind
    refine ⟨Function.update r j u, ?_⟩
    rw [he, Finset.card_insert_of_notMem hj, pow_succ, mul_assoc]
    exact hr.trans (Nat.mul_le_mul_left _ hu)

end
end E2FA

-- A product vector would force all local commutation sums to vanish on its partition.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def dot (a b : Idx n p) := ∑ i, a i * b i

lemma shift_fixed {v : Idx n p → ℂ} {r : ZMod p} {a : Label n p}
    (h : (mat r a).mulVecLin v = v) (u : Idx n p) :
    v (u + a.1) = chi (r + dot a.2 u) * v u := by
  have e := congrFun h (u + a.1)
  rw [mat, bridge, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single u] at e
  · simpa [op, toWord, chi, dot, Pi.add_def] using e.symm
  · intro y _ hy
    have hne : u + a.1 ≠ fun i => y i + a.1 i := fun he => hy (add_right_cancel he).symm
    simp [op, toWord, hne]
  · simp

def part (s : Finset (Fin n)) (x : Idx n p) : Idx n p :=
  fun i => if i ∈ s then x i else 0

variable {s : Finset (Fin n)} {v : Idx n p → ℂ}

lemma swap (hv : productAcross (s : Set (Fin n)) v) (u x y : Idx n p) :
    v (u + part s x + part s y) * v (u + y) =
      v (u + part s x + y) * v (u + part s y) := by
  obtain ⟨a,b,h⟩ := hv
  simp only [h, Pi.add_apply, part]
  have h1 (i : (s : Set (Fin n))) : i.val ∈ s := i.property
  have h2 (i : ((s : Set (Fin n))ᶜ : Set (Fin n))) : i.val ∉ s := i.property
  simp only [h1, h2, ite_true, ite_false, add_zero]
  ring

lemma partial_ne (hv : productAcross (s : Set (Fin n)) v) (u x : Idx n p)
    (hu : v u ≠ 0) (hx : v (u + x) ≠ 0) : v (u + part s x) ≠ 0 := by
  obtain ⟨a,b,h⟩ := hv
  rw [h] at hu hx ⊢
  have h1 (i : (s : Set (Fin n))) : i.val ∈ s := i.property
  have h2 (i : ((s : Set (Fin n))ᶜ : Set (Fin n))) : i.val ∉ s := i.property
  simp only [Pi.add_apply, part, h1, h2, ite_true, ite_false, add_zero]
  exact mul_ne_zero (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hu)

lemma local_ratio (hv : productAcross (s : Set (Fin n)) v)
    {r : ZMod p} {b : Label n p} (hb : (mat r b).mulVecLin v = v)
    (u x : Idx n p) :
    v (u + part s x + part s b.1) * v u =
      chi (dot b.2 (part s x)) * (v (u + part s x) * v (u + part s b.1)) := by
  have h := swap hv u x b.1
  have he : r + dot b.2 (u + part s x) =
      (r + dot b.2 u) + dot b.2 (part s x) := by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  rw [shift_fixed hb u, shift_fixed hb (u + part s x), he, chi_add (r + dot b.2 u)] at h
  have hn : chi (r + dot b.2 u) ≠ 0 :=
    pow_ne_zero _ ((windowRoot_isPrimitiveRoot p).ne_zero (NeZero.ne p))
  apply mul_left_cancel₀ hn
  convert h using 1 <;> ring

lemma partial_zero (hv : productAcross (s : Set (Fin n)) v) (hne : v ≠ 0)
    {r t : ZMod p} {a b : Label n p} (ha : (mat r a).mulVecLin v = v)
    (hb : (mat t b).mulVecLin v = v) : ∑ i ∈ s, comm a b i = 0 := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
  change v u ≠ 0 at hu
  have hpart {w : ZMod p} {c : Label n p} (h : (mat w c).mulVecLin v = v) :
      v (u + part s c.1) ≠ 0 := by
    apply partial_ne hv u _ hu
    rw [shift_fixed h]
    exact mul_ne_zero (pow_ne_zero _ ((windowRoot_isPrimitiveRoot p).ne_zero (NeZero.ne p))) hu
  have h := local_ratio hv ha u b.1
  rw [add_right_comm u, mul_comm (v (u + part s b.1)) (v (u + part s a.1))] at h
  have he := chi_inj (mul_right_cancel₀ (mul_ne_zero (hpart ha) (hpart hb))
    (h.symm.trans (local_ratio hv hb u a.1)))
  have hd (x y : Idx n p) : dot x (part s y) = ∑ i ∈ s, x i * y i := by
    simp [dot, part]
  rw [hd, hd] at he
  unfold comm
  rw [Finset.sum_sub_distrib, sub_eq_zero, he]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def separates (A : Fin k → Label n p) :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
    ∃ i j, ∑ l ∈ s, comm (A i) (A j) l ≠ 0

lemma ent_family {A : Fin k → Label n p} (hs : separates A) (r : Fin k → ZMod p) :
    genuinelyEntangled (family A r) := by
  classical
  intro v hv hne Q hQ hc h
  obtain ⟨i,j,hij⟩ := hs Q.toFinset (by simpa using hQ) (by
    obtain ⟨x,hx⟩ := hc
    intro he
    exact hx (Set.mem_toFinset.mp (he.symm ▸ Finset.mem_univ x)))
  simp only [stabilizerSubspace, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff] at hv
  exact hij (partial_zero (s := Q.toFinset) (by simpa using h) hne
    (r := r i) (t := r j) (a := A i) (b := A j) (hv i) (hv j))

lemma realize (hn : 2 ≤ n) (hk : k = threshold n p) (A : Fin k → Label n p)
    (hc : ∀ i j, ∑ l, comm (A i) (A j) l = 0)
    (hz : ∀ i, cross (A i) (A i) = 0) (hs : separates A) : attained n p := by
  obtain ⟨r,hr⟩ := family_dim A hc hz Finset.univ
  have eq : common A r Finset.univ = stabilizerSubspace (family A r) := by
    ext v
    simp only [mem_common, Finset.mem_univ, forall_true_left, stabilizerSubspace,
      Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff]
    rfl
  subst k
  rw [eq, Finset.card_univ, Fintype.card_fin] at hr
  have hp := Fact.out (p := p.Prime)
  have hv : stabilizerSubspace (family A r) ≠ ⊥ := by
    intro he
    rw [he, finrank_bot, mul_zero] at hr
    exact (pow_pos hp.pos _).not_ge hr
  have he := ent_family hs r
  refine ⟨_, family A r, ?_, hv, he, le_antisymm (upper hn _ hv he) ?_⟩
  · apply stab_of_fix hv
    · exact fun i j => mat_comm (hc i j) (r i) (r j)
    · intro i v h
      simp only [stabilizerSubspace, Submodule.mem_iInf, LinearMap.mem_fixedSubmodule_iff] at h
      exact h i
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos (threshold n p))
    rwa [← pow_add, Nat.add_sub_of_le (threshold_bounds hn hp.two_le).2]

end
end E2FA

-- Order the pairs so that consecutive edges share a vertex.
namespace E2FA

-- Consecutive edges meet at the larger endpoint of the previous edge.
def edge : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | t + 1 =>
    if (edge t).2 = 0 then ((edge t).1 + 1, (edge t).1)
    else ((edge t).1, (edge t).2 - 1)

lemma enum_edges (t : ℕ) :
    (edge t).2 < (edge t).1 ∧ (edge t).1.choose 2 + (edge t).1 = t + 1 + (edge t).2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [edge]
    split
    next h =>
      have ch : ((edge t).1+1).choose 2 = (edge t).1 + (edge t).1.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [ch]
      omega
    next h => simp only; omega

lemma edge_inj : Function.Injective edge := by
  intro x y h
  have hx := (enum_edges x).2
  rw [h] at hx
  have hy := (enum_edges y).2
  omega

lemma adjacent (t : ℕ) : (edge (t+1)).1 = (edge t).1 ∨ (edge (t+1)).2 = (edge t).1 := by
  rw [edge]
  split <;> simp

lemma edge_lt {t k : ℕ} (h : t < k.choose 2) : (edge t).1 < k := by
  by_contra! he
  have hm := Nat.choose_le_choose 2 he
  have hx := enum_edges t
  omega

variable {p n k : ℕ} [Fact (Nat.Prime p)]

def wedge (p b i j : ℕ) : ZMod p :=
  if edge b = (i,j) then 1 else if edge b = (j,i) then -1 else 0

lemma wedge_flip (b i j : ℕ) : wedge p b i j = -wedge p b j i := by
  have h := (enum_edges b).1
  unfold wedge
  by_cases e : edge b = (i,j)
  · have hne : edge b ≠ (j,i) := by rw [e] at h; simp at h; grind
    simp only [ite_eq_left e, ite_eq_right hne, neg_neg]
  · by_cases e' : edge b = (j,i)
    · rw [ite_eq_right e, ite_eq_left e', ite_eq_left e']
    · simp only [ite_eq_right e, ite_eq_right e', neg_zero]

lemma wedge_zero (b i : ℕ) : wedge p b i i = 0 := by
  have h := (enum_edges b).1
  have hne : edge b ≠ (i,i) := by intro e; rw [e] at h; simp at h
  simp [wedge, hne]

lemma wedge_off {b c i j : ℕ} (hc : (edge b).1 = c ∨ (edge b).2 = c)
    (hi : i ≠ c) (hj : j ≠ c) : wedge p b i j = 0 := by
  unfold wedge
  split_ifs <;> grind

lemma wedge_eval (a b : ℕ) :
    wedge p a (edge b).1 (edge b).2 = if a = b then 1 else 0 := by
  have hne : edge a ≠ ((edge b).2, (edge b).1) := by
    intro e
    have h := (enum_edges a).1
    rw [e] at h
    exact (Nat.lt_asymm (enum_edges b).1 h)
  simp [wedge, hne, edge_inj.eq_iff]

-- The value just after site t. The last site will return to zero.
def acc (p t i j : ℕ) : ZMod p :=
  ((t % (p - 1) + 1 : ℕ) : ZMod p) * wedge p (t / (p - 1)) i j

def before (p : ℕ) : ℕ → ℕ → ℕ → ZMod p
  | 0, _, _ => 0
  | t+1, i, j => acc p t i j

def after (p n t i j : ℕ) : ZMod p :=
  if t+1 < n then acc p t i j else 0

def step (p n t i j : ℕ) := after p n t i j - before p t i j

def center (p : ℕ) : ℕ → ℕ
  | 0 => (edge 0).1
  | t+1 => (edge (t / (p - 1))).1

lemma next_block {m : ℕ} (hm : 0 < m) (t : ℕ) :
    ((t+1)/m = t/m ∧ (t+1)%m = t%m+1) ∨
    ((t+1)/m = t/m+1 ∧ (t+1)%m = 0) := by
  have he : t+1 = t%m+1 + m*(t/m) := by
    have := Nat.mod_add_div t m
    omega
  rw [he, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left]
  have h := Nat.mod_lt t hm
  by_cases heq : t%m+1 = m
  · right
    rw [heq, Nat.div_self hm, Nat.mod_self]
    omega
  · left
    have hl : t%m+1 < m := by omega
    rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
    simp

lemma incident (t : ℕ) :
    (edge (t / (p-1))).1 = center p t ∨ (edge (t / (p-1))).2 = center p t := by
  cases t with
  | zero => simp [center]
  | succ t =>
    rw [center]
    rcases next_block (Nat.sub_pos_of_lt (Fact.out (p := p.Prime)).one_lt) t with h|h
    · exact Or.inl (by rw [h.1])
    · rw [h.1]
      exact adjacent _

lemma off_center (n t i j : ℕ) (hi : i ≠ center p t) (hj : j ≠ center p t) :
    step p n t i j = 0 := by
  have h : after p n t i j = 0 := by
    simp [after, acc, wedge_off (incident t) hi hj]
  have h' : before p t i j = 0 := by
    cases t with
    | zero => rfl
    | succ t =>
      rw [before, acc, wedge_off (Or.inl rfl) hi hj, mul_zero]
  rw [step, h, h', sub_self]

lemma step_flip (n t i j : ℕ) : step p n t i j = -step p n t j i := by
  cases t <;> simp only [step, after, before, acc, wedge_flip (p := p) _ i j] <;>
    split <;> ring

lemma step_self (n t i : ℕ) : step p n t i i = 0 := by
  cases t <;> simp [step, after, before, acc, wedge_zero]

end E2FA

-- Visit each edge at most p-1 times. The last site cancels the total.
namespace E2FA
noncomputable section
variable {n p k : ℕ} [Fact (Nat.Prime p)]

def build (n p k : ℕ) : Fin k → Label n p := fun i =>
  (fun t => step p n t.val (center p t.val) i.val,
   fun t => if i.val = center p t.val then 1 else 0)

lemma build_comm (i j : Fin k) (t : Fin n) :
    comm (build n p k i) (build n p k j) t = step p n t.val i.val j.val := by
  simp only [comm, build]
  by_cases hi : i.val = center p t.val
  · simp [hi, step_self]
  · by_cases hj : j.val = center p t.val
    · simp [hi, hj, step_flip (p := p) n t.val i.val (center p t.val)]
    · simp [hi, hj, off_center n t.val _ _ hi hj]

lemma build_diag (i : Fin k) : cross (build n p k i) (build n p k i) = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  simp only [build]
  split
  next h => simp [h, step_self]
  next => simp

lemma total (n i j : ℕ) : (∑ t : Fin n, step p n t.val i j) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun t => step p (n+1) t i j)]
    unfold step
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ'
      (fun t => before p t i j)]
    simp only [after, before, lt_self_iff_false, ite_false, add_zero, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro t ht
    simp [Finset.mem_range.mp ht]

lemma build_total (i j : Fin k) :
    ∑ t, comm (build n p k i) (build n p k j) t = 0 := by
  simp only [build_comm, total]

lemma contribution {b t : ℕ} (ht : t+1 < n) (hb : t / (p-1) ≤ b) :
    step p n t (edge b).1 (edge b).2 = if t / (p-1) = b then 1 else 0 := by
  have hp := Nat.sub_pos_of_lt (Fact.out (p := p.Prime)).one_lt
  cases t with
  | zero => simp [step, before, after, ht, acc, wedge_eval]
  | succ t =>
    simp only [step, after, ht, ite_true, before, acc, wedge_eval]
    rcases next_block hp t with h|h
    · rw [h.1, h.2]
      split <;> simp
    · have hlt : t / (p-1) ≠ b := by omega
      simp [hlt, h.2]

lemma last_witness (hn : 2 ≤ n) (hk : k = threshold n p) (s : Finset (Fin n))
    (hs : s.Nonempty) (hl : ∀ t ∈ s, t.val+1 < n) :
    ∃ i j, ∑ t ∈ s, comm (build n p k i) (build n p k j) t ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  have hm := Nat.sub_pos_of_lt hp.one_lt
  let a := s.max' hs
  let b := a.val / (p-1)
  have ha : a ∈ s := Finset.max'_mem s hs
  have hcap : n-1 ≤ (p-1)*k.choose 2 :=
    (threshold_iff hn hp.two_le).mp hk.ge
  have hb : b < k.choose 2 := by
    rw [show b = a.val / (p-1) from rfl, Nat.div_lt_iff_lt_mul hm, mul_comm]
    have := hl a ha
    omega
  have hi := edge_lt hb
  have hj := (enum_edges b).1.trans hi
  let i : Fin k := ⟨(edge b).1,hi⟩
  let j : Fin k := ⟨(edge b).2,hj⟩
  let T := s.filter (fun t => t.val / (p-1) = b)
  have hpos : 0 < T.card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have hsmall : T.card ≤ p-1 := by
    apply le_trans (Finset.card_le_card_of_injOn (fun t : Fin n => t.val % (p-1))
      (s := T) (t := Finset.range (p-1)) ?_ ?_) (Finset.card_range _).le
    · intro x _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
    · intro x hx y hy he
      change x.val % (p-1) = y.val % (p-1) at he
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      apply Fin.ext
      calc
        x.val = x.val%(p-1) + (p-1)*(x.val/(p-1)) := (Nat.mod_add_div _ _).symm
        _ = y.val%(p-1) + (p-1)*(y.val/(p-1)) := by rw [he, hx', hy']
        _ = y.val := Nat.mod_add_div _ _
  have he : ∑ t ∈ s, comm (build n p k i) (build n p k j) t = (T.card : ZMod p) := by
    calc
      _ = ∑ t ∈ s, if t.val/(p-1) = b then (1 : ZMod p) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [build_comm]
        exact contribution (hl t ht) (Nat.div_le_div_right (show t.val ≤ a.val from
          Finset.le_max' s t ht))
      _ = _ := by rw [← Finset.sum_filter]; simp [T]
  refine ⟨i,j,?_⟩
  rw [he]
  intro hz
  have hval := ZMod.val_natCast_of_lt (show T.card < p by omega)
  rw [hz, ZMod.val_zero] at hval
  omega

lemma separates_build (hn : 2 ≤ n) (hk : k = threshold n p) :
    separates (build n p k) := by
  intro s hs hne
  let z : Fin n := ⟨n-1, by omega⟩
  have hlast (u : Finset (Fin n)) (hu : z ∉ u) (t : Fin n) (ht : t ∈ u) :
      t.val+1 < n := by
    by_contra h
    have he : t = z := Fin.ext (by change t.val = n-1; omega)
    exact hu (he ▸ ht)
  by_cases hz : z ∈ s
  · have hs' : sᶜ.Nonempty := by
      by_contra h
      have h0 := Finset.not_nonempty_iff_eq_empty.mp h
      exact hne (by simpa using congrArg (fun u : Finset (Fin n) => uᶜ) h0)
    obtain ⟨i,j,hij⟩ := last_witness hn hk sᶜ hs' (hlast _ (by simpa))
    refine ⟨i,j,?_⟩
    intro h
    have hu := Finset.sum_add_sum_compl s (fun t => comm (build n p k i) (build n p k j) t)
    rw [h, zero_add, build_total] at hu
    exact hij hu
  · exact last_witness hn hk s hs (hlast s hz)

theorem construction (N d : ℕ) (hn : 2 ≤ N) (hp : Nat.Prime d) :
    @attained N d ⟨hp⟩ := by
  let : Fact d.Prime := ⟨hp⟩
  exact realize hn rfl (build N d (threshold N d)) build_total build_diag
    (separates_build hn rfl)

end
end E2FA
