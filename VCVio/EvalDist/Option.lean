/-
Copyright (c) 2025 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
import VCVio.EvalDist.Defs.NeverFails
import VCVio.EvalDist.Monad.Map

/-!
# Probability Distributions on `Option` return types

Lemmas about `evalDist` and the associated probabilities for computations
returning an `Option`.
-/

universe u v w

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [MonadLiftT m SPMF]
  [LawfulMonadLiftT m SPMF] {α β γ : Type u}

@[simp, grind =]
lemma probOutput_some_map_some (mx : m α) (x : α) :
    Pr[= some x | some <$> mx] = Pr[= x | mx] :=
  probOutput_map_injective mx (Option.some_injective α) x

@[simp, grind =]
lemma probOutput_some_map_none (mx : m α) :
    Pr[= none | some <$> mx] = 0 := by
  classical
  rw [probOutput_map_eq_tsum_ite]
  simp

section double_option

variable (mx : m (Option α))

omit [Monad m] [LawfulMonadLiftT m SPMF] in
omit [LawfulMonad m] in
lemma probOutput_none_add_tsum_some :
    Pr[= none | mx] + ∑' x, Pr[= some x | mx] = 1 - Pr[⊥ | mx] := by
  rw [← tsum_probOutput_eq_sub mx, ← tsum_option _ ENNReal.summable]

omit [LawfulMonadLiftT m SPMF] in
omit [LawfulMonad m] in
lemma probEvent_isSome_eq_one_sub_probOutput_none [NeverFail mx] :
    Pr[ fun r => r.isSome | mx] = 1 - Pr[= none | mx] := by
  rw [probEvent_eq_tsum_ite,
    tsum_option (fun r : Option α => if r.isSome then Pr[= r | mx] else 0) ENNReal.summable]
  simp only [Option.isSome, reduceCtorEq, ↓reduceIte, zero_add]
  have hnone_ne_top : Pr[= none | mx] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top probOutput_le_one
  have htotal : (∑' x, Pr[= some x | mx]) + Pr[= none | mx] = 1 := by
    simpa [probFailure_eq_zero (mx := mx), tsub_zero, add_comm]
      using probOutput_none_add_tsum_some (mx := mx)
  exact ENNReal.eq_sub_of_add_eq hnone_ne_top htotal

omit [Monad m] [LawfulMonadLiftT m SPMF] in
omit [LawfulMonad m] in
lemma sum_probOutput_some_le_one [Fintype α] :
    ∑ x : α, Pr[= (some x : Option α) | mx] ≤ 1 := by
  classical
  calc
    ∑ x : α, Pr[= (some x : Option α) | mx]
      ≤ ∑' y : Option α, Pr[= y | mx] := by
          rw [← tsum_fintype (L := .unconditional _),
            tsum_option (fun y : Option α => Pr[= y | mx]) ENNReal.summable]
          exact le_add_self
    _ ≤ 1 := tsum_probOutput_le_one

@[simp]
lemma probOutput_some_map_option_map {f : α → β} (hf : f.Injective) (x : α) :
    Pr[= some (f x) | Option.map f <$> mx] = Pr[= some x | mx] := by
  refine probOutput_map_injective mx ?_ (some x)
  intro a b h
  cases a <;> cases b <;> simp_all [Option.map, hf.eq_iff]

@[simp]
lemma probOutput_none_map_option_map (f : α → β) :
    Pr[= none | Option.map f <$> mx] = Pr[= none | mx] := by
  classical
  rw [probOutput_map_eq_tsum_ite]
  refine (tsum_eq_single none fun x hx => ?_).trans (by simp)
  cases x with
  | none => exact absurd rfl hx
  | some => simp

section support

variable [MonadLiftT m SetM] [EvalDistCompatible m]

omit [Monad m] [LawfulMonad m] [LawfulMonadLiftT m SPMF] in
/-- If `none` has zero probability in an option-valued computation, every element of its
support is a successful output `some _`. -/
lemma exists_eq_some_of_mem_support_of_probOutput_none_eq_zero
    {x : Option α} (hx : x ∈ support mx) (hnone : Pr[= none | mx] = 0) :
    ∃ a, x = some a := by
  have hnone_not_mem : (none : Option α) ∉ support mx :=
    not_mem_support_of_probOutput_eq_zero mx none hnone
  cases hx_opt : x with
  | none => exact False.elim (hnone_not_mem (by simpa [hx_opt] using hx))
  | some a => exact ⟨a, rfl⟩

omit [Monad m] [LawfulMonad m] [LawfulMonadLiftT m SPMF] in
/-- A supported output cannot be `none` when `none` has zero probability. -/
lemma ne_none_of_mem_support_of_probOutput_none_eq_zero
    {x : Option α} (hx : x ∈ support mx) (hnone : Pr[= none | mx] = 0) :
    x ≠ none := by
  rcases exists_eq_some_of_mem_support_of_probOutput_none_eq_zero (mx := mx) hx hnone with ⟨a, ha⟩
  simp [ha]

end support

end double_option
