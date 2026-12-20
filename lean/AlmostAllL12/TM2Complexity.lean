/-
  AlmostAllL12/TM2Complexity.lean
  ======================================
  Formal Turing-machine (`Turing.FinTM2` / `Turing.TM2ComputableInTime`)
  computability and subexponential `L_N[1/2, C]` step-count model for
  Theorem 1.1.
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Bits
import AlmostAllL12.Basic

namespace AlmostAllL12

/-- Standard binary encoding of natural numbers as `List Bool` (`Nat.bits`). -/
def binEncodeNat (n : ℕ) : List Bool :=
  Nat.bits n

/-- Inverse of `Nat.bits`. -/
def binDecodeNat : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (binDecodeNat bs)

theorem binDecodeNat_bits (n : ℕ) : binDecodeNat (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [binDecodeNat]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [binDecodeNat]
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all)]
      simp [binDecodeNat, ih]

/-- Binary encoding of `Option ℕ` as `List Bool`:
    `none ↦ [false]`, `some d ↦ true :: Nat.bits d`. -/
def binEncodeOptionNat : Option ℕ → List Bool
  | none => [false]
  | some d => true :: Nat.bits d

theorem binEncodeNat_injective : Function.Injective binEncodeNat := by
  intro a b h
  have h1 := congrArg binDecodeNat h
  simpa [binEncodeNat, binDecodeNat_bits] using h1

theorem binEncodeOptionNat_injective : Function.Injective binEncodeOptionNat := by
  intro a b h
  cases a <;> cases b <;> simp [binEncodeOptionNat] at h
  · rfl
  · have h1 := congrArg binDecodeNat h
    simpa [binDecodeNat_bits] using h1

/-- A deterministic factoring algorithm realized as a formal Mathlib `FinTM2`
    Turing machine computing `run : ℕ → Option ℕ` in time `tm.time` (steps as a
    function of the binary input length `(binEncodeNat N).length`). -/
structure DeterministicFactoringTM where
  /-- The deterministic factoring function (`none` = Fail, `some d` = divisor `d`). -/
  run : ℕ → Option ℕ
  /-- Formal `FinTM2` Turing machine + step-count proof via `Turing.TM2ComputableInTime`. -/
  machine : Turing.TM2ComputableInTime binEncodeNat binEncodeOptionNat run

/-- Step count of the `FinTM2` machine on integer input `N`. -/
def DeterministicFactoringTM.stepCount (alg : DeterministicFactoringTM) (N : ℕ) : ℕ :=
  alg.machine.time (binEncodeNat N).length

/-- Soundness: whenever `alg.run N = some d`, `d` is a non-trivial divisor of `N`. -/
def DeterministicFactoringTM.IsSound (alg : DeterministicFactoringTM) : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N → ∀ d : ℕ, alg.run N = some d → 1 < d ∧ d < N ∧ d ∣ N

/-- Subexponential `L_N[1/2, C]` Turing-machine step-count bound for all odd `N ≥ 3`. -/
def DeterministicFactoringTM.RunsInL12 (alg : DeterministicFactoringTM) (C : ℝ) : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N → (alg.stepCount N : ℝ) ≤ L_scale (N : ℝ) (1 / 2) C

end AlmostAllL12
