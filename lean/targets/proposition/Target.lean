import Mathlib

/- Definitions adapted from TrureTuring (Apache-2.0).
   ExactNFACircuitInfrastructure supplies the automaton and circuit models.
   LowAutomaticComplexityCircuitLowerBound.claim fixes the scope of Question 5.1. -/

def ChenCircuitTarget.exactlyAccepts {Alphabet : Type} {k : ℕ} (M : NFA Alphabet (Fin k)) (w : List Alphabet) : Prop :=
  w ∈ M.accepts ∧ ∀ y : List Alphabet, y.length = w.length → y ∈ M.accepts → y = w

def ChenCircuitTarget.realizesStateCount {Alphabet : Type} (w : List Alphabet) (k : ℕ) : Prop :=
  ∃ M : NFA Alphabet (Fin k), ∃ initial : Fin k,
    M.start = {initial} ∧ ChenCircuitTarget.exactlyAccepts M w

noncomputable def ChenCircuitTarget.A_Ne {Alphabet : Type} (w : List Alphabet) : ℕ∞ :=
  sInf {v : ℕ∞ | ∃ k : ℕ, v = (k : ℕ∞) ∧ ChenCircuitTarget.realizesStateCount w k}

def ChenCircuitTarget.Lq {Alphabet : Type} (q : ℚ) : Set (List Alphabet) :=
  {w | ∃ k : ℕ, ChenCircuitTarget.A_Ne w = (k : ℕ∞) ∧ (k : ℚ) < q * (w.length : ℚ)}

structure ChenCircuitTarget.Circuit (R : Type) (I : Type) where
  nodes : ℕ
  gate : Fin nodes → ((I × Bool) ⊕ (R ⊕ (List (Fin nodes) ⊕ List (Fin nodes))))
  output : Fin nodes
  level : Fin nodes → ℕ

def ChenCircuitTarget.bounded {R I : Type} (C : ChenCircuitTarget.Circuit R I) (h b : ℕ) : Prop :=
  ∀ v : Fin C.nodes, C.level v ≤ h ∧
    match C.gate v with
    | .inl _ => True
    | .inr (.inl _) => True
    | .inr (.inr (.inl inputs)) => ∀ u ∈ inputs, C.level u < C.level v
    | .inr (.inr (.inr inputs)) =>
        inputs.length ≤ b ∧ ∀ u ∈ inputs, C.level u < C.level v

def ChenCircuitTarget.evalRounds {R I : Type} [CommRing R] (C : ChenCircuitTarget.Circuit R I) (x : I → R) :
    ℕ → Fin C.nodes → R
  | 0 => fun _ => 0
  | t + 1 => fun v =>
      match C.gate v with
      | .inl (i, negative) => if negative then 1 - x i else x i
      | .inr (.inl a) => a
      | .inr (.inr (.inl inputs)) => (inputs.map (ChenCircuitTarget.evalRounds C x t)).sum
      | .inr (.inr (.inr inputs)) => (inputs.map (ChenCircuitTarget.evalRounds C x t)).prod

def ChenCircuitTarget.evaluate {R I : Type} [CommRing R] (C : ChenCircuitTarget.Circuit R I) (x : I → R) : R :=
  ChenCircuitTarget.evalRounds C x (C.nodes + 1) C.output

def ChenCircuitTarget.arithmeticRecognizable {Alphabet : Type} (p : ℕ) (e : Alphabet → ZMod p)
    (L : Set (List Alphabet)) : Prop :=
  ∃ h b : ℕ, ∀ n : ℕ, ∃ C : ChenCircuitTarget.Circuit (ZMod p) (Fin n),
    ChenCircuitTarget.bounded C h b ∧ ∀ x : Fin n → Alphabet,
      (List.ofFn x ∈ L ↔ ChenCircuitTarget.evaluate C (fun i => e (x i)) ≠ 0)

def ChenCircuitTarget.booleanRecognizable {Alphabet : Type} (t : ℕ) (e : Alphabet → Fin t → Bool)
    (L : Set (List Alphabet)) : Prop :=
  ∃ h b : ℕ, ∀ n : ℕ, ∃ C : ChenCircuitTarget.Circuit (ZMod 2) (Fin n × Fin t),
    ChenCircuitTarget.bounded C h b ∧ ∀ x : Fin n → Alphabet,
      (List.ofFn x ∈ L ↔
        ChenCircuitTarget.evaluate C (fun i => if e (x i.1) i.2 then 1 else 0) ≠ 0)

def ChenCircuitTarget.complexityTotal (Alphabet : Type) : Prop :=
  ∀ w : List Alphabet, ∃ k : ℕ, ChenCircuitTarget.realizesStateCount w k ∧ ChenCircuitTarget.A_Ne w = (k : ℕ∞)

def wishpool_target_prop : Prop :=
  ∀ (Alphabet : Type) (_ : Fintype Alphabet), 2 ≤ Fintype.card Alphabet →
    ChenCircuitTarget.complexityTotal Alphabet ∧
    ∀ q : ℚ, 0 < q → q < (1 : ℚ) / 2 →
      (∀ (p : ℕ), p.Prime → ∀ e : Alphabet → ZMod p, Function.Injective e →
        ¬ ChenCircuitTarget.arithmeticRecognizable p e (ChenCircuitTarget.Lq (Alphabet := Alphabet) q) ∧
        ¬ ChenCircuitTarget.arithmeticRecognizable p e ((ChenCircuitTarget.Lq (Alphabet := Alphabet) q)ᶜ)) ∧
      (∀ (t : ℕ) (e : Alphabet → Fin t → Bool), Function.Injective e →
        ¬ ChenCircuitTarget.booleanRecognizable t e (ChenCircuitTarget.Lq (Alphabet := Alphabet) q) ∧
        ¬ ChenCircuitTarget.booleanRecognizable t e ((ChenCircuitTarget.Lq (Alphabet := Alphabet) q)ᶜ))
