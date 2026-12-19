-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.AutomataCircuits.LowAutomaticComplexityCircuitLowerBound

open D5.S3.Combinatorics.AutomataCircuits

private abbrev ChenCircuitTarget.Circuit.toUpstream {R I : Type}
    (C : ChenCircuitTarget.Circuit R I) : ExactNFACircuitInfrastructure.Circuit R I :=
  ⟨C.nodes, C.gate, C.output, C.level⟩

private theorem chenCircuitEvalRounds {R I : Type} [CommRing R]
    (C : ChenCircuitTarget.Circuit R I) (x : I → R) (rounds : ℕ) :
    ExactNFACircuitInfrastructure.evalRounds C.toUpstream x rounds =
      ChenCircuitTarget.evalRounds C x rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      funext v
      rw [ExactNFACircuitInfrastructure.evalRounds, ChenCircuitTarget.evalRounds, ih]
      dsimp only [ChenCircuitTarget.Circuit.toUpstream]
      cases C.gate v with
      | inl ib => rfl
      | inr rest => rcases rest with _ | _ | _ <;> rfl

private theorem chenBounded {R I : Type} (C : ChenCircuitTarget.Circuit R I) (h b : ℕ)
    (hb : ChenCircuitTarget.bounded C h b) :
    ExactNFACircuitInfrastructure.bounded C.toUpstream h b := by
  intro v
  obtain ⟨hl, hg⟩ := hb v
  refine ⟨hl, ?_⟩
  dsimp only [ChenCircuitTarget.Circuit.toUpstream]
  revert hg
  cases C.gate v with
  | inl _ => exact id
  | inr rest => rcases rest with _ | _ | _ <;> exact id

private theorem chenCircuitEvaluate {R I : Type} [CommRing R]
    (C : ChenCircuitTarget.Circuit R I) (x : I → R) :
    ExactNFACircuitInfrastructure.evaluate C.toUpstream x =
      ChenCircuitTarget.evaluate C x := by
  exact congrFun (chenCircuitEvalRounds C x (C.nodes + 1)) C.output

private theorem chenArithmeticToUpstream {Alphabet : Type} {p : ℕ}
    {e : Alphabet → ZMod p} {L : Set (List Alphabet)}
    (recognizer : ChenCircuitTarget.arithmeticRecognizable p e L) :
    ExactNFACircuitInfrastructure.arithmeticRecognizable p e L := by
  obtain ⟨h, b, circuits⟩ := recognizer
  refine ⟨h, b, fun n => ?_⟩
  obtain ⟨C, bounded, correct⟩ := circuits n
  refine ⟨C.toUpstream, chenBounded C h b bounded, fun x => ?_⟩
  rw [chenCircuitEvaluate]
  exact correct x

private theorem chenBooleanToUpstream {Alphabet : Type} {t : ℕ}
    {e : Alphabet → Fin t → Bool} {L : Set (List Alphabet)}
    (recognizer : ChenCircuitTarget.booleanRecognizable t e L) :
    ExactNFACircuitInfrastructure.booleanRecognizable t e L := by
  obtain ⟨h, b, circuits⟩ := recognizer
  refine ⟨h, b, fun n => ?_⟩
  obtain ⟨C, bounded, correct⟩ := circuits n
  refine ⟨C.toUpstream, chenBounded C h b bounded, fun x => ?_⟩
  rw [chenCircuitEvaluate]
  exact correct x

theorem wishpool_solution : wishpool_target_prop := by
  intro Alphabet fintype hcard
  obtain ⟨total, bounds⟩ :=
    LowAutomaticComplexityCircuitLowerBound.result Alphabet fintype hcard
  refine ⟨total, ?_⟩
  intro q hq hqhalf
  obtain ⟨arithmetic, boolean⟩ := bounds q hq hqhalf
  constructor
  · intro p hp e he
    obtain ⟨language, complement⟩ := arithmetic p hp e he
    exact ⟨fun recognizer => language (chenArithmeticToUpstream recognizer),
      fun recognizer => complement (chenArithmeticToUpstream recognizer)⟩
  · intro t e he
    obtain ⟨language, complement⟩ := boolean t e he
    exact ⟨fun recognizer => language (chenBooleanToUpstream recognizer),
      fun recognizer => complement (chenBooleanToUpstream recognizer)⟩
