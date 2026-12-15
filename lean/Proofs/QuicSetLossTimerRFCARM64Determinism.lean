import Expected.QuicSetLossTimerRFCARM64Determinism

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

private def plain : Program := Program.ofWords 0 []

private def executeOne (s : State) (i : Instr) : State := plain.evalInst i s

private inductive Steps : Nat → State → State → Prop where
  | done : Steps 0 s s
  | next (fetch : plain.fetchMem s.mem s.pc = some i) (rest : Steps n (executeOne s i) t) :
      Steps (n + 1) s t

private theorem fetchPlain (p : Word) (ws : List (BitVec 32)) (s : State) :
    (Program.ofWords p ws).fetchMem s.mem s.pc = plain.fetchMem s.mem s.pc := by
  simp [plain, Program.ofWords, Program.fetchMem, Program.externAt?, Program.hookAtOff?]

private theorem thenSteps (first : Steps n s u) (last : Steps m u t) : Steps (n + m) s t := by
  induction first with
  | done => simpa only [Nat.zero_add] using last
  | next fetch rest ih =>
    rw [Nat.add_right_comm]
    exact .next fetch (ih last)

private theorem timerSteps (base : Word) (run : Retired (program base) s es t) :
    Steps es.length s t := by
  induction run with
  | done => exact .done
  | next running fetch _ remaining ih =>
    exact .next (fetchPlain base words _ ▸ fetch) ih

private theorem spaceSteps (base : Word)
    (run : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program base) s es t) :
    Steps es.length s t := by
  induction run with
  | done => exact .done
  | next running fetch remaining ih =>
    exact .next (fetchPlain base Quic.Space.ARM64.words _ ▸ fetch) ih

private theorem periodSteps (base : Word)
    (run : Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program base) s es t) :
    Steps es.length s t := by
  induction run with
  | done => exact .done
  | next running fetch remaining ih =>
    exact .next (fetchPlain base Quic.PTOPeriodUncapped.ARM64.words _ ▸ fetch) ih

private theorem linkedSteps (run : LinkedFetched base s es t) : Steps es.length s t := by
  induction run with
  | done => exact .done
  | timer head tail ih =>
    simp only [List.length_append]
    exact thenSteps (timerSteps _ head) ih
  | space head tail ih =>
    simp only [List.length_append, List.length_map]
    exact thenSteps (spaceSteps _ head.1) ih
  | period head tail ih =>
    simp only [List.length_append, List.length_map]
    exact thenSteps (periodSteps _ head.1) ih

private theorem stepsDeterministic (a : Steps n s t) (b : Steps n s u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next af ar ih =>
    cases b with
    | next bf br =>
      have instr := Option.some.inj (af.symm.trans bf)
      cases instr
      exact ih br

theorem LinkedFetched.kept (run : LinkedFetched base s trace t) : passive t = passive s := by
  induction run with
  | done => rfl
  | timer head _ ih => exact ih.trans head.kept
  | space head _ ih => exact ih.trans head.2
  | period head _ ih => exact ih.trans head.2

theorem determinism_equal : DeterminismExpected := by
  intro base s t u first second ran other count
  exact stepsDeterministic (linkedSteps ran) (count.symm ▸ linkedSteps other)

end Quic.SetLossTimer.RFC9002.ARM64
