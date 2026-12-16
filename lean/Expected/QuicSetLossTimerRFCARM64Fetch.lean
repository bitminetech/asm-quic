import Expected.QuicSetLossTimerRFCARM64Decode

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event observe)

/-- Unused nonvolatile registers and platform state, including the SIMD bank. -/
def passive (s : State) :=
  ({s with regs := RegFile.empty, pc := 0, sp := 0, mem := Memory.empty, pstate := PState.zero},
    ptr s 18, ptr s 23, ptr s 24, ptr s 25, ptr s 26, ptr s 27, ptr s 28, s.regs.read 31)

inductive Retired (p : Program) : State → List Event → State → Prop where
  | done (s : State) : Retired p s [] s
  | next {s t : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running)
      (fetch : p.fetchMem s.mem s.pc = some i)
      (stable : passive (p.evalInst i s) = passive s)
      (remaining : Retired p (p.evalInst i s) trace t) : Retired p s (observe s i :: trace) t

theorem Retired.kept (run : Retired p s trace t) : passive t = passive s := by
  induction run with
  | done => rfl
  | next _ _ stable _ ih => exact ih.trans stable

theorem Retired.fetched (run : Retired p s trace t) : Quic.SetLossTimer.ARM64.Fetched p s trace t := by
  induction run with
  | done => exact .done _
  | next running fetch _ _ ih => exact .next running fetch ih

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    (addr base i).toNat % 4 = 0 ∧ memory.canExec (addr base i) 4 = true ∧
      memory.read32 (addr base i) = words[i.val]

def FetchExpected : Prop :=
  ∀ base (s : State) (i : Fin words.length) instruction,
    HasImage base s.mem → s.pc = addr base i →
    decode words[i.val] = some instruction →
    (program base).fetchMem s.mem s.pc = some instruction

end Quic.SetLossTimer.RFC9002.ARM64
