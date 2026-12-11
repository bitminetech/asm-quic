import Models.QuicV2ARM64

namespace Quic.V2.ARM64
open Arm64

/-- Paired accesses record their whole span and ordinary accesses record their width. -/
def observeReturn (s : State) (instruction : Instr) : Quic.Vget.TraceEvent :=
  match instruction with
  | .ldp .W64 _ _ _ mode => (s.pc, some ((evalAddrMode s mode).1, 16), none)
  | .stp .W64 _ _ mode => (s.pc, none, some ((evalAddrMode s mode).1, 16))
  | _ => Quic.Vget.ARM64.observeStep s instruction

inductive FetchedReturn (p : Program) : State → List Quic.Vget.TraceEvent → State → Prop where
  | done (s : State) : FetchedReturn p s [] s
  | next {s t u : State} {i : Instr} {events : List Quic.Vget.TraceEvent}
      (running : s.status = .Running) (fetch : p.fetchMem s.mem s.pc = some i)
      (result : p.evalInst i s = t) (tail : FetchedReturn p t events u) :
      FetchedReturn p s (observeReturn s i :: events) u

def savedRegisters : List (BitVec 5 × Word) :=
  [(27, 80), (28, 88), (25, 64), (26, 72), (23, 48), (24, 56),
   (21, 32), (22, 40), (19, 16), (20, 24), (29, 0), (30, 8)]

/-- A proof starts at the first leaf continuation with a truncated status,
the exact body and the saved register words readable in the current frame. -/
structure RejectEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 52
  running : s.status = .Running
  status : s.readReg64 (.gpr 0) = 2
  stackAligned : s.spAligned = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  saves : ∀ r off, (r, off) ∈ savedRegisters → s.mem.canRead (s.sp + off) 8 = true

def rejectTrace (base sp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 52, none, none),
   (base + 200, some (sp + 80, 16), none), (base + 204, some (sp + 64, 16), none),
   (base + 208, some (sp + 48, 16), none), (base + 212, some (sp + 32, 16), none),
   (base + 216, some (sp + 16, 16), none), (base + 220, some (sp, 16), none),
   (base + 224, none, none)]

def RejectExpected : Prop :=
  ∀ (base : Word) (s : State), RejectEntry base s →
    ∃ t, FetchedReturn (program base) s (rejectTrace base s.sp) t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.sp = s.sp + 144 ∧ t.readReg64 (.gpr 0) = 2 ∧
      (∀ r off, (r, off) ∈ savedRegisters → t.readReg64 (.gpr r) = s.mem.read64 (s.sp + off))

end Quic.V2.ARM64
