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

/-- The exact body and readable saved register words at the return path. -/
structure RejectEntry (base : Word) (s : State) : Prop where
  running : s.status = .Running
  stackAligned : s.spAligned = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  saves : ∀ r off, (r, off) ∈ savedRegisters → s.mem.canRead (s.sp + off) 8 = true

def epilogueTrace (base sp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 200, some (sp + 80, 16), none), (base + 204, some (sp + 64, 16), none),
   (base + 208, some (sp + 48, 16), none), (base + 212, some (sp + 32, 16), none),
   (base + 216, some (sp + 16, 16), none), (base + 220, some (sp, 16), none),
   (base + 224, none, none)]

def Returned (s t : State) (result : Word) : Prop :=
  t.pc = s.mem.read64 (s.sp + 8) ∧ t.status = .Running ∧ t.mem = s.mem ∧
    t.sp = s.sp + 144 ∧ t.readReg64 (.gpr 0) = result ∧
    (∀ r off, (r, off) ∈ savedRegisters → t.readReg64 (.gpr r) = s.mem.read64 (s.sp + off))

def EpilogueExpected : Prop :=
  ∀ (base : Word) (s : State), RejectEntry base s → s.pc = base + 200 →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (epilogueTrace base s.sp) t ∧
      Returned s t (s.readReg64 (.gpr 0))

def rejectTrace (base sp : Word) : List Quic.Vget.TraceEvent :=
  (base + 52, none, none) :: epilogueTrace base sp

def RejectExpected : Prop :=
  ∀ (base : Word) (s : State), RejectEntry base s →
    s.pc = base + 52 → s.readReg64 (.gpr 0) = 2 →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (rejectTrace base s.sp) t ∧ Returned s t 2

def secondRejectTrace (base sp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 144, none, none), (base + 164, none, none), (base + 168, none, none),
    (base + 172, none, none), (base + 196, none, none)] ++ epilogueTrace base sp

def SecondRejectExpected : Prop :=
  ∀ (base : Word) (s : State), RejectEntry base s →
    s.pc = base + 144 → s.readReg64 (.gpr 0) = 2 →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (secondRejectTrace base s.sp) t ∧ Returned s t 2

end Quic.V2.ARM64
