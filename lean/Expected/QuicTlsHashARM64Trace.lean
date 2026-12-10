import Expected.QuicTlsHashARM64

namespace Quic.TlsHash.ARM64
open Arm64

inductive PairAccess where
  | read (firstByte : BitVec 64)
  | write (firstByte : BitVec 64)
  deriving DecidableEq

structure Observation where
  pc : BitVec 64
  nextPC : BitVec 64
  access : Option PairAccess
  deriving DecidableEq

/-- Both pair transfers are 16 bytes wide. The byte address is the actual
base register value plus the encoded offset for offset and pre-index modes. -/
def observe (i : Instr) (s t : State) : Observation :=
  ⟨s.pc, t.pc,
    match i with
    | .stp .W64 _ _ (.Offset r k) | .stp .W64 _ _ (.PreIndex r k) =>
      some (.write (s.readReg64 r + k))
    | .ldp .W64 false _ _ (.Offset r k) | .ldp .W64 false _ _ (.PreIndex r k) =>
      some (.read (s.readReg64 r + k))
    | .ldp .W64 false _ _ (.PostIndex r _) => some (.read (s.readReg64 r))
    | _ => none⟩

inductive ObservedStep (p : Program) : State → Observation → State → Prop where
  | exec {s : State} {i : Instr} {event : Observation} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (observed : observe i s (p.evalInst i s) = event) :
      ObservedStep p s event (p.evalInst i s)

inductive ObservedReplay (p : Program) : State → List Observation → State → Prop where
  | done (s : State) : ObservedReplay p s [] s
  | step {s t u event trace} (one : ObservedStep p s event t) (rest : ObservedReplay p t trace u) :
      ObservedReplay p s (event :: trace) u

def saveTailTrace (base stack : BitVec 64) : List Observation :=
  [⟨base + 4, base + 8, none⟩,
   ⟨base + 8, base + 12, some (.write (stack + 16))⟩,
   ⟨base + 12, base + 16, some (.write (stack + 32))⟩,
   ⟨base + 16, base + 20, some (.write (stack + 48))⟩,
   ⟨base + 20, base + 24, some (.write (stack + 64))⟩,
   ⟨base + 24, base + 28, some (.write (stack + 80))⟩]

def saveTrace (base stack : BitVec 64) : List Observation :=
  ⟨base, base + 4, some (.write (stack - 96))⟩ :: saveTailTrace base (stack - 96)

def callTrace (base delta : BitVec 64) : List Observation :=
  [⟨base + 28, base + 32, none⟩,
   ⟨base + 32, base + 36, none⟩,
   ⟨base + 36, base + 36 + delta, none⟩]

def restoreTrace (base stack returnPC : BitVec 64) : List Observation :=
  [⟨base + 40, base + 44, some (.read (stack + 80))⟩,
   ⟨base + 44, base + 48, some (.read (stack + 64))⟩,
   ⟨base + 48, base + 52, some (.read (stack + 48))⟩,
   ⟨base + 52, base + 56, some (.read (stack + 32))⟩,
   ⟨base + 56, base + 60, some (.read (stack + 16))⟩,
   ⟨base + 60, base + 64, some (.read stack)⟩,
   ⟨base + 64, returnPC, none⟩]

def PublicEquivalent (a b : State) : Prop :=
  a.pc = b.pc ∧ a.sp = b.sp ∧ a.readReg64 .x0 = b.readReg64 .x0 ∧ a.readReg64 .lr = b.readReg64 .lr

def CallerTraceExpected : Prop :=
  ∀ base delta a b, EntryConditions base delta a → EntryConditions base delta b → PublicEquivalent a b →
    let midA := savePrologue base a
    let midB := savePrologue base b
    let inA := expectedCall base delta midA
    let inB := expectedCall base delta midB
    ∀ outA outB, ShaReturn inA outA → ShaReturn inB outB →
      ∃ pre post,
        pre.length = 10 ∧ post.length = 7 ∧
        ObservedReplay (program base) a pre inA ∧ ObservedReplay (program base) b pre inB ∧
        ObservedReplay (program base) outA post (restoreFull base outA) ∧
        ObservedReplay (program base) outB post (restoreFull base outB)

end Quic.TlsHash.ARM64
