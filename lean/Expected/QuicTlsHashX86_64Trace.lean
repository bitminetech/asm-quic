import Expected.QuicTlsHashX86_64

namespace Quic.TlsHash.X86_64
open X86

/-- Architectural caller observations. Each read or write describes an
eight-byte stack word. Register values and data bytes are not events. -/
inductive WordAccess where
  | read (address : Val)
  | write (address : Val)
  deriving DecidableEq

structure Observation where
  pc : Val
  nextPC : Val
  access : Option WordAccess
  deriving DecidableEq

def observe (i : Instr) (s : Cpu) : Observation :=
  ⟨s.rip, (step i s).rip,
    match i.op with
    | .push .q (.reg _) | .call (.rel _) => some (.write (s.regs.rsp - 8))
    | .pop .q (.reg _) | .ret => some (.read s.regs.rsp)
    | _ => none⟩

inductive ObservedReplay (link : LinkProfile) (base : Val) : Cpu → List Observation → Cpu → Prop
  | done (s) : ObservedReplay link base s [] s
  | next {s t events i} (running : s.ms = none) (fetched : fetch link base s = some i)
      (tail : ObservedReplay link base (step i s) events t) :
      ObservedReplay link base s (observe i s :: events) t

/-- Input addresses and the stack and return sites are public. The payload,
prior output, saved registers, and initial scratch bytes may differ. -/
def PublicEquivalent (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rsp = b.regs.rsp ∧ a.regs.rdi = b.regs.rdi ∧
    a.mem.readSize .q a.regs.rsp = b.mem.readSize .q b.regs.rsp

def CallerTraceExpected : Prop :=
  ∀ link base a b, EntryConditions link base a → EntryConditions link base b → PublicEquivalent a b →
    ∀ c d, Replay link base a 10 c → Replay link base b 10 d →
      ∀ c' d', ShaReturn c c' → ShaReturn d d' →
        ∃ pre post outA outB,
          ObservedReplay link base a pre c ∧ ObservedReplay link base b pre d ∧ pre.length = 10 ∧
          ObservedReplay link base c' post outA ∧ ObservedReplay link base d' post outB ∧ post.length = 8

/-- The six spill slots, internal CALL return word, and incoming RET word. -/
def StackWordInCaller (sp : Val) : Option WordAccess → Prop
  | none => True
  | some (.read address) =>
      address = sp ∨ ∃ n < 6, address = sp - BitVec.ofNat 64 (8 * (n+1))
  | some (.write address) =>
      address = sp - 96 ∨ ∃ n < 6, address = sp - BitVec.ofNat 64 (8 * (n+1))

end Quic.TlsHash.X86_64
