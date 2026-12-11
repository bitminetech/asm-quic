import Reference.QuicCCAckedRFC
import Requirements.QuicCCAckedX86_64

namespace Quic.CCAckedRFC.X86_64

open X86 Quic.CCAcked

def gate : List UInt8 := [0x48, 0x8b, 0x01, 0x48, 0x85, 0xc0, 0x74, 0x03, 0x31, 0xc0, 0xc3]
def bytes := gate ++ CCAcked.X86_64.bytes

def underusedPtr (s : Cpu) : Word := s.regs.rcx
def underused (s : Cpu) : Word := s.mem.readSize .q (underusedPtr s)
def bodyBase (base : Word) : Word := relativeAddress base 11

def gateImage (base : Word) (m : Mem) : List UInt8 :=
  (List.range gate.length).map fun i => UInt8.ofBitVec (m.read (relativeAddress base i))

def decodeGate : List UInt8 → Option Instr
  | [0x48, 0x8b, 0x01, 0x48, 0x85, 0xc0, 0x74, 0x03, 0x31, 0xc0, 0xc3] =>
    some ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩
  | [0x48, 0x85, 0xc0, 0x74, 0x03, 0x31, 0xc0, 0xc3] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x74, 0x03, 0x31, 0xc0, 0xc3] => some ⟨.jcc .e 3, 2⟩
  | [0x31, 0xc0, 0xc3] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def gateFetch (base : Word) (s : Cpu) : Option Instr :=
  decodeGate ((gateImage base s.mem).drop (s.rip - base).toNat)

/-- The gate and the unchanged NewReno body use consecutive fetch regions. -/
inductive Fetched (base : Word) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s u : Cpu} {i : Instr} {trace : List TraceEvent}
      (running : s.ms = none) (instruction : gateFetch base s = some i)
      (remaining : Fetched base (step i s) trace u) :
      Fetched base s (CCAcked.X86_64.observe s i :: trace) u
  | body {s u : Cpu} {trace : List TraceEvent} (atBody : s.rip = bodyBase base)
      (remaining : CCAcked.X86_64.Fetched (bodyBase base) s trace u) :
      Fetched base s trace u

structure Entry (base : Word) (s : Cpu) : Prop where
  pc : s.rip = base
  gateLoaded : gateImage base s.mem = gate
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  separateGate : Apart (CCAcked.X86_64.cc s) stateSize base 11
  canonicalGate : ∀ i, i < 11 → canonical (relativeAddress base i) = true
  flag : AlignedExtent (underusedPtr s) 8
  separateFlag : Apart (CCAcked.X86_64.cc s) stateSize (underusedPtr s) 8
  canonicalFlag : ∀ i, i < 8 → canonical (relativeAddress (underusedPtr s) i) = true
  body : CCAcked.X86_64.Entry (bodyBase base) { s with rip := bodyBase base }

def referenceMemory (s : Cpu) : Mem :=
  if underused s = 0#64 then CCAcked.X86_64.referenceMemory s else s.mem

def expectedTrace (base : Word) (s : Cpu) : List TraceEvent :=
  [(base, some (underusedPtr s, 8), none), (relativeAddress base 3, none, none),
    (relativeAddress base 6, none, none)] ++
    (if underused s = 0#64 then CCAcked.X86_64.expectedTrace (bodyBase base) s
     else [(relativeAddress base 8, none, none), (relativeAddress base 10, some (s.regs.rsp, 8), none)])

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.regs.rax = (transition (CCAcked.X86_64.before s) (CCAcked.X86_64.sent s)
    (CCAcked.X86_64.ackedSize s) (underused s)).status ∧
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .r8 → r ≠ .r9 →
    r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
  t.ms = none ∧ CCAcked.X86_64.ambient t = CCAcked.X86_64.ambient s

def Contract : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 803

def equalRequirements : Quic.Baseline.Requirements where
  image := bytes
  referenceStatus := Contract
  sufficientCapacity := Contract
  referenceOutput := Contract
  priorContentsIndependent := Contract
  rollback := Contract
  commitPropagation := Contract
  memoryBounds := Contract
  resourceOwnership := Contract
  lifetime := Contract
  noBorrowedPendingAccess := Contract
  cancellationSafety := Contract
  noDoubleRelease := Contract
  transferredObligations := Contract
  calleePreconditions := Contract
  callingConvention := Contract
  concurrency := Contract
  memoryOrdering := Contract
  terminationAndBounds := Contract
  progressAssumptions := Contract
  confidentialityClassification := Contract
  publicControlAndAddresses := Contract
  callerConfidentialityObligations := Contract
  timingModel := Contract
  permittedDisclosure := Contract
  otherTimingClaims := Contract
  interactionReference := Contract
  effectPaths := Contract
  queuedOwnership := Contract
  integrationClaims := Contract

def Expected : Prop := Quic.Baseline.Equal equalRequirements

end Quic.CCAckedRFC.X86_64
