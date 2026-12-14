import Expected.QuicPhaseStartLinked
import Expected.QuicPTOPeriodARM64Equal
import Expected.QuicPTOPeriodUncappedARM64Equal
import Expected.QuicPhaseStartContract

namespace Quic.PhaseStart.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset)
open Quic.PTOPeriodUncapped.ARM64 (ptr addr)

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xa90107e0, 0xd2800049, 0xf90013e9, 0xf942a00a,
   0xf903f40a, 0x910083e1, 0x9100a3e2, 0x97ffde2f, 0xb5000180, 0xf94017ea,
   0xf9400fe1, 0xf9400029, 0xab0a0129, 0x540000e2, 0xab0a0129, 0x540000a2,
   0xab0a0129, 0x54000062, 0xb100053f, 0x54000041, 0x92800029, 0xf9400be1,
   0xf903ec29, 0xd2800000, 0xa8c37bfd, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def ptoBase (base : Word) : Word := base - 0x8720

def continuation (base : Word) : Word := addr base 10

def stackBase (s : State) : Word := s.sp - 48

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := addr base i
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[i.val]

structure Entry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) s.mem
  pc : s.pc = base
  running : s.status = .Running
  alignedStack : s.sp.toNat % 16 = 0
  stackLarge : 48 ≤ s.sp.toNat
  alignedReturn : (ptr s 30).toNat % 4 = 0
  connExtent : extent (ptr s 0) connectionSize
  clockExtent : extent (ptr s 1) 8
  connClock : apart (ptr s 0) connectionSize (ptr s 1) 8
  connStack : apart (ptr s 0) connectionSize (stackBase s) 48
  clockStack : apart (ptr s 1) 8 (stackBase s) 48
  codeStack : apart base (4 * words.length) (stackBase s) 48
  ptoStack : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (stackBase s) 48
  codeConn : apart base (4 * words.length) (ptr s 0) connectionSize
  ptoConn : apart (ptoBase base) (4 * Quic.PTOPeriodUncapped.ARM64.words.length) (ptr s 0) connectionSize
  readClock : s.mem.canRead (ptr s 1) 8 = true
  readVariance : s.mem.canRead (ptr s 0 + varianceOffset) 8 = true
  readSmooth : s.mem.canRead (ptr s 0 + smoothOffset) 8 = true
  readDelay : s.mem.canRead (ptr s 0 + delayOffset) 8 = true
  readCount : s.mem.canRead (ptr s 0 + countOffset) 8 = true
  readNext : s.mem.canRead (ptr s 0 + nextOffset) 8 = true
  writeFirst : s.mem.canWrite (ptr s 0 + phaseFirstOffset) 8 = true
  writeClose : s.mem.canWrite (ptr s 0 + previousUntilOffset) 8 = true
  readStack : ∀ i : Fin 6, s.mem.canRead (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeStack : ∀ i : Fin 6, s.mem.canWrite (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true

def nextPN (s : State) : Word := s.mem.read64 (ptr s 0 + nextOffset)

def prefixMemory (s : State) : Memory :=
  let f := stackBase s
  let m := (s.mem.write64 f (ptr s 29)).write64 (f + 8) (ptr s 30)
  let m := (m.write64 (f + 16) (ptr s 0)).write64 (f + 24) (ptr s 1)
  (m.write64 (f + 32) 2).write64 (ptr s 0 + phaseFirstOffset) (nextPN s)

def ptoInputs (s : State) : Quic.PTOPeriodUncapped.PublicWords :=
  ⟨2, s.mem.read64 (ptr s 0 + smoothOffset),
    s.mem.read64 (ptr s 0 + varianceOffset), s.mem.read64 (ptr s 0 + delayOffset),
    s.mem.read64 (ptr s 0 + countOffset)⟩

abbrev Area := Word × Nat
abbrev Event := Word × List Area × List Area

def observe (s : State) (i : Instr) : Event :=
  let (pc, r, w) := Quic.PTOPeriodUncapped.ARM64.observe s i
  match i with
  | .stp .W64 _ _ (.PreIndex .sp off) => (pc, [], [(s.sp + off, 16)])
  | .stp .W64 _ _ (.Offset .sp off) => (pc, [], [(s.sp + off, 16)])
  | .ldp .W64 _ _ _ (.PostIndex .sp _) => (pc, [(s.sp, 16)], [])
  | .ldr _ .X64 _ _ (.Offset .sp off) => (pc, [(s.sp + off, 8)], [])
  | .str .X64 _ (.Offset .sp off) => (pc, [], [(s.sp + off, 8)])
  | .str .X64 _ (.Offset (.gpr r) off) => (pc, [], [(ptr s r + off, 8)])
  | _ => (pc, r.toList, w.toList)

inductive Fetched (p : Program) : State → List Event → State → Prop where
  | done (s : State) : Fetched p s [] s
  | next {s t : State} {i : Instr} {trace : List Event}
      (running : s.status = .Running)
      (fetch : p.fetchMem s.mem s.pc = some i)
      (remaining : Fetched p (p.evalInst i s) trace t) :
      Fetched p s (observe s i :: trace) t

def prefixTrace (base : Word) (s : State) : List Event :=
  [(addr base 0, [], [(stackBase s, 16)]), (addr base 1, [], []),
   (addr base 2, [], [(stackBase s + 16, 16)]), (addr base 3, [], []),
   (addr base 4, [], [(stackBase s + 32, 8)]),
   (addr base 5, [(ptr s 0 + nextOffset, 8)], []),
   (addr base 6, [], [(ptr s 0 + phaseFirstOffset, 8)]),
   (addr base 7, [], []), (addr base 8, [], []), (addr base 9, [], [])]

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (prefixTrace base s) t ∧
      t.mem = prefixMemory s ∧ t.sp = stackBase s ∧
      ptr t 0 = ptr s 0 ∧ ptr t 1 = stackBase s + 32 ∧ ptr t 2 = stackBase s + 40 ∧
      ptr t 29 = stackBase s ∧ ptr t 30 = continuation base ∧
      Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) t ∧
      Quic.PTOPeriodUncapped.ARM64.inputs t = ptoInputs s


/-- Embed the checked PTO leaf's word accesses into the timer's area trace. -/
def embed (e : Quic.PTOPeriodUncapped.Event) : Event := (e.1, e.2.1.toList, e.2.2.toList)

def throughCallMemory (s : State) : Memory :=
  match (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 with
  | none => prefixMemory s
  | some period => (prefixMemory s).write64 (stackBase s + 40) period

/-- Status and continuation immediately after all fetched instructions of the nested call. -/
def ThroughCallExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ (initial ret : State) (trace : List Event),
      Fetched (program base) s (prefixTrace base s) initial ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base))
        initial (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial) ret ∧
      trace = prefixTrace base s ++
        (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map embed ∧
      Quic.PTOPeriodUncapped.ARM64.inputs initial = ptoInputs s ∧
      ptr initial 0 = ptr s 0 ∧ ptr initial 1 = stackBase s + 32 ∧ ptr initial 2 = stackBase s + 40 ∧
      ret.pc = continuation base ∧ ret.sp = stackBase s ∧ ret.status = .Running ∧
      ptr ret 0 = (Quic.PTOPeriodUncapped.result (ptoInputs s)).1 ∧
      ret.mem = throughCallMemory s ∧ trace.length ≤ 39

end Quic.PhaseStart.ARM64
