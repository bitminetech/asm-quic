import Models.QuicRingTidyX86_64
import Expected.QuicRingTidyContract
import Expected.QuicRingTidyLinked

namespace Quic.RingTidy.X86_64

open X86

def DecodeExpected : Prop :=
  offsets.map (fun i => decode (byteImage.drop i)) = encoding.map (some ∘ Prod.snd)

def OffsetsExpected : Prop :=
  (encoding.map (fun site => site.2.len)).scanl Nat.add 0 = offsets ++ [byteImage.length]

def capacity (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi
def initialHead (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8)
def initialCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16)

def enter (s : Cpu) : Cpu :=
  { s with
    rip := s.rip + 11
    regs := { s.regs with r8 := capacity s, rcx := initialHead s, rdx := initialCount s } }

def EntryExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base → s.ms = none →
    memoryImage base s.mem = byteImage →
    Fetched base [(base, 3, some (s.regs.rdi, 8), none),
      (base + 3, 4, some (s.regs.rdi + 8, 8), none),
      (base + 7, 4, some (s.regs.rdi + 16, 8), none)] s (enter s)

def finishMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.rdi + 8) s.regs.rcx).writeSize .q (s.regs.rdi + 16) s.regs.rdx

def finishTrace (base : Val) (s : Cpu) : List TraceEvent :=
  [(base + 55, 4, none, some (s.regs.rdi + 8, 8)), (base + 59, 4, none, some (s.regs.rdi + 16, 8)),
   (base + 63, 2, none, none), (base + 65, 1, some (s.regs.rsp, 8), none)]

def OutsideStores (s : Cpu) (addr : Val) : Prop :=
  ∀ i, i < 8 → addr ≠ s.regs.rdi + 8 + BitVec.ofNat 64 i ∧
    addr ≠ s.regs.rdi + 16 + BitVec.ofNat 64 i

def FinishExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 55 → s.ms = none →
    memoryImage base s.mem = byteImage →
    (∀ i, i < byteImage.length → OutsideStores s (base + BitVec.ofNat 64 i)) →
    (∀ i, i < 8 → OutsideStores s (s.regs.rsp + BitVec.ofNat 64 i)) →
    canonical (s.mem.readSize .q s.regs.rsp) = true →
    ∃ t, Fetched base (finishTrace base s) s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.ms = none ∧ t.mem = finishMemory s ∧ t.regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8} ∧
      t.flags.df = s.flags.df ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def GuardExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 11 → s.ms = none →
    memoryImage base s.mem = byteImage →
    canonical (base + 55) = true →
    ∃ t, Fetched base [(base + 11, 3, none, none), (base + 14, 2, none, none)] s t ∧
      t.rip = (if s.regs.rdx = 0 then base + 55 else base + 16) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none

def infoAddress (s : Cpu) : Val := (s.regs.rcx <<< (7 : Nat)) + s.regs.rsi + 16
abbrev live (s : Cpu) : Prop := s.mem.readSize .q (infoAddress s) &&& 0x1000000#64 ≠ 0#64

def probeTrace (base : Val) (s : Cpu) : List TraceEvent :=
  [(base + 16, 3, none, none), (base + 19, 4, none, none), (base + 23, 3, none, none),
   (base + 26, 4, some (infoAddress s, 8), none), (base + 30, 6, none, none),
   (base + 36, 2, none, none)]

def ProbeExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 16 → s.ms = none →
    memoryImage base s.mem = byteImage → canonical (base + 55) = true →
    ∃ t, Fetched base (probeTrace base s) s t ∧
      t.rip = (if live s then base + 55 else base + 38) ∧
      t.regs = {s.regs with rax := s.mem.readSize .q (infoAddress s)} ∧
      t.mem = s.mem ∧ t.ms = none

def wrappedHead (s : Cpu) : Val :=
  if s.regs.rcx + 1#64 = s.regs.r8 then 0#64 else s.regs.rcx + 1#64

def retireTrace (base : Val) (s : Cpu) : List TraceEvent :=
  [(base + 38, 4, none, none), (base + 42, 4, none, none), (base + 46, 3, none, none),
   (base + 49, 2, none, none)] ++
  if s.regs.rcx + 1#64 = s.regs.r8 then [(base + 51, 2, none, none), (base + 53, 2, none, none)] else []

def RetireExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 38 → s.ms = none →
    memoryImage base s.mem = byteImage → canonical (base + 11) = true →
    ∃ t, Fetched base (retireTrace base s) s t ∧ t.rip = base + 11 ∧
      t.regs = {s.regs with rcx := wrappedHead s, rdx := s.regs.rdx - 1} ∧
      t.mem = s.mem ∧ t.ms = none

def slotAddress (s : Cpu) (i : Nat) : Val :=
  (BitVec.ofNat 64 i <<< (7 : Nat)) + s.regs.rsi + 16

def slotLive (s : Cpu) (i : Nat) : Bool :=
  (s.mem.readSize .q (slotAddress s i) &&& 0x1000000#64) != 0#64

def scanFrame (s : Cpu) : Regs := {s.regs with rax := 0, rcx := 0, rdx := 0}

def LoopExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 11 → s.ms = none →
    memoryImage base s.mem = byteImage →
    canonical (base + 11) = true → canonical (base + 55) = true →
    s.regs.rcx.toNat < s.regs.r8.toNat →
    let result := scan (slotLive s) s.regs.r8.toNat s.regs.rcx.toNat s.regs.rdx.toNat
    ∃ es t, Fetched base es s t ∧ t.rip = base + 55 ∧ t.ms = none ∧ t.mem = s.mem ∧
      scanFrame t = scanFrame s ∧ t.regs.rcx.toNat = result.1 ∧ t.regs.rdx.toNat = result.2.1 ∧
      es.length ≤ 14 * s.regs.rdx.toNat + 8 ∧
      es.filterMap (·.2.2.1) = result.2.2.map (fun i => (slotAddress s i, 8)) ∧
      es.filterMap (·.2.2.2) = []

open Quic.Put24.Contract

structure ExecutionEntry (base : Val) (s : Cpu) : Prop where
  entry : s.rip = base
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  alignedStack : s.regs.rsp.toNat % 16 = 8
  loopPC : canonical (base + 11) = true
  exitPC : canonical (base + 55) = true
  capacityBound : (capacity s).toNat ≤ maximumCapacity
  headInside : (initialHead s).toNat < (capacity s).toNat
  countInside : (initialCount s).toNat ≤ (capacity s).toNat
  codeSeparated : ∀ i, i < byteImage.length → OutsideStores s (base + BitVec.ofNat 64 i)
  stackSeparated : ∀ i, i < 8 → OutsideStores s (s.regs.rsp + BitVec.ofNat 64 i)
  returnPC : canonical (s.mem.readSize .q s.regs.rsp) = true

def referenceHead (s : Cpu) : Val :=
  BitVec.ofNat 64 (nextHead (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat)

def referenceCount (s : Cpu) : Val :=
  BitVec.ofNat 64 (nextCount (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat)

def referenceMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.rdi + 8) (referenceHead s)).writeSize .q
    (s.regs.rdi + 16) (referenceCount s)

def readTrace (s : Cpu) : List (Val × Nat) :=
  [(s.regs.rdi, 8), (s.regs.rdi + 8, 8), (s.regs.rdi + 16, 8)] ++
    (scan (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat).2.2.map
      (fun i => (slotAddress s i, 8)) ++ [(s.regs.rsp, 8)]

def abiFrame (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)

def ExecutionResult (base : Val) (s : Cpu) : Prop :=
  ∃ es t, Fetched base es s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
    t.regs.rax = 0 ∧ t.ms = none ∧ t.mem = referenceMemory s ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ abiFrame t = abiFrame s ∧
    es.length ≤ 14 * (initialCount s).toNat + 15 ∧
    es.filterMap (·.2.2.1) = readTrace s ∧
    es.filterMap (·.2.2.2) = [(s.regs.rdi + 8, 8), (s.regs.rdi + 16, 8)]

def ExecutionExpected : Prop :=
  ∀ (base : Val) (s : Cpu), ExecutionEntry base s → ExecutionResult base s

def LinkedExecutionExpected (p : Profile) : Prop :=
  ∀ (load : Load p) (site : Linked.Site) (s : Cpu),
    Linked.LinkedCall p load site s.mem.read →
    ExecutionEntry load.actualEntry s →
    s.mem.readSize .q s.regs.rsp = load.actualCall + BitVec.ofNat 64 p.callLength →
    (load.actualCall + Linked.displacement p site = load.actualEntry) ∧
    ExecutionResult load.actualEntry s

end Quic.RingTidy.X86_64
