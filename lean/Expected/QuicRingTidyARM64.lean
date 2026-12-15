import Models.QuicRingTidyARM64
import Expected.QuicRingTidyContract
import Expected.QuicRingTidyLinked

namespace Quic.RingTidy.ARM64

open Arm64

def DecodeExpected : Prop := words.map decode = instructions.map some

def atSite (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

def FetchExpected : Prop :=
  ∀ (base : Word) (memory : Memory), HasImage base memory →
  ∀ i : Fin words.length,
    (program base).fetchMem memory (atSite base i.val) =
      some (instructions[i.val]'(by exact i.isLt))

def reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)
def metadata (s : State) : Word := reg s 0
def records (s : State) : Word := reg s 1
def word (s : State) (off : Word) : Word := s.mem.read64 (metadata s + off)

def enter (s : State) : State :=
  (((s.writeReg64 (.gpr 2) (word s 0)).writeReg64 (.gpr 3) (word s 8)).writeReg64 (.gpr 4) (word s 16)).setPC (s.pc + 12)

def EntryExpected : Prop :=
  ∀ (base : Word) (s : State), s.pc = base → s.status = .Running →
    HasImage base s.mem →
    (∀ off ∈ ([0, 8, 16] : List Word), s.mem.canRead (metadata s + off) 8 = true) →
    Fetched (program base)
      [(base, some (metadata s, 8), none),
       (base + 4, some (metadata s + 8, 8), none),
       (base + 8, some (metadata s + 16, 8), none)]
      s (enter s)

def infoAddress (s : State) : Word := records s + (reg s 3 <<< (7 : Nat)) + 16
def recordInfo (s : State) : Word := s.mem.read64 (infoAddress s)
def live (s : State) : Bool := (recordInfo s).getLsbD 24

def liveFlags (v : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v 0x1000000 old).2.getD old

def probe (base : Word) (s : State) : State :=
  if reg s 4 = 0 then s.setPC (atSite base 14)
  else
    let t := (s.writeReg64 (.gpr 5) (recordInfo s &&& 0x1000000)).setPState (liveFlags (recordInfo s) s.pstate)
    t.setPC (atSite base (if live s then 14 else 9))

def probeTrace (base : Word) (s : State) : List TraceEvent :=
  let guard := (atSite base 3, none, none)
  if reg s 4 = 0 then [guard]
  else [guard, (atSite base 4, none, none), (atSite base 5, none, none),
    (atSite base 6, some (infoAddress s, 8), none),
    (atSite base 7, none, none), (atSite base 8, none, none)]

def ProbeExpected : Prop :=
  ∀ (base : Word) (s : State), s.pc = atSite base 3 → s.status = .Running →
    HasImage base s.mem →
    (reg s 4 ≠ 0 → s.mem.canRead (infoAddress s) 8 = true) →
    Fetched (program base) (probeTrace base s) s (probe base s)

def compareFlags (head capacity : Word) : PState :=
  (AddWithCarry64 head (~~~capacity) true).2

def wrappedHead (head capacity : Word) : Word :=
  if head + 1#64 = capacity then 0#64 else head + 1#64

def retire (base : Word) (s : State) : State :=
  let t := (s.writeReg64 (.gpr 4) (reg s 4 - 1)).writeReg64 (.gpr 3)
    (wrappedHead (reg s 3) (reg s 2))
  (t.setPState (compareFlags (reg s 3 + 1) (reg s 2))).setPC (atSite base 3)

def retireTrace (base : Word) : List TraceEvent :=
  [9, 10, 11, 12, 13].map (fun index => (atSite base index, none, none))

def RetireExpected : Prop :=
  ∀ (base : Word) (s : State), s.pc = atSite base 9 → s.status = .Running →
    HasImage base s.mem →
    Fetched (program base) (retireTrace base) s (retire base s)

def StoreSeparated (base dst : Word) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 72 →
    dst + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def finish (s : State) : State :=
  let mem := (s.mem.write64 (metadata s + 8) (reg s 3)).write64 (metadata s + 16) (reg s 4)
  ((s.setMem mem).writeReg64 (.gpr 0) 0).setPC (reg s 30)

def finishTrace (base : Word) (s : State) : List TraceEvent :=
  [(atSite base 14, none, some (metadata s + 8, 8)),
   (atSite base 15, none, some (metadata s + 16, 8)),
   (atSite base 16, none, none), (atSite base 17, none, none)]

def FinishExpected : Prop :=
  ∀ (base : Word) (s : State), s.pc = atSite base 14 → s.status = .Running →
    HasImage base s.mem →
    StoreSeparated base (metadata s + 8) → StoreSeparated base (metadata s + 16) →
    s.mem.canWrite (metadata s + 8) 8 = true →
    s.mem.canWrite (metadata s + 16) 8 = true →
    Fetched (program base) (finishTrace base s) s (finish s)

def slotInfoAddress (s : State) (i : Nat) : Word :=
  records s + (BitVec.ofNat 64 i <<< (7 : Nat)) + 16

def slotLive (s : State) (i : Nat) : Bool :=
  (s.mem.read64 (slotInfoAddress s i)).getLsbD 24

def platformState (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

structure ScanFrame (s t : State) : Prop where
  memory : t.mem = s.mem
  running : t.status = s.status
  metadata : ARM64.metadata t = ARM64.metadata s
  records : ARM64.records t = ARM64.records s
  capacity : reg t 2 = reg s 2
  stack : t.sp = s.sp
  nonvolatile : ∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r
  vector : t.vregs = s.vregs
  syscallTrace : t.trace = s.trace
  platform : platformState t = platformState s

def LoopExpected : Prop :=
  ∀ (base : Word) (s : State), s.pc = atSite base 3 → s.status = .Running →
    HasImage base s.mem →
    (reg s 2).toNat ≤ maximumCapacity →
    (reg s 3).toNat < (reg s 2).toNat →
    (∀ i, i < (reg s 2).toNat → s.mem.canRead (slotInfoAddress s i) 8 = true) →
    let result := scan (slotLive s) (reg s 2).toNat (reg s 3).toNat (reg s 4).toNat
    ∃ events t, Fetched (program base) events s t ∧ t.pc = atSite base 14 ∧
      ScanFrame s t ∧ (reg t 3).toNat = result.1 ∧ (reg t 4).toNat = result.2.1 ∧
      events.length ≤ 11 * (reg s 4).toNat + 6 ∧
      events.filterMap (·.2.1) = result.2.2.map (fun i => (slotInfoAddress s i, 8)) ∧
      events.filterMap (·.2.2) = []

structure ExecutionEntry (base : Word) (s : State) : Prop where
  entry : s.pc = base
  running : s.status = .Running
  image : HasImage base s.mem
  alignedStack : s.sp.toNat % 16 = 0
  metadataReads : ∀ off ∈ ([0, 8, 16] : List Word),
    s.mem.canRead (metadata s + off) 8 = true
  ringReads : ∀ i, i < (word s 0).toNat →
    s.mem.canRead (slotInfoAddress s i) 8 = true
  boundedCapacity : (word s 0).toNat ≤ maximumCapacity
  headInRange : (word s 8).toNat < (word s 0).toNat
  countInRange : (word s 16).toNat ≤ (word s 0).toNat
  headWrite : s.mem.canWrite (metadata s + 8) 8 = true
  countWrite : s.mem.canWrite (metadata s + 16) 8 = true
  headSeparate : StoreSeparated base (metadata s + 8)
  countSeparate : StoreSeparated base (metadata s + 16)

def referenceHead (s : State) : Word :=
  BitVec.ofNat 64 (nextHead (slotLive s) (word s 0).toNat (word s 8).toNat (word s 16).toNat)

def referenceCount (s : State) : Word :=
  BitVec.ofNat 64 (nextCount (slotLive s) (word s 0).toNat (word s 8).toNat (word s 16).toNat)

def referenceMemory (s : State) : Memory :=
  (s.mem.write64 (metadata s + 8) (referenceHead s)).write64
    (metadata s + 16) (referenceCount s)

def readTrace (s : State) : List (Word × Nat) :=
  [(metadata s, 8), (metadata s + 8, 8), (metadata s + 16, 8)] ++
    (scan (slotLive s) (word s 0).toNat (word s 8).toNat (word s 16).toNat).2.2.map
      (fun i => (slotInfoAddress s i, 8))

def ExecutionResult (base : Word) (s : State) : Prop :=
    ∃ events t, Fetched (program base) events s t ∧
      t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      t.mem = referenceMemory s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r) ∧
      t.vregs = s.vregs ∧ t.trace = s.trace ∧
      events.length ≤ 11 * (word s 16).toNat + 13 ∧
      events.filterMap (·.2.1) = readTrace s ∧
      events.filterMap (·.2.2) = [(metadata s + 8, 8), (metadata s + 16, 8)]

def ExecutionExpected : Prop :=
  ∀ (base : Word) (s : State), ExecutionEntry base s → ExecutionResult base s

open Quic.Put24.Contract

def continuation (p : Profile) (load : Load p) : Word :=
  load.actualCall + BitVec.ofNat 64 p.callLength

def LinkedExecutionExpected (p : Profile) : Prop :=
  ∀ (load : Load p) (site : Linked.Site) (s : State),
    Linked.LinkedCall p load site s.mem.read8 →
    ExecutionEntry load.actualEntry s →
    reg s 30 = continuation p load →
    (load.actualCall + Linked.displacement p site = load.actualEntry) ∧
    ExecutionResult load.actualEntry s

end Quic.RingTidy.ARM64
