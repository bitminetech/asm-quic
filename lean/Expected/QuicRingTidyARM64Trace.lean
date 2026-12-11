import Expected.QuicRingTidyARM64

namespace Quic.RingTidy.ARM64

open Arm64

def scanTrace (base : Word) (address : Nat → Word) (active : Nat → Bool)
    (capacity head : Nat) : Nat → List TraceEvent
  | 0 => [(atSite base 3, none, none)]
  | n + 1 =>
    let probe : List TraceEvent :=
      [(atSite base 3, none, none), (atSite base 4, none, none), (atSite base 5, none, none),
       (atSite base 6, some (address head, 8), none),
       (atSite base 7, none, none), (atSite base 8, none, none)]
    if active head then probe
    else probe ++ (retireTrace base ++ scanTrace base address active capacity (advanceHead capacity head) n)

def publicTrace (base : Word) (s : State) : List TraceEvent :=
  [(base, some (metadata s, 8), none),
   (base + 4, some (metadata s + 8, 8), none),
   (base + 8, some (metadata s + 16, 8), none)] ++
  (scanTrace base (slotInfoAddress s) (slotLive s) (word s 0).toNat
    (word s 8).toNat (word s 16).toNat ++ finishTrace base s)

def TraceLoopExpected : Prop :=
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
      events.filterMap (·.2.2) = [] ∧
      events = scanTrace base (slotInfoAddress s) (slotLive s) (reg s 2).toNat
        (reg s 3).toNat (reg s 4).toNat

def PublicScratch (entryCount before after : Word) : Prop :=
  if entryCount = 0 then after = before else after = 0 ∨ after = 0x1000000

def TraceScratchLoopExpected : Prop :=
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
      events.filterMap (·.2.2) = [] ∧
      events = scanTrace base (slotInfoAddress s) (slotLive s) (reg s 2).toNat
        (reg s 3).toNat (reg s 4).toNat ∧
      PublicScratch (reg s 4) (reg s 5) (reg t 5)

def TraceExecutionResult (base : Word) (s : State) : Prop :=
    ∃ events t, Fetched (program base) events s t ∧
      t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      t.mem = referenceMemory s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r) ∧
      t.vregs = s.vregs ∧ t.trace = s.trace ∧
      events.length ≤ 11 * (word s 16).toNat + 13 ∧
      events.filterMap (·.2.1) = readTrace s ∧
      events.filterMap (·.2.2) = [(metadata s + 8, 8), (metadata s + 16, 8)] ∧
      events = publicTrace base s

def TraceExecutionExpected : Prop :=
  ∀ (base : Word) (s : State), ExecutionEntry base s → TraceExecutionResult base s

def TraceScratchExpected : Prop :=
  ∀ (base : Word) (s : State), ExecutionEntry base s →
    ∃ events t, Fetched (program base) events s t ∧
      t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      t.mem = referenceMemory s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r) ∧
      t.vregs = s.vregs ∧ t.trace = s.trace ∧
      events.length ≤ 11 * (word s 16).toNat + 13 ∧
      events.filterMap (·.2.1) = readTrace s ∧
      events.filterMap (·.2.2) = [(metadata s + 8, 8), (metadata s + 16, 8)] ∧
      events = publicTrace base s ∧
      PublicScratch (word s 16) (reg s 5) (reg t 5)

def PublicEqual (s t : State) : Prop :=
  metadata s = metadata t ∧ records s = records t ∧ reg s 30 = reg t 30 ∧
  (∀ off ∈ ([0, 8, 16] : List Word), word s off = word t off) ∧
  (∀ i, i < (word s 0).toNat → slotLive s i = slotLive t i)

def TraceNoninterferenceExpected : Prop :=
  ∀ (base : Word) (s t : State), ExecutionEntry base s → ExecutionEntry base t → PublicEqual s t →
    ∃ events left right, Fetched (program base) events s left ∧ Fetched (program base) events t right ∧
      left.pc = reg s 30 ∧ right.pc = reg t 30 ∧ left.pc = right.pc

end Quic.RingTidy.ARM64
