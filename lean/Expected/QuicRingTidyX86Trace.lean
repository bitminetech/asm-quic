import Expected.QuicRingTidyX86Bound

namespace Quic.RingTidy.X86_64

open X86 Quic.Put24.Contract

def traceGuard (base : Val) : List TraceEvent :=
  [(base + 11, 3, none, none), (base + 14, 2, none, none)]

def traceProbe (base address : Val) : List TraceEvent :=
  [(base + 16, 3, none, none), (base + 19, 4, none, none), (base + 23, 3, none, none),
   (base + 26, 4, some (address, 8), none), (base + 30, 6, none, none),
   (base + 36, 2, none, none)]

def traceRetire (base : Val) (wraps : Prop) [Decidable wraps] : List TraceEvent :=
  [(base + 38, 4, none, none), (base + 42, 4, none, none), (base + 46, 3, none, none),
   (base + 49, 2, none, none)] ++
  if wraps then [(base + 51, 2, none, none), (base + 53, 2, none, none)] else []

def scanTrace (base : Val) (address : Nat → Val) (active : Nat → Bool)
    (capacity head : Nat) : Nat → List TraceEvent
  | 0 => traceGuard base
  | n + 1 =>
    traceGuard base ++ (traceProbe base (address head) ++
      if active head then []
      else traceRetire base (head + 1 = capacity) ++
        scanTrace base address active capacity (advanceHead capacity head) n)

def publicTrace (base : Val) (s : Cpu) : List TraceEvent :=
  [(base, 3, some (s.regs.rdi, 8), none), (base + 3, 4, some (s.regs.rdi + 8, 8), none),
   (base + 7, 4, some (s.regs.rdi + 16, 8), none)] ++
  (scanTrace base (slotAddress s) (slotLive s) (capacity s).toNat
    (initialHead s).toNat (initialCount s).toNat ++ finishTrace base s)

def TraceLoopExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = base + 11 → s.ms = none →
    memoryImage base s.mem = byteImage →
    canonical (base + 11) = true → canonical (base + 55) = true →
    s.regs.rcx.toNat < s.regs.r8.toNat →
    s.regs.rdx.toNat ≤ s.regs.r8.toNat →
    let result := scan (slotLive s) s.regs.r8.toNat s.regs.rcx.toNat s.regs.rdx.toNat
    ∃ es t, Fetched base es s t ∧ t.rip = base + 55 ∧ t.ms = none ∧ t.mem = s.mem ∧
      scanFrame t = scanFrame s ∧ t.regs.rcx.toNat = result.1 ∧ t.regs.rdx.toNat = result.2.1 ∧
      es.length ≤ 13 * s.regs.rdx.toNat + 7 + wrapAllowance s ∧
      es.filterMap (·.2.2.1) = result.2.2.map (fun i => (slotAddress s i, 8)) ∧
      es.filterMap (·.2.2.2) = [] ∧
      es = scanTrace base (slotAddress s) (slotLive s) s.regs.r8.toNat
        s.regs.rcx.toNat s.regs.rdx.toNat

def TraceExecutionResult (base : Val) (s : Cpu) : Prop :=
  ∃ es t, Fetched base es s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
    t.regs.rax = 0 ∧ t.ms = none ∧ t.mem = referenceMemory s ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ abiFrame t = abiFrame s ∧
    es.length ≤ 13 * (initialCount s).toNat + 15 ∧
    es.filterMap (·.2.2.1) = readTrace s ∧
    es.filterMap (·.2.2.2) = [(s.regs.rdi + 8, 8), (s.regs.rdi + 16, 8)] ∧ es = publicTrace base s

def TraceExecutionExpected : Prop :=
  ∀ (base : Val) (s : Cpu), ExecutionEntry base s → TraceExecutionResult base s

def PublicEqual (s t : Cpu) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rsp = t.regs.rsp ∧
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp ∧
  capacity s = capacity t ∧ initialHead s = initialHead t ∧ initialCount s = initialCount t ∧
  (∀ i, i < (capacity s).toNat → slotLive s i = slotLive t i)

def TraceNoninterferenceExpected : Prop :=
  ∀ (base : Val) (s t : Cpu), ExecutionEntry base s → ExecutionEntry base t → PublicEqual s t →
    ∃ events left right, Fetched base events s left ∧ Fetched base events t right ∧
      left.rip = s.mem.readSize .q s.regs.rsp ∧ right.rip = t.mem.readSize .q t.regs.rsp ∧
      left.rip = right.rip

end Quic.RingTidy.X86_64
