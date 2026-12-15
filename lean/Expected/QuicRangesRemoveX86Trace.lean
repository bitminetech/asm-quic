import Expected.QuicRangesRemoveX86Call

namespace Quic.RangesRemove.X86_64
open X86

inductive Access where
  | read (address : Val)
  | write (address : Val)
  | readByte (address : Val)
  | writeByte (address : Val)
  deriving DecidableEq

structure Event where
  pc : Val
  data : Option Access
  deriving DecidableEq

def event (base : Val) (off : Nat) (data : Option Access := none) : Event :=
  ⟨addr base off, data⟩

def observe (base : Val) (s : Cpu) (off : Nat) : Event :=
  event base off (match off with
    | 0 => .some (.readByte s.regs.rdi)
    | 3 => .some (.read s.regs.rsi)
    | 6 => .some (.read (s.regs.rsi+8))
    | 40 => .some (.read s.regs.r11)
    | 43 => .some (.write (s.regs.r11-16))
    | 47 => .some (.read (s.regs.r11+8))
    | 51 => .some (.write (s.regs.r11-8))
    | 62 => .some (.writeByte s.regs.rdi)
    | 66 | 72 => .some (.read s.regs.rsp)
    | _ => none)

inductive Traced (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Traced base [] s s
  | next {s t : Cpu} {i : Instr} {off : Nat} {e : Event} {es : List Event}
      (site : off ∈ offsets) (pc : s.rip = addr base off) (seen : observe base s off = e)
      (live : s.ms = none) (loaded : fetch base s = some i)
      (tail : Traced base es (step i s) t) : Traced base (e::es) s t

def iterationTrace (base src : Val) : List Event :=
  [event base 21, event base 25, event base 28, event base 30, event base 33, event base 37,
    event base 40 (.some (.read src)), event base 43 (.some (.write (src-16))),
    event base 47 (.some (.read (src+8))), event base 51 (.some (.write (src-8))),
    event base 55, event base 58]

def exitTrace (base space stack : Val) : List Event :=
  [event base 21, event base 25, event base 28, event base 60,
    event base 62 (.some (.writeByte space)), event base 64, event base 66 (.some (.read stack))]

def IterationTraceExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 21) = true →
    (s.regs.rdx + 1).toNat < s.regs.rcx.toNat →
    Apart base (rangeSource s - 16) → Apart base (rangeSource s - 8) →
    ∃ t, Traced base (iterationTrace base (rangeSource s)) s t ∧ t.rip = addr base 21 ∧ t.ms = none ∧
      t.mem = shiftRAM s ∧ t.regs.rdx = s.regs.rdx + 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → r ≠ .rdx → t.regs.get r = s.regs.get r)

def ExitTraceExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 60) = true → canonical (returnAddress s) = true →
    s.regs.rcx.toNat ≤ (s.regs.rdx+1).toNat → ByteApart base s.regs.rdi →
    StackByteApart s s.regs.rdi →
    ∃ t, Traced base (exitTrace base s.regs.rdi s.regs.rsp) s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = s.mem.writeSize .b s.regs.rdi (Value.trunc .b (Value.trunc .d (Value.trunc .d s.regs.rcx-1))) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rcx → r ≠ .r10 → t.regs.get r = s.regs.get r)

def preloadTrace (base : Val) (s : Cpu) : List Event :=
  [event base 0 (.some (.readByte s.regs.rdi)), event base 3 (.some (.read s.regs.rsi)), event base 6 (.some (.read (s.regs.rsi+8)))]

def safeTrace (base : Val) : List Event := [event base 10, event base 12]

def rejectTrace (base stack : Val) : List Event :=
  [event base 67, event base 72 (.some (.read stack))]

def entryTrace (base : Val) (s : Cpu) : List Event :=
  preloadTrace base s ++
    (if (capacity s).toNat < (count s).toNat then event base 10 :: rejectTrace base s.regs.rsp
     else safeTrace base ++ if (count s).toNat ≤ (index s).toNat then
       event base 15 :: rejectTrace base s.regs.rsp else [event base 15, event base 17])

def EntryTraceExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 67) = true → canonical (returnAddress s) = true →
    ∃ t,
      Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .r9 → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r) ∧
      (accepted s → t.rip = addr base 21 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rdx = index s ∧ t.regs.rcx = count s ∧ t.regs.r9 = s.regs.rdi + 8) ∧
      (¬ accepted s → t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.regs.rax = 2)

def loopTrace (base space : Val) (cursor fuel : Nat) : List Event :=
  Nat.rec (motive := fun _ => Nat → List Event)
    (fun _ => []) (fun _ rest i => iterationTrace base (rangeAddr space (i+1)) ++ rest (i+1)) fuel cursor

def callTrace (base : Val) (s : Cpu) : List Event :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.regs.rdi
  if n ≤ (capacity s).toNat ∧ i < n then
    entryTrace base s ++ loopTrace base space i (n-1-i) ++ exitTrace base space s.regs.rsp
  else entryTrace base s

def CallTraceExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, Traced base (callTrace base s) s t ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r)

def ObservedTraceExpected : Prop :=
  ∀ base s t, CallEntry base s → CallEntry base t →
    s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
    count s = count t → index s = index t → capacity s = capacity t → returnAddress s = returnAddress t →
    ∃ events u v, Traced base events s u ∧ Traced base events t v ∧ u.rip = v.rip

end Quic.RangesRemove.X86_64
