import Expected.QuicRangeRemoveX86Call

namespace Quic.RangeRemove.X86_64
open X86

inductive Access where
  | read (address : Val)
  | write (address : Val)
  deriving DecidableEq

structure Event where
  pc : Val
  data : Option Access
  deriving DecidableEq

def event (base : Val) (off : Nat) (data : Option Access := none) : Event :=
  ⟨addr base off, data⟩

def observe (base : Val) (s : Cpu) (off : Nat) : Event :=
  event base off (match off with
    | 0 => .some (.read (s.regs.rdi+72))
    | 4 => .some (.read s.regs.rsi)
    | 41 => .some (.read s.regs.r9)
    | 44 => .some (.write (s.regs.r9-16))
    | 48 => .some (.read (s.regs.r9+8))
    | 52 => .some (.write (s.regs.r9-8))
    | 64 => .some (.write (s.regs.rdi+72))
    | 70 | 76 => .some (.read s.regs.rsp)
    | _ => none)

inductive Traced (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Traced base [] s s
  | next {s t : Cpu} {i : Instr} {off : Nat} {e : Event} {es : List Event}
      (pc : s.rip = addr base off) (seen : observe base s off = e)
      (live : s.ms = none) (loaded : fetch base s = some i)
      (tail : Traced base es (step i s) t) : Traced base (e::es) s t

def iterationTrace (base src : Val) : List Event :=
  [event base 22, event base 26, event base 29, event base 31, event base 34, event base 38,
    event base 41 (.some (.read src)), event base 44 (.some (.write (src-16))),
    event base 48 (.some (.read (src+8))), event base 52 (.some (.write (src-8))),
    event base 56, event base 59]

def exitTrace (base space stack : Val) : List Event :=
  [event base 22, event base 26, event base 29, event base 61,
    event base 64 (.some (.write (space+72))), event base 68, event base 70 (.some (.read stack))]

def preloadTrace (base : Val) (s : Cpu) : List Event :=
  [event base 0 (.some (.read (s.regs.rdi+72))), event base 4 (.some (.read s.regs.rsi)), event base 7]

def safeTrace (base : Val) : List Event := [event base 11, event base 13]

def rejectTrace (base stack : Val) : List Event :=
  [event base 71, event base 76 (.some (.read stack))]

def entryTrace (base : Val) (s : Cpu) : List Event :=
  preloadTrace base s ++
    (if 12 < (count s).toNat then event base 11 :: rejectTrace base s.regs.rsp
     else safeTrace base ++ if (count s).toNat ≤ (index s).toNat then
       event base 16 :: rejectTrace base s.regs.rsp else [event base 16, event base 18])

def loopTrace (base space : Val) (cursor fuel : Nat) : List Event :=
  Nat.rec (motive := fun _ => Nat → List Event)
    (fun _ => []) (fun _ rest i => iterationTrace base (rangeAddr space (i+1)) ++ rest (i+1)) fuel cursor

def callTrace (base : Val) (s : Cpu) : List Event :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.regs.rdi
  if n ≤ 12 ∧ i < n then
    entryTrace base s ++ loopTrace base space i (n-1-i) ++ exitTrace base space s.regs.rsp
  else entryTrace base s

def IterationTraceExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 22 →
    canonical (addr base 22) = true →
    (s.regs.rsi + 1).toNat < s.regs.rdx.toNat →
    Apart base (rangeSource s - 16) → Apart base (rangeSource s - 8) →
    ∃ t, Traced base (iterationTrace base (rangeSource s)) s t ∧ t.rip = addr base 22 ∧ t.ms = none ∧
      t.mem = shiftRAM s ∧ t.regs.rsi = s.regs.rsi + 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r8 → r ≠ .r9 → r ≠ .rsi → t.regs.get r = s.regs.get r)

def ExitTraceExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 22 →
    canonical (addr base 61) = true → canonical (returnAddress s) = true →
    s.regs.rdx.toNat ≤ (s.regs.rsi+1).toNat → Apart base (s.regs.rdi+72) →
    StackApart s (s.regs.rdi+72) →
    ∃ t, Traced base (exitTrace base s.regs.rdi s.regs.rsp) s t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = s.mem.writeSize .q (s.regs.rdi+72) (s.regs.rdx-1) ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r)

def EntryTraceExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 71) = true → canonical (returnAddress s) = true →
    ∃ t,
      Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r) ∧
      (accepted s → t.rip = addr base 22 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rsi = index s ∧ t.regs.rdx = count s ∧ t.regs.rcx = s.regs.rdi + 80) ∧
      (¬ accepted s → t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.regs.rax = 2)

def CallTraceExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, Traced base (callTrace base s) s t ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangeRemove.status (count s).toNat (index s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r)

def ObservedTraceExpected : Prop :=
  ∀ base s t, CallEntry base s → CallEntry base t →
    s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
    count s = count t → index s = index t → returnAddress s = returnAddress t →
    ∃ events u v, Traced base events s u ∧ Traced base events t v ∧ u.rip = v.rip

end Quic.RangeRemove.X86_64
