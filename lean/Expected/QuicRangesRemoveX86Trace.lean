import Expected.QuicRangesRemoveX86Iteration

namespace Quic.RangesRemove.X86_64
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
    | 40 => .some (.read s.regs.r11)
    | 43 => .some (.write (s.regs.r11-16))
    | 47 => .some (.read (s.regs.r11+8))
    | 51 => .some (.write (s.regs.r11-8))
    | _ => none)

inductive Traced (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Traced base [] s s
  | next {s t : Cpu} {i : Instr} {off : Nat} {e : Event} {es : List Event}
      (pc : s.rip = addr base off) (seen : observe base s off = e)
      (live : s.ms = none) (loaded : fetch base s = some i)
      (tail : Traced base es (step i s) t) : Traced base (e::es) s t

def iterationTrace (base src : Val) : List Event :=
  [event base 21, event base 25, event base 28, event base 30, event base 33, event base 37,
    event base 40 (.some (.read src)), event base 43 (.some (.write (src-16))),
    event base 47 (.some (.read (src+8))), event base 51 (.some (.write (src-8))),
    event base 55, event base 58]

def IterationTraceExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 21 →
    canonical (addr base 21) = true →
    (s.regs.rdx + 1).toNat < s.regs.rcx.toNat →
    Apart base (rangeSource s - 16) → Apart base (rangeSource s - 8) →
    ∃ t, Traced base (iterationTrace base (rangeSource s)) s t ∧ t.rip = addr base 21 ∧ t.ms = none ∧
      t.mem = shiftRAM s ∧ t.regs.rdx = s.regs.rdx + 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → r ≠ .rdx → t.regs.get r = s.regs.get r)

end Quic.RangesRemove.X86_64
