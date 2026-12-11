import Models.QuicRangeInsertX86_64

namespace Quic.RangeInsert.X86_64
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
    | 0 => some (.read (s.regs.rdi + 72))
    | 4 => some (.read s.regs.rsi)
    | 33 => some (.read s.regs.rdx)
    | 54 => some (.read (s.regs.rax + 64))
    | 58 => some (.read (s.regs.rax + 72))
    | 62 => some (.write (s.regs.rax + 80))
    | 66 => some (.write (s.regs.rax + 88))
    | 82 => some (.write (s.regs.rsi + 80))
    | 86 => some (.write (s.regs.rsi + 88))
    | 93 => some (.write (s.regs.rdi + 72))
    | 99 | 105 => some (.read s.regs.rsp)
    | _ => none)

inductive Traced (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Traced base [] s s
  | next {s t : Cpu} {i : Instr} {off : Nat} {e : Event} {es : List Event}
      (pc : s.rip = addr base off) (seen : observe base s off = e)
      (live : s.ms = none) (loaded : fetch base s = some i)
      (tail : Traced base es (step i s) t) : Traced base (e :: es) s t

def Apart (base p : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < image.length → p + BitVec.ofNat 64 i ≠ addr base j

def pairBase (s : Cpu) : Val := (s.regs.r9 <<< (4 : Nat)) + s.regs.rdi

def copied (s : Cpu) : Mem :=
  let a := pairBase s
  (s.mem.writeSize .q (a + 80) (s.mem.readSize .q (a + 64))).writeSize .q
    (a + 88) (s.mem.readSize .q (a + 72))

def iterationTrace (base a : Val) : List Event :=
  [event base 39, event base 42, event base 44, event base 47, event base 51,
   event base 54 (some (.read (a + 64))), event base 58 (some (.read (a + 72))),
   event base 62 (some (.write (a + 80))), event base 66 (some (.write (a + 88))),
   event base 70, event base 73]

def IterationExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    HasImage base s.mem → s.ms = none → s.rip = addr base 39 →
    canonical (addr base 39) = true →
    s.regs.rsi.toNat < s.regs.r9.toNat →
    Apart base (pairBase s + 80) → Apart base (pairBase s + 88) →
    ∃ t, Traced base (iterationTrace base (pairBase s)) s t ∧
      t.rip = addr base 39 ∧ t.ms = none ∧ t.mem = copied s ∧
      t.regs.r9 = s.regs.r9 - 1 ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
        t.regs.get r = s.regs.get r)

end Quic.RangeInsert.X86_64
