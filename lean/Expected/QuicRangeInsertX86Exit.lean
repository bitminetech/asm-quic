import Expected.QuicRangeInsertX86Entry

namespace Quic.RangeInsert.X86_64
open X86

def slotBase (s : Cpu) : Val := (s.regs.rsi <<< (4 : Nat)) + s.regs.rdi

def finished (s : Cpu) : Mem :=
  let a := slotBase s
  ((s.mem.writeSize .q (a + 80) s.regs.rdx).writeSize .q (a + 88) s.regs.rdx).writeSize .q
    (s.regs.rdi + 72) (s.regs.r8 + 1)

def StackApart (s : Cpu) (p : Val) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j

def exitTrace (base a space stack : Val) : List Event :=
  [event base 39, event base 42, event base 75, event base 79,
   event base 82 (some (.write (a + 80))), event base 86 (some (.write (a + 88))),
   event base 90, event base 93 (some (.write (space + 72)))] ++ discardTrace base stack

def ExitExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = addr base 39 →
    canonical (addr base 75) = true → canonical (returnAddress s) = true →
    s.regs.r9.toNat ≤ s.regs.rsi.toNat →
    Apart base (slotBase s + 80) → Apart base (slotBase s + 88) → Apart base (s.regs.rdi + 72) →
    StackApart s (slotBase s + 80) → StackApart s (slotBase s + 88) → StackApart s (s.regs.rdi + 72) →
    ∃ t, Traced base (exitTrace base (slotBase s) s.regs.rdi s.regs.rsp) s t ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.ms = none ∧ t.mem = finished s ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .r8 → r ≠ .rsi → t.regs.get r = s.regs.get r)

end Quic.RangeInsert.X86_64
