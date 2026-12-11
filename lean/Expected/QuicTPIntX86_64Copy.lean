import Expected.QuicTPIntX86_64Prefix

namespace Quic.TPInt.X86_64

open X86

/-- The three stack copies and publication use the same byte instruction. -/
def byteCopySites : List Nat := [110, 186, 260, 296]

def ByteCopyExpected : Prop :=
  ∀ (base : Val) (off n : Nat) (s : Cpu), off ∈ byteCopySites →
    s.rip = address base off →
    s.ms = none →
    s.flags.df = false →
    memoryImage base s.mem = bytes →
    n < 2^64 →
    s.regs.rcx = BitVec.ofNat 64 n →
    apart base 318 s.regs.rdi n →
    apart s.regs.rsi n s.regs.rdi n →
    ∃ t, Fetched base s (List.replicate (n+1) (address base off)) t ∧
      t.rip = address base (off+2) ∧ t.ms = none ∧ t.flags = s.flags ∧
      t.regs = {s.regs with rsi := address s.regs.rsi n, rdi := address s.regs.rdi n, rcx := 0} ∧
      (∀ i < n, t.mem.read (address s.regs.rdi i) = s.mem.read (address s.regs.rsi i)) ∧
      (∀ a, (∀ i < n, a ≠ address s.regs.rdi i) → t.mem.read a = s.mem.read a)

end Quic.TPInt.X86_64
