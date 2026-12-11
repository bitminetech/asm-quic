import Models.QuicZeroX86_64
import Expected.QuicZeroContract

namespace Quic.Zero.X86_64
open X86

def transfer (entry dst : Address) (i : Nat) : Event :=
  ⟨⟨address entry 8, 2⟩, none, some ⟨address dst i, 1⟩⟩

def transfers (entry dst : Address) (first count : Nat) : List Event :=
  (List.range count).map fun i => transfer entry dst (first + i)

def expectedTrace (entry dst countPointer stack : Address) (count : Nat) : List Event :=
  ⟨⟨entry, 3⟩, some ⟨countPointer, 8⟩, none⟩ ::
  ⟨⟨address entry 3, 5⟩, none, none⟩ ::
  transfers entry dst 0 count ++
  [⟨⟨address entry 8, 2⟩, none, none⟩,
   ⟨⟨address entry 10, 1⟩, some ⟨stack, 8⟩, none⟩]

def ambient (s : Cpu) := (s.flags, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

structure Entry (entry : Address) (s : Cpu) where
  rip : s.rip = entry
  running : s.ms = none
  df : s.flags.df = false
  loaded : HasImage entry s.mem
  count : Nat
  readableCount : s.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 count
  countFits : count < 2^64
  destinationFits : s.regs.rdi.toNat + count ≤ 2^64
  disjointCode : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < image.length → p ≠ address entry i
  disjointStack : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < 8 → p ≠ address s.regs.rsp i
  disjointCount : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < 8 → p ≠ address s.regs.rsi i
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0
  continuationCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true

def CallExpected : Prop :=
  ∀ entry s (condition : Entry entry s), ∃ out : Cpu,
    Executes entry (expectedTrace entry s.regs.rdi s.regs.rsi s.regs.rsp condition.count) s out ∧
    out.rip = s.mem.readSize .q s.regs.rsp ∧ out.ms = none ∧
    out.regs = { s.regs with
      rax := 0
      rcx := 0
      rdi := address s.regs.rdi condition.count
      rsp := s.regs.rsp + 8 } ∧
    ambient out = ambient s ∧
    Zeroed s.mem.read out.mem.read s.regs.rdi condition.count

def DeterminateExpected : Prop :=
  ∀ entry s t u a b, Executes entry a s t → Executes entry b s u →
    a.length = b.length → a = b ∧ t = u

end Quic.Zero.X86_64
