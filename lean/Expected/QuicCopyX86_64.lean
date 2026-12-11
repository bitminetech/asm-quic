import Models.QuicCopyX86_64
import Expected.QuicCopyContract

namespace Quic.Copy.X86_64
open X86

def transfer (entry dst src : Address) (i : Nat) : Event :=
  ⟨⟨address entry 3, 2⟩, some ⟨address src i, 1⟩, some ⟨address dst i, 1⟩⟩

def transfers (entry dst src : Address) (first count : Nat) : List Event :=
  (List.range count).map fun i => transfer entry dst src (first + i)

def expectedTrace (entry dst src countPointer stack : Address) (count : Nat) : List Event :=
  ⟨⟨entry, 3⟩, some ⟨countPointer, 8⟩, none⟩ ::
  transfers entry dst src 0 count ++
  [⟨⟨address entry 3, 2⟩, none, none⟩, ⟨⟨address entry 5, 5⟩, none, none⟩,
   ⟨⟨address entry 10, 1⟩, some ⟨stack, 8⟩, none⟩]

def ambient (s : Cpu) := (s.flags, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

structure Entry (entry : Address) (s : Cpu) where
  rip : s.rip = entry
  running : s.ms = none
  df : s.flags.df = false
  loaded : HasImage entry s.mem
  count : Nat
  readableCount : s.mem.readSize .q s.regs.rdx = BitVec.ofNat 64 count
  countFits : count < 2^64
  sourceFits : s.regs.rsi.toNat + count ≤ 2^64
  destinationFits : s.regs.rdi.toNat + count ≤ 2^64
  separated : Separated s.regs.rdi s.regs.rsi count
  disjointCode : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < image.length → p ≠ address entry i
  disjointStack : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < 8 → p ≠ address s.regs.rsp i
  disjointCount : ∀ p, Inside s.regs.rdi count p →
    ∀ i, i < 8 → p ≠ address s.regs.rdx i
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  aligned : s.regs.rdi.toNat % 8 = 0 ∧ s.regs.rsi.toNat % 8 = 0 ∧ s.regs.rdx.toNat % 8 = 0
  continuationCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true

def CallExpected : Prop :=
  ∀ entry s (condition : Entry entry s), ∃ out : Cpu,
    Executes entry (expectedTrace entry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp condition.count) s out ∧
    out.rip = s.mem.readSize .q s.regs.rsp ∧ out.ms = none ∧
    out.regs = { s.regs with
      rax := 0
      rcx := 0
      rsi := address s.regs.rsi condition.count
      rdi := address s.regs.rdi condition.count
      rsp := s.regs.rsp + 8 } ∧
    ambient out = ambient s ∧
    Copied s.mem.read out.mem.read s.regs.rdi s.regs.rsi condition.count

def DeterminateExpected : Prop :=
  ∀ entry s t u a b, Executes entry a s t → Executes entry b s u →
    a.length = b.length → a = b ∧ t = u

end Quic.Copy.X86_64
