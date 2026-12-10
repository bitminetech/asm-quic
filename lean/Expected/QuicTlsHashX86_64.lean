import Models.QuicTlsHashX86_64

namespace Quic.TlsHash.X86_64
open X86

/-- scoped architectural caller statement for the linked image. The
memory model is total and entry ownership of the mapped regions is external. -/
structure EntryConditions (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  imageLoaded : memoryBytes s.mem base (image link).length = image link
  targetCanonical : canonical (target link base) = true
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  stackLower : 600 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  layout : tlsLayout s.mem (s.regs.rdi + 704) (s.regs.rdi + 616)
  transcriptSeparate : s.regs.rsp.toNat + 8 ≤ (s.regs.rdi + 704).toNat ∨
    (s.regs.rdi + 704).toNat + 7464 ≤ s.regs.rsp.toNat - 600
  digestSeparate : s.regs.rsp.toNat + 8 ≤ (s.regs.rdi + 616).toNat ∨
    (s.regs.rdi + 616).toNat + 32 ≤ s.regs.rsp.toNat - 600
  codeSeparate : ∀ i < (image link).length,
    outside (base + BitVec.ofNat 64 i) (s.regs.rsp.toNat - 600) 608 ∧
    outside (base + BitVec.ofNat 64 i) (s.regs.rdi + 616).toNat 32

def CallerOutcome (link : LinkProfile) (base : Val) (run : Cpu → Cpu → Prop) (s : Cpu) : Prop :=
  ∃ a b out, Replay link base s 10 a ∧ run a b ∧ Replay link base b 8 out ∧
    out.rip = s.mem.readSize .q s.regs.rsp ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.ms = none ∧ out.regs.rax = 0 ∧ nonvolatile out = nonvolatile s ∧
    memoryBytes out.mem (s.regs.rdi + 616) 32 = (digest s.mem (s.regs.rdi + 704)).toList ∧
    (∀ address, outside address (s.regs.rdi + 616).toNat 32 →
      outside address (s.regs.rsp.toNat - 600) 600 → out.mem.read address = s.mem.read address)

def EqualExpected : Prop :=
  ∀ (run : Cpu → Cpu → Prop) (link : LinkProfile) (base : Val) (s : Cpu),
    EntryConditions link base s → ShaContract run link base → CallerOutcome link base run s

end Quic.TlsHash.X86_64
