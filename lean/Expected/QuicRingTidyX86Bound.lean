import Expected.QuicRingTidyX86

namespace Quic.RingTidy.X86_64

open X86 Quic.Put24.Contract

/-- At most one wrap can occur before the entry count is exhausted. -/
def wrapAllowance (s : Cpu) : Nat :=
  if s.regs.r8.toNat ≤ s.regs.rcx.toNat + s.regs.rdx.toNat then 1 else 0

def TightLoopExpected : Prop :=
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
      es.filterMap (·.2.2.2) = []

def TightExecutionResult (base : Val) (s : Cpu) : Prop :=
  ∃ es t, Fetched base es s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
    t.regs.rax = 0 ∧ t.ms = none ∧ t.mem = referenceMemory s ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ abiFrame t = abiFrame s ∧
    es.length ≤ 13 * (initialCount s).toNat + 15 ∧
    es.filterMap (·.2.2.1) = readTrace s ∧
    es.filterMap (·.2.2.2) = [(s.regs.rdi + 8, 8), (s.regs.rdi + 16, 8)]

def TightExecutionExpected : Prop :=
  ∀ (base : Val) (s : Cpu), ExecutionEntry base s → TightExecutionResult base s

def TightLinkedExecutionExpected (p : Profile) : Prop :=
  ∀ (load : Load p) (site : Linked.Site) (s : Cpu),
    Linked.LinkedCall p load site s.mem.read →
    ExecutionEntry load.actualEntry s →
    s.mem.readSize .q s.regs.rsp = load.actualCall + BitVec.ofNat 64 p.callLength →
    (load.actualCall + Linked.displacement p site = load.actualEntry) ∧
    TightExecutionResult load.actualEntry s

end Quic.RingTidy.X86_64
