import Expected.QuicRingTidyX86Trace
import Expected.QuicRingTidyLease

namespace Quic.RingTidy.X86_64

open X86

def ObservedDataLeaseExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (metadataExtent recordsExtent : Nat),
    ExecutionEntry base s →
    Layout s.regs.rdi.toNat s.regs.rsi.toNat metadataExtent recordsExtent
      (capacity s).toNat (initialHead s).toNat (initialCount s).toNat →
    s.regs.rsp.toNat + 8 ≤ 2^64 →
    ∃ events t, Fetched base events s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      (∀ e ∈ events.filterMap (·.2.2.1),
        ReadWithin s.regs.rdi s.regs.rsi metadataExtent recordsExtent (some s.regs.rsp) e) ∧
      WritesWithin s.regs.rdi metadataExtent (events.filterMap (·.2.2.2))

end Quic.RingTidy.X86_64
