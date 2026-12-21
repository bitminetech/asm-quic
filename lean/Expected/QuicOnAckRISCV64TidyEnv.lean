import Expected.QuicOnAckRISCV64Platform
import Expected.QuicRingTidyRVFull

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered

open Quic.HeapFree.RISCV64 (reg)
def tidyCall (a : Invocation) (s : RAMMachine) : RingTidy.RISCV64.Call :=
  ⟨mapping a s,s,a.b.child .tidy,reg s .x10,reg s .x11,
    a.physical (reg s .x10 + 8),a.physical (reg s .x10 + 16),reg s .x1⟩

open Quic.RingTidy.RISCV64 (scanPC siteHigh)
def tidyCode (b : Buffers) : Baseline.Region := ⟨b.child .tidy,42⟩
structure TidyEnv (a : Invocation) : Prop where
  aligned : (a.b.child .tidy).toNat % 4 = 0
  valid : (tidyCode a.b).Valid
  separate : (a.b.code .linuxRV).Disjoint (tidyCode a.b)
  fetch : ∀ s t, PlatformFrame a s → PlatformFrame a t →
    ∀ i : Fin RingTidy.RISCV64.sites.length,
      InitialFetchGranules (mapping a s) t
        (scanPC (a.b.child .tidy) RingTidy.RISCV64.offsets[i.val]!)
        RingTidy.RISCV64.sites[i.val].1.low (siteHigh i)
  read : ∀ t, PlatformFrame a t → ∀ v, canRead a.b v 8 →
    OrdinaryRead (mapping a t) t v 8 (.Load .Data)
  mode : ∀ t, PlatformFrame a t →
    (∃ status : Address, t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1) ∧
    ∃ mode : SATPMode, (translationMode .User).run t = .ok mode t

end Quic.OnAck.RISCV64
