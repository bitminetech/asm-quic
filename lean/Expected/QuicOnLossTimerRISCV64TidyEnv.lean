import Expected.QuicOnLossTimerRISCV64TidyCall

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnLossTimer.Registered

open Quic.RingTidy.RISCV64 (scanPC siteHigh)
structure TidyEnv (a : Invocation) : Prop where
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

end Quic.OnLossTimer.RISCV64
