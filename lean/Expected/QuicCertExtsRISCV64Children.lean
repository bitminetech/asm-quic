import Expected.QuicDerNextRISCV64Aligned
import Expected.QuicExtUnderstoodRISCV64Baseline
import Expected.QuicCertExtsRISCV64Engine

noncomputable section
namespace Quic.CertExts.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered

open Quic.RISCV64.WordRAM

def children (l : Calls .linuxRV) : Children RAMMachine where
  run k s t := match k with
    | .der => ∃ j es, s.regs.get? .x1 = some (DerNext.callReturn (l.der j)) ∧
      Quic.DerNext.RISCV64.Executes es s t ∧ t.regs.get? .PC = some (DerNext.callReturn (l.der j)) ∧
      ∀ e ∈ es, e.pc ≠ DerNext.callReturn (l.der j)
    | .policy => ∃ es, Quic.ExtUnderstood.RISCV64.Executes es s t ∧
      t.regs.get? .PC = some (ExtUnderstood.callReturn l.policy) ∧
      ∀ e ∈ es, e.pc ≠ ExtUnderstood.callReturn l.policy
  witness k s t obs := match k with
    | .der => ∃ (j : Site) (g : Quic.DerNext.RISCV64.Guest) (es : List DerNext.Access), obs = .der es ∧ g.machine = s ∧
      Quic.DerNext.RISCV64.AlignedLoaded (l.der j) g ∧
      Quic.DerNext.RISCV64.alignedModel.run (l.der j) g es
        {(Quic.DerNext.RISCV64.afterPrefix (l.der j) g) with machine := t} ∧
      Equal (DerNext.requirements Quic.DerNext.RISCV64.alignedModel)
    | .policy => ∃ (g : Quic.ExtUnderstood.RISCV64.Guest) (es : List ExtUnderstood.Access), obs = .policy es ∧ g.machine = s ∧
      Quic.ExtUnderstood.RISCV64.Loaded l.policy g ∧
      Quic.ExtUnderstood.RISCV64.registered.run l.policy g es {g with machine := t} ∧
      Equal (ExtUnderstood.requirements Quic.ExtUnderstood.RISCV64.registered)

end Quic.CertExts.RISCV64
