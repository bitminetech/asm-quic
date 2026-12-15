import Proofs.QuicCheckEventWindow
import Proofs.QuicCheckEventRISCV64Direct

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false

def link24 (c : Call) (size : 56 ≤ c.g.d.a.count) : Window c.g.d 24 112 8 := by
  refine ⟨c.g.d.datagram,.inl rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.g.d.datagram.address]
    have sites := c.g.d.sites
    have diff : c.g.d.datagram.site.pc - (Linked.entry .linuxRV).toNat = 112 := by
      simp only [Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.1];rfl
    rw [diff]
  · rw [codeWidth];decide

def link32 (c : Call) (size : 64 ≤ c.g.d.a.count) : Window c.g.d 32 144 8 := by
  refine ⟨c.g.d.dial,.inr rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.g.d.dial.address]
    have sites := c.g.d.sites
    have diff : c.g.d.dial.site.pc - (Linked.entry .linuxRV).toNat = 144 := by
      simp only [Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.2.1];rfl
    rw [diff]
  · rw [codeWidth];decide

end Quic.CheckEvent.RVBody
