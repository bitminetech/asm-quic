import Proofs.QuicCheckEventWindow
import Proofs.QuicCheckEventARM64Direct

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

def link24 (c : Call os) (size : 56 ≤ c.d.a.count) : Window c.d 24 156 8 := by
  refine ⟨c.d.datagram,.inl rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.d.datagram.address]
    have sites := c.d.sites
    have diff : c.d.datagram.site.pc - (Linked.entry os.profile).toNat = 156 := by
      cases os <;> simp only [CheckAddr.ARM64.OS.profile,Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.1];rfl
    rw [diff]
  · rw [codeWidth c];decide

def link32 (c : Call os) (size : 64 ≤ c.d.a.count) : Window c.d 32 192 8 := by
  refine ⟨c.d.dial,.inr rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.d.dial.address]
    have sites := c.d.sites
    have diff : c.d.dial.site.pc - (Linked.entry os.profile).toNat = 192 := by
      cases os <;> simp only [CheckAddr.ARM64.OS.profile,Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.2.1];rfl
    rw [diff]
  · rw [codeWidth c];decide

end Quic.CheckEvent.ARM64
