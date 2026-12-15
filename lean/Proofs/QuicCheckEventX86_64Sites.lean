import Proofs.QuicCheckEventWindow
import Proofs.QuicCheckEventX86_64Direct

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

def link24 (c : Call os) (size : 56 ≤ c.d.a.count) : Window c.d 24 137 9 := by
  refine ⟨c.d.datagram,.inl rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.d.datagram.address]
    have sites := c.d.sites
    have diff : c.d.datagram.site.pc - (Linked.entry os.profile).toNat = 137 := by
      cases os <;> simp only [CheckAddr.X86_64.OS.profile,Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.1];rfl
    rw [diff]
  · rw [codeWidth c];decide

def link32 (c : Call os) (size : 64 ≤ c.d.a.count) : Window c.d 32 167 9 := by
  refine ⟨c.d.dial,.inr rfl,?_,by decide,size,by decide,?_⟩
  · rw [c.d.dial.address]
    have sites := c.d.sites
    have diff : c.d.dial.site.pc - (Linked.entry os.profile).toNat = 167 := by
      cases os <;> simp only [CheckAddr.X86_64.OS.profile,Linked.outgoing,List.cons.injEq] at sites
      all_goals rw [← sites.2.1];rfl
    rw [diff]
  · rw [codeWidth c];decide

end Quic.CheckEvent.X86_64
