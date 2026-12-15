import Proofs.QuicOnCloseARM64Out
import Proofs.QuicOnCloseMemory
import Expected.QuicOnCloseARM64World

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)




abbrev Closed (s t : State) := MemoryFrame (Delta c.d) s.mem t.mem

theorem delivered (yes : c.d.active) (r : Passed c s)
    (args : Arguments c.d s.mem.read64)
    (mem : t.mem = ConnClose.ARM64.expectedMemory s) :
    Closed c s t ∧ Frame c t ∧ Result c.d (fun x => some (c.s.mem.read8 x)) (fun x => some (t.mem.read8 x)) := by
  obtain ⟨xs,plan,eq⟩ := stores c yes r args
  have changed : Closed c s t := by
    unfold Closed
    rw [mem,eq]
    exact deltaFrame c xs plan.permits _
  have outside (x : Address) (out : ¬ c.d.touched x) : t.mem.read8 x = c.s.mem.read8 x := by
    refine (changed.outside _ (fun d => out (d.touched yes))).trans (r.kept.outside _ ?_)
    rintro (hit|⟨_,hit⟩)
    · exact out (.inl hit)
    · exact out ((listedFlag yes hit).touched yes)
  refine ⟨changed,⟨outside,fun x => (changed.perm x).trans (r.kept.perm x)⟩,?_,?_⟩
  · rw [mem,eq]
    exact (writes c).exactBytes c.loans yes plan s.mem
  · intro x hit miss
    obtain ⟨a,b⟩ := c.loans.untouchedRAM yes hit miss
    exact congrArg some ((changed.outside _ a).trans (r.kept.outside _ b))

theorem inactive (no : ¬ c.d.active) (f : Private c t) :
    Frame c t ∧ Result c.d (fun x => some (c.s.mem.read8 x)) (fun x => some (t.mem.read8 x)) := by
  have frame : MemoryFrame c.d.touched c.s.mem t.mem := f.weaken (fun _ hit => Or.inl hit)
  exact ⟨⟨frame.outside,frame.perm⟩,untouchedResult no
    (fun _ hit => congrArg some (f.outside _ (c.loans.cleanRAM hit)))⟩

end Quic.OnClose.ARM64
