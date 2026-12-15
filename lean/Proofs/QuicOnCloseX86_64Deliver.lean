import Proofs.QuicOnCloseX86_64Out
import Proofs.QuicOnCloseMemory
import Expected.QuicOnCloseX86_64World

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)


abbrev Closed (s t : Cpu) := MemoryFrame (Delta c.d) s.mem t.mem

theorem delivered (yes : c.d.active) (r : Passed c s)
    (args : Arguments c.d (s.mem.readSize .q))
    (mem : t.mem = ConnClose.X86_64.expectedMemory s.rip s) :
    Closed c s t ∧ Frame c t ∧ Result c.d (fun x => some (c.s.mem.read x)) (fun x => some (t.mem.read x)) := by
  obtain ⟨xs,plan,eq⟩ := stores c yes r args
  have changed : Closed c s t := by
    unfold Closed
    rw [mem,eq]
    exact deltaFrame c xs plan.permits _
  have outside (x : Address) (out : ¬ c.d.touched x) : t.mem.read x = c.s.mem.read x := by
    refine (changed _ (fun d => out (d.touched yes))).trans (r.kept _ ?_)
    rintro (hit|⟨_,hit⟩)
    · exact out (.inl hit)
    · exact out ((listedFlag yes hit).touched yes)
  refine ⟨changed,outside,?_,?_⟩
  · rw [mem,eq]
    exact (writes c).exactBytes c.loans yes plan s.mem
  · intro x hit miss
    obtain ⟨a,b⟩ := c.loans.untouchedRAM yes hit miss
    exact congrArg some ((changed _ a).trans (r.kept _ b))

theorem inactive (no : ¬ c.d.active) (f : Private c t) :
    Frame c t ∧ Result c.d (fun x => some (c.s.mem.read x)) (fun x => some (t.mem.read x)) := by
  have frame : MemoryFrame c.d.touched c.s.mem t.mem := f.weaken (fun _ hit => Or.inl hit)
  exact ⟨frame,untouchedResult no
    (fun _ hit => congrArg some (f _ (c.loans.cleanRAM hit)))⟩

end Quic.OnClose.X86_64
