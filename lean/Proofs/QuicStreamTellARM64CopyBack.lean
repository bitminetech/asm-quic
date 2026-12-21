import Proofs.QuicStreamTellARM64CopyRun
import Proofs.QuicStreamTellMoved

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes} {q : Move} {n : Nat} {t : Arm64.State} {slots : List (Nat × Address)}

theorem copyBack (e : Loaded l a) (act : Active a s (callOffset .moveData))
    {off ptr : Address} (head : HeadReg s off) (base : BlockReg s ptr) (amount : Selected s n) :
    let u := invoke a.b .moveData s
    AtCopy a q n u → CopyDone a q n u t → Installed os.profile a.b m (bytes u.mem) slots →
      Active a t (callOffset .moveData + 4) ∧
      Installed os.profile a.b (copiedBytes q n m) (bytes t.mem) slots ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n := by
  intro u h done bank
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .moveData = continuation (a.calls (copySite os.profile)) := resume_eq e _
  rw [← link] at pc
  obtain ⟨perm,read⟩ := Quic.Copy.ARM64.access_preserved rest.1 rest.2
  have frame : Framed a t := by
    apply h.frame.extend
    refine ⟨?_,perm,read⟩
    intro v away
    have miss : ¬ Copy.Inside (payload a q n).dst (payload a q n).count v := by
      intro hit
      exact away (.inr (.inl (submem h.room.dst hit)))
    rw [done.memory,if_neg miss]
  have sp : t.sp = u.sp := by
    have eq := congrArg Arm64.State.sp done.frame.2
    exact eq
  have vec : t.vregs = u.vregs := by
    have eq := congrArg Arm64.State.vregs done.frame.2
    exact eq
  have installed := bank.copy e.geometry h.room (u := (bytes t.mem))
    (moved (Quic.StreamAdvance.ARM64.bytes_address _) (Quic.StreamAdvance.ARM64.bytes_address _) done.memory)
  refine ⟨⟨frame,pc,sp.trans act.sp,?_,?_,?_,?_,?_,done.live,vec.trans act.vectors,?_⟩,
    installed,?_,?_,?_⟩
  · exact (done.frame.1 27 (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (done.frame.1 28 (by decide) (by decide) (by decide) (by decide)).trans act.actions
  · exact (done.frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans act.stream
  · exact (done.frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans act.connection
  · exact (done.frame.1 26 (by decide) (by decide) (by decide) (by decide)).trans act.freed
  · exact (done.frame.1 18 (by decide) (by decide) (by decide) (by decide)).trans act.platform
  · exact (done.frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans head
  · exact (done.frame.1 22 (by decide) (by decide) (by decide) (by decide)).trans base
  · exact (done.frame.1 24 (by decide) (by decide) (by decide) (by decide)).trans amount

end Quic.StreamTell.ARM64
