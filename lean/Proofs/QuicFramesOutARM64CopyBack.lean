import Proofs.QuicFramesOutARM64CopyRun
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


variable {t : Arm64.State} {d : Nat}

theorem copyBack (e : Loaded l a) (act : Active a s 844 d) :
    let u := invoke a.b .cryptoCopy s
    AtCopy a q n u → CopyDone a q n u t → Active a t 848 d := by
  intro u h done
  have g := e.geometry
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite os.profile)) := resume_eq e _
  rw [← link] at pc
  obtain ⟨perm,read⟩ := Quic.Copy.ARM64.access_preserved rest.1 rest.2
  have frame : Framed a t := by
    apply h.frame.extend
    refine ⟨?_,perm,read⟩
    intro v away
    have miss : ¬ Copy.Inside (payload a q n).dst (payload a q n).count v := by
      intro hit
      exact away (.inr (.inr (.inl (submem (h.room.dst g) hit))))
    rw [done.memory,if_neg miss]
  have sp : t.sp = u.sp := by
    have eq := congrArg Arm64.State.sp done.frame.2
    exact eq
  have vec : t.vregs = u.vregs := by
    have eq := congrArg Arm64.State.vregs done.frame.2
    exact eq
  refine ⟨frame,pc,sp.trans act.sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,done.live,
    vec.trans act.vectors,?_⟩
  · exact (done.frame.1 27 (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (done.frame.1 23 (by decide) (by decide) (by decide) (by decide)).trans act.packet
  · exact (done.frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans act.connection
  · exact (done.frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans act.cursor
  · exact (done.frame.1 22 (by decide) (by decide) (by decide) (by decide)).trans act.limit
  · exact (done.frame.1 24 (by decide) (by decide) (by decide) (by decide)).trans act.start
  · exact (done.frame.1 25 (by decide) (by decide) (by decide) (by decide)).trans act.report
  · exact (done.frame.1 26 (by decide) (by decide) (by decide) (by decide)).trans act.sprec
  · exact (done.frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans act.space
  · exact (done.frame.1 18 (by decide) (by decide) (by decide) (by decide)).trans act.platform

end Quic.FramesOut.ARM64
