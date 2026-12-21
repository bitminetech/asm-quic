import Proofs.QuicPacketBuildCleared
import Proofs.QuicPacketBuildARM64ZeroRun

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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



variable {t : Arm64.State} {d : Address}

theorem zeroBack (e : Loaded l a) (act : Active a s 104 d) :
    let u := invoke a.b .clear s
    AtZero a u → ZeroDone a u t → Active a t 108 d := by
  intro u h done
  have g := e.geometry
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .clear = continuation (a.calls (zeroSite os.profile)) := resume_eq e _
  rw [← link] at pc
  obtain ⟨perm,read⟩ := Quic.Zero.ARM64.access_preserved rest.1 rest.2
  have frame : Framed a t := by
    apply h.frame.extend
    refine ⟨?_,perm,read⟩
    intro v away
    have miss : ¬ Zero.Inside (clearKey a).dst (clearKey a).count v := by
      intro hit
      exact away (.inr (.inl hit))
    rw [done.memory,if_neg miss]
  have sp : t.sp = u.sp := by
    have eq := congrArg Arm64.State.sp done.frame.2
    exact eq
  have vec : t.vregs = u.vregs := by
    have eq := congrArg Arm64.State.vregs done.frame.2
    exact eq
  refine ⟨frame,pc,sp.trans act.sp,?_,?_,?_,?_,?_,?_,done.live,
    vec.trans act.vectors,?_⟩
  · exact (done.frame.1 27 (by decide) (by decide)).trans act.arena
  · exact (done.frame.1 23 (by decide) (by decide)).trans act.packet
  · exact (done.frame.1 19 (by decide) (by decide)).trans act.connection
  · exact (done.frame.1 21 (by decide) (by decide)).trans act.cursor
  · exact (done.frame.1 22 (by decide) (by decide)).trans act.output
  · exact (done.frame.1 20 (by decide) (by decide)).trans act.space
  · exact (done.frame.1 18 (by decide) (by decide)).trans act.platform

end Quic.PacketBuild.ARM64
