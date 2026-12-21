import Proofs.QuicStreamTellARM64HandleSetup
import Proofs.QuicStreamTellARM64StreamExecute
import Proofs.QuicStreamTellListWrite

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
variable {m : Bytes}

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : ConnHandleLog}

theorem HandleArgs.startStream (h : HandleArgs a j.handleSite record s) (e : Loaded l a)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    let u := invoke a.b j.handleCall s
    Launched a m slots j.handleCall u → AtStream a j.index u (record+16) := by
  intro u k
  have slot := h.slot
  have output := h.output
  rw [j.handleSlot] at slot
  rw [j.handleField] at output
  have ret := k.link
  rw [resume_eq e,j.handleIndex] at ret
  have pc := k.pc
  rw [j.handleKind] at pc
  exact ⟨k.frame,k.live,pc,h.arena,slot,output,k.sp,ret,dst,aligned⟩

theorem HandleArgs.backStream (h : HandleArgs a j.handleSite record s) (e : Loaded l a) :
    let u := invoke a.b j.handleCall s
    Launched a m slots j.handleCall u → StreamReturn a u t j.index →
      Active a t (callOffset j.handleCall + 4) ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 ∧ reg t 23 = reg s 23 ∧ reg t 24 = reg s 24 ∧ reg t 25 = reg s 25 := by
  intro u launched done
  have pc := done.pc
  rw [← j.handleIndex,← resume_eq e] at pc
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  have sp := congrArg Arm64.State.sp done.ambient
  change t.sp = u.sp at sp
  refine ⟨?_,
    done.keep 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    done.keep 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    done.keep 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    done.keep 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    done.keep 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  exact ⟨done.frame,pc,sp.trans h.active.sp,
    (done.keep 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.arena,
    (done.keep 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.actions,
    (done.keep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.stream,
    (done.keep 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.connection,
    (done.keep 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.freed,
    done.live,vec.trans h.active.vectors,(done.keep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.platform⟩

end Quic.StreamTell.ARM64
