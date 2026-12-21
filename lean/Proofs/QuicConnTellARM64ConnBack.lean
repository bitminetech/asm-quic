import Proofs.QuicConnTellARM64HandleSetup
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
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

variable {record : Address} {slots : List (Nat × Address)}

variable {q : Request} {closing : Bool} {t : Arm64.State} {es : ConnHandleLog}

theorem HandleArgs.startConn (h : HandleArgs a closing record s) (e : Loaded l a)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    let u := invoke a.b (handleCall closing) s
    Launched a m slots (handleCall closing) u → AtConn closing a u (record+16) := by
  intro u k
  have ret := k.link
  rw [resume_eq e,connIndex closing] at ret
  have pc := k.pc
  rw [handleKind] at pc
  exact ⟨k.frame,k.live,pc,h.arena,h.slot,h.output,k.sp,ret,dst,aligned⟩

theorem HandleArgs.backConn (h : HandleArgs a closing record s) (e : Loaded l a) :
    let u := invoke a.b (handleCall closing) s
    Launched a m slots (handleCall closing) u → ConnReturn closing a u t (record+16) q es →
      Active a t (callOffset (handleCall closing) + 4) ∧ (reg t 20 = reg s 20) := by
  intro u launched done
  have pc := done.pc
  rw [← connIndex closing,← resume_eq e] at pc
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  have sp := congrArg Arm64.State.sp done.ambient
  change t.sp = u.sp at sp
  refine ⟨?_,done.keep 20 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  exact ⟨done.frame,pc,sp.trans h.active.sp,
    (done.keep 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.arena,
    (done.keep 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.actions,
    (done.keep 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.reserve,
    (done.keep 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.connection,
    done.live,vec.trans h.active.vectors,(done.keep 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.active.platform⟩

end Quic.ConnTell.ARM64
