import Proofs.QuicStreamTellARM64ActionExecute
import Proofs.QuicStreamTellARM64RoomSetup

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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State}

structure ActionArgs (a : Invocation os) (j : NoticeSite) (s : Arm64.State) : Prop where
  active : Active a s (callOffset j.actionCall)
  actions : reg s 0 = a.b.actions
  reserve : reg s 1 = (cell os.profile a.b (actionArg os.profile))
  output : reg s 2 = (cell os.profile a.b (actionOut os.profile))

theorem ActionArgs.start (h : ActionArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.actionCall s
    Launched a m slots j.actionCall u → AtAction a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.actionIndex] at ret
  have pc := k.pc
  rw [j.actionKind] at pc
  exact ⟨k.frame,k.live,pc,h.actions,h.reserve,h.output,k.sp,ret⟩

theorem ActionArgs.back (h : ActionArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.actionCall s
    Launched a m slots j.actionCall u → ActionReturn a u t j.index →
      Active a t (callOffset j.actionCall + 4) ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  intro u launched done
  have pc := done.pc
  rw [← j.actionIndex,← resume_eq e] at pc
  have vec := congrArg Arm64.State.vregs done.keep.1
  change t.vregs = u.vregs at vec
  have sp := congrArg Arm64.State.sp done.keep.1
  change t.sp = u.sp at sp
  refine ⟨?_,
    done.keep.2 21 (by decide) (by decide),
    done.keep.2 22 (by decide) (by decide),
    done.keep.2 23 (by decide) (by decide),
    done.keep.2 24 (by decide) (by decide),
    done.keep.2 25 (by decide) (by decide)⟩
  exact ⟨done.frame,pc,sp.trans h.active.sp,
    (done.keep.2 27 (by decide) (by decide)).trans h.active.arena,
    (done.keep.2 28 (by decide) (by decide)).trans h.active.actions,
    (done.keep.2 20 (by decide) (by decide)).trans h.active.stream,
    (done.keep.2 19 (by decide) (by decide)).trans h.active.connection,
    (done.keep.2 26 (by decide) (by decide)).trans h.active.freed,
    done.live,vec.trans h.active.vectors,(done.keep.2 18 (by decide) (by decide)).trans h.active.platform⟩

end Quic.StreamTell.ARM64
