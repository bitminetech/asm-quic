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

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

theorem RoomArgs.start (h : RoomArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.roomCall s
    Launched a m slots j.roomCall u → AtRoom a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.siteIndex] at ret
  have pc := k.pc
  rw [j.roomKind] at pc
  exact ⟨k.frame,k.live,pc,h.actions,h.reserve,h.output,k.sp,ret⟩

theorem RoomArgs.back (h : RoomArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.roomCall s
    Launched a m slots j.roomCall u → RoomReturn a u t j.index q state es →
      Active a t (callOffset j.roomCall + 4) := by
  intro u launched done
  have pc := done.pc
  rw [← j.siteIndex,← resume_eq e] at pc
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  have sp := congrArg Arm64.State.sp done.ambient
  change t.sp = u.sp at sp
  exact ⟨done.frame,pc,sp.trans h.active.sp,
    (done.keep 27 (by decide) (by decide) (by decide)).trans h.active.arena,
    (done.keep 28 (by decide) (by decide) (by decide)).trans h.active.actions,
    (done.keep 20 (by decide) (by decide) (by decide)).trans h.active.stream,
    (done.keep 19 (by decide) (by decide) (by decide)).trans h.active.connection,
    (done.keep 26 (by decide) (by decide) (by decide)).trans h.active.freed,
    done.live,vec.trans h.active.vectors,(done.keep 18 (by decide) (by decide) (by decide)).trans h.active.platform⟩

end Quic.StreamTell.ARM64
