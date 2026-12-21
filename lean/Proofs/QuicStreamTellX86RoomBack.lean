import Proofs.QuicStreamTellX86RoomSetup

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

theorem RoomArgs.start (h : RoomArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.roomCall s
    Launched a m slots j.roomCall u → AtRoom a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.siteIndex] at ret
  have pc := k.pc
  rw [j.roomKind] at pc
  exact ⟨k.frame,k.live,pc,h.actions,h.reserve,h.output,k.sp,ret,k.direction⟩

theorem RoomArgs.back (h : RoomArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.roomCall s
    Launched a m slots j.roomCall u → RoomReturn a u t j.index q state es →
      Active a t (callOffset j.roomCall + 5) := by
  intro u launched done
  have pc := done.pc
  rw [← j.siteIndex,← resume_eq e] at pc
  have kept := done.keep
  have env := done.ambient
  simp only [Room.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [Room.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,_,_,actions,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨done.frame,pc,done.sp,arena.trans h.active.arena,actions.trans h.active.actions,
    bp.trans h.active.stream,bx.trans h.active.connection,done.live,df.trans h.active.direction,?_⟩
  rw [← h.active.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.StreamTell.X86_64
