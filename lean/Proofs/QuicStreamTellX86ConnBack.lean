import Proofs.QuicStreamTellX86HandleSetup
import Proofs.QuicStreamTellListWrite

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

variable {record : Address} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : ConnHandleLog}

theorem HandleArgs.startConn (h : HandleArgs a .openConn record s) (e : Loaded l a)
    (dst : inside a.b.list (record+24) 8) (aligned : (record+24).toNat % 8 = 0) :
    let u := invoke a.b Call.openConn s
    Launched a m slots Call.openConn u → AtConn a u (record+24) := by
  intro u k
  have ret := k.link
  rw [resume_eq e,HandleSite.connIndex] at ret
  have pc := k.pc
  rw [show Call.openConn.kind = .connHandle from rfl] at pc
  exact ⟨k.frame,k.live,pc,h.arena,h.slot,h.output,k.sp,ret,k.direction,dst,aligned⟩

theorem HandleArgs.backConn (h : HandleArgs a .openConn record s) (e : Loaded l a) :
    let u := invoke a.b Call.openConn s
    Launched a m slots Call.openConn u → ConnReturn a u t (record+24) q es →
      Active a t (callOffset Call.openConn + 5) ∧ (t.regs.r12 = s.regs.r12) := by
  intro u launched done
  have pc := done.pc
  rw [← HandleSite.connIndex,← resume_eq e] at pc
  have kept := done.keep
  have env := done.ambient
  simp only [ConnHandle.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [ConnHandle.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,r12,_,actions,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨?_,r12⟩
  refine ⟨done.frame,pc,done.sp,arena.trans h.active.arena,actions.trans h.active.actions,
    bp.trans h.active.stream,bx.trans h.active.connection,done.live,df.trans h.active.direction,?_⟩
  rw [← h.active.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.StreamTell.X86_64
