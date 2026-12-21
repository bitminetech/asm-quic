import Proofs.QuicConnTellX86HandleSetup
import Proofs.QuicConnTellListWrite

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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

variable {q : Request} {closing : Bool} {t : Cpu} {es : ConnHandleLog}

theorem HandleArgs.startConn (h : HandleArgs a closing record s) (e : Loaded l a)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    let u := invoke a.b (handleCall closing) s
    Launched a m slots (handleCall closing) u → AtConn closing a u (record+16) := by
  intro u k
  have ret := k.link
  rw [resume_eq e,connIndex closing] at ret
  have pc := k.pc
  rw [handleKind] at pc
  exact ⟨k.frame,k.live,pc,h.arena,h.slot,h.output,k.sp,ret,k.direction,dst,aligned⟩

theorem HandleArgs.backConn (h : HandleArgs a closing record s) (e : Loaded l a) :
    let u := invoke a.b (handleCall closing) s
    Launched a m slots (handleCall closing) u → ConnReturn closing a u t (record+16) q es →
      Active a t (callOffset (handleCall closing) + 5) ∧ (t.regs.rbp = s.regs.rbp) := by
  intro u launched done
  have pc := done.pc
  rw [← connIndex closing,← resume_eq e] at pc
  have kept := done.keep
  have env := done.ambient
  simp only [ConnHandle.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [ConnHandle.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,r12,_,actions,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨?_,bp⟩
  refine ⟨done.frame,pc,done.sp,arena.trans h.active.arena,actions.trans h.active.actions,
    r12.trans h.active.reserve,bx.trans h.active.connection,done.live,df.trans h.active.direction,?_⟩
  rw [← h.active.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.ConnTell.X86_64
