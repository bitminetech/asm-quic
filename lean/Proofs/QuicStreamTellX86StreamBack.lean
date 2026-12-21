import Proofs.QuicStreamTellX86HandleSetup
import Proofs.QuicStreamTellX86StreamExecute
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

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : ConnHandleLog}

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
  exact ⟨k.frame,k.live,pc,h.arena,slot,output,k.sp,ret,k.direction,dst,aligned⟩

theorem HandleArgs.backStream (h : HandleArgs a j.handleSite record s) (e : Loaded l a) :
    let u := invoke a.b j.handleCall s
    Launched a m slots j.handleCall u → StreamReturn a u t j.index →
      Active a t (callOffset j.handleCall + 5) ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  intro u launched done
  have pc := done.pc
  rw [← j.handleIndex,← resume_eq e] at pc
  have kept := done.keep
  have env := done.ambient
  simp only [Handle.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [Handle.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,r12,r13,actions,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨?_,r12,r13⟩
  refine ⟨done.frame,pc,done.sp,arena.trans h.active.arena,actions.trans h.active.actions,
    bp.trans h.active.stream,bx.trans h.active.connection,done.live,df.trans h.active.direction,?_⟩
  rw [← h.active.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.StreamTell.X86_64
