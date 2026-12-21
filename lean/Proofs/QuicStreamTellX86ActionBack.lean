import Proofs.QuicStreamTellX86ActionExecute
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

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu}

structure ActionArgs (a : Invocation os) (j : NoticeSite) (s : Cpu) : Prop where
  active : Active a s (callOffset j.actionCall)
  actions : s.regs.rdi = a.b.actions
  reserve : s.regs.rsi = (cell os.profile a.b (actionArg os.profile))
  output : s.regs.rdx = (cell os.profile a.b (actionOut os.profile))

theorem ActionArgs.start (h : ActionArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.actionCall s
    Launched a m slots j.actionCall u → AtAction a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.actionIndex] at ret
  have pc := k.pc
  rw [j.actionKind] at pc
  exact ⟨k.frame,k.live,pc,h.actions,h.reserve,h.output,k.sp,ret,k.direction⟩

theorem ActionArgs.back (h : ActionArgs a j s) (e : Loaded l a) :
    let u := invoke a.b j.actionCall s
    Launched a m slots j.actionCall u → ActionReturn a u t j.index →
      Active a t (callOffset j.actionCall + 5) ∧
      t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 := by
  intro u launched done
  have pc := done.pc
  rw [← j.actionIndex,← resume_eq e] at pc
  have r12 := congrArg (fun w : Cpu => w.regs.r12) done.keep.1
  change t.regs.r12 = s.regs.r12 at r12
  have r13 := congrArg (fun w : Cpu => w.regs.r13) done.keep.1
  change t.regs.r13 = s.regs.r13 at r13
  have r15 := congrArg (fun w : Cpu => w.regs.r15) done.keep.1
  change t.regs.r15 = s.regs.r15 at r15
  have r14 := congrArg (fun w : Cpu => w.regs.r14) done.keep.1
  change t.regs.r14 = s.regs.r14 at r14
  have rbp := congrArg (fun w : Cpu => w.regs.rbp) done.keep.1
  change t.regs.rbp = s.regs.rbp at rbp
  have rbx := congrArg (fun w : Cpu => w.regs.rbx) done.keep.1
  change t.regs.rbx = s.regs.rbx at rbx
  have stack : t.regs.rsp = a.b.fp os.profile := by
    rw [done.stack,launched.sp,childSP,show BitVec.ofNat 64 os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have env : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
    unfold Quic.HeapFree.X86_64.ambient
    rw [done.keep.2]
    have eq := congrArg (fun w : Cpu => (u.flags.df,w.fsBase,w.gsBase,w.xmm,w.mxcsr,w.mmx)) done.keep.1
    exact eq
  refine ⟨?_,r12,
    r13⟩
  exact ⟨done.frame,pc,stack,
    (r15).trans h.active.arena,
    (r14).trans h.active.actions,
    (rbp).trans h.active.stream,
    (rbx).trans h.active.connection,
    done.live,done.keep.2.trans h.active.direction,env.trans h.active.ambient⟩

end Quic.StreamTell.X86_64
