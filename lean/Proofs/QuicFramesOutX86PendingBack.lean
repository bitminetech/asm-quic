import Proofs.QuicFramesOutX86PendingRun

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


variable {t : Cpu}

theorem pendingBack (act : Active a s (callOffset .pending) 0) (e : Loaded l a) :
    let u := invoke a.b .pending s
    AtPending a u → PendingEvidence a u t → Opened a t 171 := by
  intro u h done
  have g := e.geometry
  have addr : scratchAt os.profile a.b 16 = cell os.profile a.b 48 := by
    cases os <;> rfl
  have wr : writes os.profile a.b (scratchAt os.profile a.b 16) 8 :=
    .inr (.inr (.inr (.inr (g.sharedWord (by decide)))))
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := pendingValue a.b (bytes a.initial.mem)) wr done.mem
  have pc : t.rip = a.b.entry + BitVec.ofNat 64 171 := done.abi.1.trans (queryReturn e)
  rw [addr] at mem
  have bank := h.bank.drop.drop.push (i := 48) (w := pendingValue a.b (bytes a.initial.mem)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have sp : t.regs.rsp = u.regs.rsp + 8 := done.abi.2.2.1
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  obtain ⟨keep,df,_,ambient⟩ := done.abi.2.2.2
  have env : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
    have eq := congrArg (fun v : Cpu => (v.fsBase,v.gsBase,v.xmm,v.mxcsr,v.mmx)) ambient
    unfold Quic.HeapFree.X86_64.ambient
    rw [df]
    exact congrArg (Prod.mk u.flags.df) eq
  refine ⟨⟨frame,pc,top,?_,?_,?_,?_,?_,?_,done.abi.2.1,df.trans act.direction,
    env.trans act.ambient⟩,bank.drop⟩
  · exact (keep .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena
  · exact (keep .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.sprec
  · exact (keep .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.space
  · exact (keep .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection
  · exact (keep .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.cursor
  · exact (keep .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.limit

end Quic.FramesOut.X86_64
