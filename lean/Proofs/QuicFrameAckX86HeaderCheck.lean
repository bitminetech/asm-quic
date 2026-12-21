import Proofs.QuicFrameAckX86ThroughHeader
import Proofs.QuicFrameAckX86DelaySites

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def headerCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+99,3,[]⟩,⟨b.entry+102,6,[]⟩]

theorem checkScope (e : Loaded l a) : Scoped os.profile a.b (headerCheck a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 99) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.cons (e.geometry.observed (d := 102) (by rw [size os];decide) (by decide) noAccess) .empty

theorem checkHeader (e : Loaded l a) {s : Cpu} {q : Input} {status endPtr : Address}
    (act : Active a q s 99)
    (code : some s.regs.rax = some status)
    (stop : s.regs.r12 = endPtr) :
    ∃ t, Path engine os.profile a.b (headerCheck a.b) s t ∧
      Active a q t (if status = 0 then 108 else 747) ∧
      bytes t.mem = bytes s.mem ∧ t.regs.r12 = endPtr := by
  have v := Option.some.inj code
  let u := inst99 s
  have r0 := at_inst99 e act.frame act.live act.pc
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [act.pc] at r0
  have p1 : u.rip = a.b.entry+102 := by
    change s.rip+3 = _
    rw [act.pc,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u.flags = decide (status ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [v,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    exact Bool.eq_iff_iff.mpr (by simp)
  have r1 := at_inst102 (s := u) e act.frame act.live p1
  simp only [inst102,check,decide_eq_true_eq] at r1
  by_cases zero : status = 0
  · rw [if_neg (fun bad => bad zero)] at r1
    rw [if_pos zero]
    let t := {u with rip := u.rip+6}
    have p2 : t.rip = a.b.entry+108 := by
      change u.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.work,act.space,act.connection,
      act.live,act.direction,act.ambient⟩,rfl,stop⟩
  · rw [if_pos zero] at r1
    rw [if_neg zero]
    have canon : canonical (a.b.entry+747) = true :=
      (e.executable _ (e.geometry.site (d := 747) (by rw [size os];decide))).2
    have tgt : u.rip+6+639 = a.b.entry+747 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u with rip := a.b.entry+747}
    change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,
      act.live,act.direction,act.ambient⟩,rfl,stop⟩

end Quic.FrameAck.X86_64
