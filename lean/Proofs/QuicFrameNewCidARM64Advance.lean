import Proofs.QuicFrameNewCidARM64Store

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def advanceLog (p : Buffers) : List Event :=
  [⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, []⟩]

theorem advanceField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (p37 : At a s 136)
    (choice : k = 16#64 ∨ k = 8#64) :
    ∃ t, Runs a (advanceLog (buffers a)) s t ∧ Produced a xs (k >>> (1 : Nat)) i v t ∧
      At a t (if k ≠ 8#64 then 56 else 148) := by
  have h := q.reading.fixed
  have c := h.base
  let u38 := opd341fd4a s
  have r37 := site34 e p37
  have p38 : At a u38 140 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := opf100115f u38
  have r38 := site35 e p38
  have p39 : At a u39 144 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have pre := r37.append (r38)
  have run := pre.append (site36 e p39)
  have shiftedMask : reg u39 10 = k >>> (1 : Nat) := by
    change reg s 10 >>> (1 : Nat) = _
    rw [h.mask]
  have bit : ConditionHolds .NE u39.pstate = decide (k ≠ 8#64) := by
    change ConditionHolds .NE (AddWithCarry64 (reg u39 10) (~~~4#64) true).2 = _
    rw [shiftedMask]
    rcases choice with rfl|rfl <;> rfl
  let t := {u39 with pc := (buffers a).entry + BitVec.ofNat 64 (if k ≠ 8#64 then 56 else 148)}
  have eq : op54fffd41 u39 = t := by
    unfold op54fffd41 t
    rw [bit,p39.pc]
    by_cases b : k ≠ 8#64 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,shiftedMask⟩,q.reading.cursor⟩,q.result⟩,rfl,c.live,c.frame⟩
  simpa only [observe,advanceLog,List.nil_append,List.cons_append] using run

end Quic.FrameNewCid.ARM64
