import Proofs.QuicOnStreamWriteARM64Allocated

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 240000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, [(.read,frameBase p + 88,8)]⟩,
   ⟨p.entry + 152, 4, []⟩]

theorem reply_test {off : Address} (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (active : Active a s) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148)
    (result : wordAt (bytes s.mem) (a.b.output os.profile) = off) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Control a (allocatedArena a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if off = 0 then 244 else 156) ∧
      reg t 0 = off ∧ Active a t := by
  have cell := output_cell e
  rw [output_addr a.b os] at cell
  rw [output_addr a.b os] at result
  have p37 := c.atPC (off := 148) pc
  let u38 := opf9402fe0 s
  have r37 := site37 e p37 (aligned_sp e c.sp)
    (by rw [c.sp]; exact c.frame.read e _ _ (.inr (.inr cell.read)))
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have value : reg u38 0 = off := by
    change s.mem.read64 (s.sp+88) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r38 := site38 e p38
  have bit : (reg u38 0 == 0#64) = decide (off = 0) := by
    rw [value]; apply Bool.eq_iff_iff.mpr; simp
  have path := (r37.append r38)
  let dest := if off = 0 then 244 else 156
  let t := {u38 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value,⟨active.ptr,active.count⟩⟩
  have eq : opb40002e0 u38 = t := by
    unfold opb40002e0 t dest
    rw [bit,p38.pc]
    by_cases h : off = 0 <;> simp only [h,decide_true,decide_false,if_true,if_false,
      Bool.false_eq_true,BitVec.add_assoc] <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.sp] at path
  exact path

theorem reply_scope (e : Loaded load a) : Scoped os.profile a.b (replyLog a.b) := by
  have cell := output_cell e
  rw [output_addr a.b os] at cell
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnStreamWrite.ARM64
