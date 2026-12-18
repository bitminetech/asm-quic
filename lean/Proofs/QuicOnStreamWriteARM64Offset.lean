import Proofs.QuicOnStreamWriteARM64Flag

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

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 44, 4, [(.read,frameBase p + 64,8)]⟩,
   ⟨p.entry + 48, 4, []⟩]

theorem offset_test {off : Address} (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 44)
    (result : wordAt (bytes s.mem) (a.b.locator os.profile) = off) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if off = 0 then 264 else 52) ∧
      reg t 0 = off := by
  have cell := locator_cell e
  rw [locator_addr a.b os] at result
  have p11 := c.atPC (off := 44) pc
  let u12 := opf94023e0 s
  have r11 := site11 e p11 (aligned_sp e c.sp)
    (by rw [c.sp]; exact c.frame.read e _ _ (.inr (.inr cell.read)))
  have p12 : At a u12 48 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have value : reg u12 0 = off := by
    change s.mem.read64 (s.sp+64) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r12 := site12 e p12
  have bit : (reg u12 0 == 0#64) = decide (off = 0) := by
    rw [value]; apply Bool.eq_iff_iff.mpr; simp
  have path := (r11.append r12)
  let dest := if off = 0 then 264 else 52
  let t := {u12 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value⟩
  have eq : opb40006c0 u12 = t := by
    unfold opb40006c0 t dest
    rw [bit,p12.pc]
    by_cases h : off = 0 <;> simp only [h,decide_true,decide_false,if_true,if_false,
      Bool.false_eq_true,BitVec.add_assoc] <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.sp] at path
  exact path

end Quic.OnStreamWrite.ARM64
