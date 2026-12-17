import Proofs.QuicOnOpenStreamARM64Flag

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, [(.read,frameBase p + 64,8)]⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem offset_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 48)
    (result : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if a.x.offset = 0 then 120 else 56) ∧
      reg t 0 = a.x.offset := by
  have cell := request_cell e
  rw [request_addr a.b os] at result
  have p12 := c.atPC (off := 48) pc
  let u13 := opf94023e0 s
  have r12 := site12 e p12 (aligned_sp e c.sp)
    (by rw [c.sp]; exact c.frame.read e _ _ (.inr (.inr (.inr cell.read))))
  have p13 : At a u13 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have value : reg u13 0 = a.x.offset := by
    change s.mem.read64 (s.sp+64) = _
    rw [c.sp,read_word _ _ cell.fit]; exact result
  have r13 := site13 e p13
  have bit : (reg u13 0 == 0#64) = decide (a.x.offset = 0) := by
    rw [value]; apply Bool.eq_iff_iff.mpr; simp
  have path := (r12.append r13)
  let dest := if a.x.offset = 0 then 120 else 56
  let t := {u13 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : opb4000220 u13 = t := by
    unfold opb4000220 t dest
    rw [bit,p13.pc]
    by_cases h : a.x.offset = 0 <;> simp only [h,decide_true,decide_false,if_true,if_false,
      Bool.false_eq_true,BitVec.add_assoc] <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.sp] at path
  exact path

end Quic.OnOpenStream.ARM64
