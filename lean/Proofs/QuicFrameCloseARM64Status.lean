import Proofs.QuicFrameCloseARM64DecoderRun

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


set_option linter.unusedSimpArgs false

def checkStatusLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, []⟩]

theorem checkStatus (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 40)
    {val : Address} (seen : reg s 0 = val) :
    ∃ t, Runs a (checkStatusLog (buffers a)) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if val ≠ 0 then 116 else 44) ∧
      reg t 0 = val := by
  have p10 := c.atPC (off := 40) pc
  have r10 := site10 e p10
  have bit : ((reg s 0 == 0#64) != true) = decide (val ≠ 0) := by
    rw [seen]
    apply Bool.eq_iff_iff.mpr
    simp
  have path := r10
  let dest := if val ≠ 0 then 116 else 44
  let t := {s with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl,seen⟩
  have eq : opb5000260 s = t := by
    unfold opb5000260 t dest
    rw [bit,p10.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,buffers] at path
  exact path

end Quic.FrameClose.ARM64
