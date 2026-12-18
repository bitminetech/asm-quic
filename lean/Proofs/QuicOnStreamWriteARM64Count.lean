import Proofs.QuicOnStreamWriteARM64Branch

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, [(.read,p.event + 24,8)]⟩,
   ⟨p.entry + 76, 4, []⟩]

theorem count_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72) (ptr : reg s 20 = streamPtr a.b a.x)
    {n : Address} (correct : n = BitVec.ofNat 64 a.x.count) :
    ∃ t, Runs a (countLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if n = 0 then 264 else 80) ∧
      reg t 20 = streamPtr a.b a.x ∧ reg t 24 = n := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).count e.geometry
  rw [← correct] at read
  have fit := subvalid e.geometry.event hit
  have p18 := c.atPC (off := 72) pc
  let u19 := opf9400ef8 s
  have r18 := site18 e p18 (by rw [c.event]; exact c.frame.read e _ _ (.inl hit))
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  have r19 := site19 e p19
  have value : reg u19 24 = n := by
    change s.mem.read64 (reg s 23 + 24) = _
    rw [c.event,read_word _ _ fit]; exact read
  have bit : (reg u19 24 == 0#64) = decide (n = 0) := by
    rw [value]; apply Bool.eq_iff_iff.mpr; simp
  have path := (r18.append r19)
  let dest := if n = 0 then 264 else 80
  let t := {u19 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,ptr,value⟩
  have eq : opb40005f8 u19 = t := by
    unfold opb40005f8 t dest
    rw [bit,p19.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.event] at path
  exact path

end Quic.OnStreamWrite.ARM64
