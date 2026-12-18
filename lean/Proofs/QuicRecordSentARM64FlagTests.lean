import Proofs.QuicRecordSentAccounting
import Proofs.QuicRecordSentARM64Calls

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def flightLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, []⟩]

theorem flightTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148) (flags : reg s 22 = BitVec.ofNat 64 a.x.flags) :
    ∃ t, Runs a (flightLog a.b) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if a.x.inFlight then 156 else 172) ∧ reg t 22 = BitVec.ofNat 64 a.x.flags := by
  have p37 := c.atPC (off := 148) pc
  let u38 := opf27e02df s
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have r38 := site38 e p38
  have bit : ConditionHolds .EQ u38.pstate = !a.x.inFlight := by
    change ((reg s 22 &&& 4#64) == 0#64) = _
    rw [flags,← flight_mask e.input.valid]
    apply Bool.eq_iff_iff.mpr
    simp
  let v := {u38 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.x.inFlight then 156 else 172)}
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,rfl,flags⟩
  have path := r37.append r38
  have eq : op540000a0 u38 = v := by
    unfold op540000a0 v
    rw [bit,p38.pc]
    cases a.x.inFlight <;> simp only [BitVec.add_assoc] <;> rfl
  rw [eq] at path
  simp only [observe,p37.pc,p38.pc,List.cons_append,List.nil_append] at path
  exact path

def elicitLog (p : Buffers) : List Event :=
  [⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 176, 4, []⟩]

theorem elicitTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 172) (flags : reg s 22 = BitVec.ofNat 64 a.x.flags) :
    ∃ t, Runs a (elicitLog a.b) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if a.x.eliciting then 180 else 232) ∧ reg t 22 = BitVec.ofNat 64 a.x.flags := by
  have p43 := c.atPC (off := 172) pc
  let u44 := opf27f02df s
  have r43 := site43 e p43
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have r44 := site44 e p44
  have bit : ConditionHolds .EQ u44.pstate = !a.x.eliciting := by
    change ((reg s 22 &&& 2#64) == 0#64) = _
    rw [flags,← elicit_mask e.input.valid]
    apply Bool.eq_iff_iff.mpr
    simp
  let v := {u44 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.x.eliciting then 180 else 232)}
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,rfl,flags⟩
  have path := r43.append r44
  have eq : op540001c0 u44 = v := by
    unfold op540001c0 v
    rw [bit,p44.pc]
    cases a.x.eliciting <;> simp only [BitVec.add_assoc] <;> rfl
  rw [eq] at path
  simp only [observe,p43.pc,p44.pc,List.cons_append,List.nil_append] at path
  exact path

end Quic.RecordSent.ARM64
