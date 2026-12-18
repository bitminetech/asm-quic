import Proofs.QuicOnMaxStreamDataARM64Post


namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem raise_credit (e : Loaded load a) (h : Resolved a s)
    (c : Tested a s 52) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (raiseLog (buffers a) (location a.input)) s t ∧ Updated a t := by
  have f := field a.input e.geometry nz
  have old := before a.input f (mem := bytes s.mem) h.arena
  have b := c.base
  have p0 := b.atPC c.pc
  let u := op8b09026a s
  have r0 : Runs a _ s u := site13 e p0
  have p1 : At a u 56 := by
    refine ⟨?_,b.live,b.frame⟩
    change s.pc+4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u 10 + 120 = location a.input := by
    change reg s 19 + reg s 9 + 120 = _
    rw [c.state,c.slot]
    rfl
  let v := opf9403d49 u
  have r1 : Runs a _ u v := site14 e p1 (by rw [ptr]; exact Framed.read e b.frame _ _ (.inr (.inl f.scope)))
  have p2 : At a v 60 := by
    refine ⟨?_,b.live,b.frame⟩
    change u.pc+4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have prev : reg v 9 = BitVec.ofNat 64 (previous a.input) := by
    change s.mem.read64 (reg u 10 + 120) = _
    rw [ptr,read_word _ _ f.fit,old]
  have limit : reg v 21 = BitVec.ofNat 64 a.input.maximum.val := c.maximum
  let w := opeb0902bf v
  have r2 : Runs a _ v w := site15 e p2
  have p3 : At a w 64 := by
    refine ⟨?_,b.live,b.frame⟩
    change v.pc+4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let z := op9a8982a9 w
  have r3 : Runs a _ w z := site16 e p3
  have p4 : At a z 68 := by
    refine ⟨?_,b.live,b.frame⟩
    change w.pc+4 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have dest : reg z 10 + 120 = location a.input := ptr
  have value : reg z 9 = chosen a.input := by
    change (if ConditionHolds .HI (Quic.RxLimits.ARM64.compare (reg v 21) (reg v 9)) then reg v 21 else reg v 9) = _
    simp only [Quic.RxLimits.ARM64.cmp_hi,limit,prev,decide_eq_true_eq]
    exact select_credit a.input
  let t := opf9003d49 z
  have r4 : Runs a _ z t := site17 e p4 (by rw [dest]; exact Framed.write e b.frame _ _ (.inr (.inl f.scope)))
  have store : t.mem = s.mem.write64 (location a.input) (chosen a.input) := by
    rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input) (chosen a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e b.frame (.inl f.scope) store
  obtain ⟨spill,same,code,offset⟩ := stored e h nz b.spill mem
  have path := ((((r0.append r1).append r2).append r3).append r4)
  refine ⟨t,?_,⟨frame,fun _ _ => rfl,spill,b.live,b.vector,b.thread,b.fpsr,b.reserved,b.sp⟩,
    ?_,c.status,same,code,offset⟩
  · simp only [observe,List.cons_append,List.nil_append,ptr,dest] at path
    exact path
  · change z.pc+4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl

end Quic.OnMaxStreamData.ARM64
