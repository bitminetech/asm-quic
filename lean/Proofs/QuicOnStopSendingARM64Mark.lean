import Proofs.QuicOnStopSendingARM64Store


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, []⟩]

def extraLog (p : Buffers) : List Event :=
  [⟨p.entry + 84, 4, []⟩]

def markLog (p : Buffers) (notified : Bool) :=
  resetLog p ++ (if notified then [] else extraLog p)

theorem mark (e : Loaded load a) (k : Guarded a s 68) :
    ∃ t, Runs a (markLog a.b (told a.input)) s t ∧
      Marked a t 88 ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have p17 := c.atPC (off := 68) pc
  let u18 := opd281400b s
  have r17 := site17 e p17
  have p18 : At a u18 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  let u19 := opaa0b0129 u18
  have r18 := site18 e p18
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change u18.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := opf272013f u19
  have r19 := site19 e p19
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have r20 := site20 e p20
  have val : reg u19 9 = flags a.input ||| 2560 := by
    rw [← k.mask]; rfl
  have bit : ConditionHolds .NE u20.pstate = told a.input := by
    change (!((reg u19 9 &&& 16384#64) == 0)) = _
    rw [val]
    have zero : (flags a.input ||| 2560) &&& 16384#64 = 0#64 ↔ told a.input = false := test_told a.input
    generalize (flags a.input ||| 2560) &&& 16384#64 = x at zero ⊢
    generalize told a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  by_cases z : told a.input = true
  · let v := {u20 with pc := (buffers a).entry + 88}
    have eq : op54000041 u20 = v := by
      unfold op54000041 v
      rw [bit,if_pos z,p20.pc]
      rw [BitVec.add_assoc]; rfl
    have run := (((r17.append r18).append r19).append r20)
    rw [eq] at run
    refine ⟨v,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
      rfl,k.status,k.state,k.output,k.errorCode,k.ptr,?_⟩,rfl⟩
    · simp only [markLog,if_pos z,resetLog,extraLog,List.cons_append,List.nil_append]
      exact run
    · unfold notify resetFlags
      change _ = if told a.input then _ else _
      rw [if_pos z,← val]
      rfl
  · let v := {u20 with pc := (buffers a).entry + 84}
    have eq : op54000041 u20 = v := by
      unfold op54000041 v
      rw [bit,if_neg z,p20.pc]
      rw [BitVec.add_assoc]; rfl
    have run := (((r17.append r18).append r19).append r20)
    rw [eq] at run
    have last := site21 e (s := v) ⟨rfl,c.live,c.frame⟩
    let w := opb27d0129 v
    have done := run.append last
    refine ⟨w,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
      ?_ ,k.status,k.state,k.output,k.errorCode,k.ptr,?_⟩,rfl⟩
    · simp only [markLog,if_neg z,resetLog,extraLog,List.cons_append,List.nil_append]
      exact done
    · change (buffers a).entry + 84 + 4 = _
      rw [BitVec.add_assoc]; rfl
    · unfold notify resetFlags
      change _ = if told a.input then _ else _
      rw [if_neg z,← val]
      rfl

end Quic.OnStopSending.ARM64
