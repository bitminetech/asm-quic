import Proofs.QuicOnStopSendingX86Store


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 51, 7, []⟩,
   ⟨p.entry + 58, 6, []⟩,
   ⟨p.entry + 64, 2, []⟩]

def extraLog (p : Buffers) : List Event :=
  [⟨p.entry + 66, 4, []⟩]

def markLog (p : Buffers) (notified : Bool) :=
  resetLog p ++ (if notified then [] else extraLog p)

theorem mark (e : Loaded load a) (k : Guarded a s 51) :
    ∃ t, Runs a (markLog a.b (told a.input)) s t ∧
      Marked a t 70 ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have p16 := c.atPC (off := 51) pc
  let u17 := op4881ca000a0000 s
  have r16 := site16 e p16
  have p17 : At a u17 58 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := opf7c200400000 u17
  have r17 := site17 e p17
  have p18 : At a u18 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u17.rip + 6 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have r18 := site18 e p18
  have val : u17.regs.rdx = flags a.input ||| 2560 := by
    rw [← k.mask]; rfl
  have bit : Cc.ne.eval u18.flags = told a.input := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u17.regs.rdx &&& 16384)
      u17.undefBit.1 u17.flags) = _
    rw [test_ne _ _ _ _ (by decide),val]
    have zero : (flags a.input ||| 2560) &&& 16384#64 = 0#64 ↔ told a.input = false := test_told a.input
    generalize (flags a.input ||| 2560) &&& 16384#64 = x at zero ⊢
    generalize told a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  by_cases z : told a.input = true
  · let v := {u18 with rip := (buffers a).entry + 70}
    have eq : op7504 u18 = v := by
      unfold op7504 v
      rw [bit,if_pos z,p18.pc]
      have dst : (buffers a).entry + BitVec.ofNat 64 64 + 2 + 4 = a.b.entry + 70 := by
        rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
      simp only [dst,Cpu.setRipChecked,flags_pc e,if_true]
    have run := ((r16.append r17).append r18)
    rw [eq] at run
    refine ⟨v,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
      rfl,k.status,k.state,k.output,k.errorCode,k.ptr,?_⟩,rfl⟩
    · simp only [markLog,if_pos z,resetLog,extraLog,List.cons_append,List.nil_append]
      simp only [observe,p16.pc,p17.pc,p18.pc,List.cons_append,List.nil_append] at run
      exact run
    · unfold notify resetFlags
      change _ = if told a.input then _ else _
      rw [if_pos z,← val]
      rfl
  · let v := {u18 with rip := (buffers a).entry + 66}
    have eq : op7504 u18 = v := by
      unfold op7504 v
      rw [bit,if_neg z,p18.pc]
      rw [BitVec.add_assoc]; rfl
    have run := ((r16.append r17).append r18)
    rw [eq] at run
    have last := site19 e (s := v) ⟨rfl,c.live,c.frame⟩
    let w := op4883ca08 v
    have done := run.append last
    refine ⟨w,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
      ?_ ,k.status,k.state,k.output,k.errorCode,k.ptr,?_⟩,rfl⟩
    · simp only [markLog,if_neg z,resetLog,extraLog,List.cons_append,List.nil_append]
      simp only [observe,p16.pc,p17.pc,p18.pc,v,List.cons_append,List.nil_append] at done
      exact done
    · change (buffers a).entry + 66 + 4 = _
      rw [BitVec.add_assoc]; rfl
    · unfold notify resetFlags
      change _ = if told a.input then _ else _
      rw [if_neg z,← val]
      rfl

end Quic.OnStopSending.X86_64
