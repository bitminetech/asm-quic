import Proofs.QuicOnCRARM64Events
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.DerTime.ARM64 (different unsignedGE unsignedHi)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem doMask (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 57) :
    Follow a (.mask z base v k n) (if forbidden k = true then .duplicate z base n else .keep z base v n) := by
  intro s state
  have p73 : At a s 292 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r8,r5,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r73op := site73 e p73
  let u74 := opd2988067 s
  have p74 : At a u74 296 := by
    refine ⟨?_,by exact p73.live,by exact Framed.extend (t := u74) p73.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p73.pc,BitVec.add_assoc]
    rfl
  have r74op := site74 e p74
  let u75 := opf2a00727 u74
  have p75 : At a u75 300 := by
    refine ⟨?_,by exact p74.live,by exact Framed.extend (t := u75) p74.frame (MemoryFrame.refl _ _)⟩
    change u74.pc + 4 = _
    rw [p74.pc,BitVec.add_assoc]
    rfl
  have r75op := site75 e p75
  let u76 := opf2c7c007 u75
  have p76 : At a u76 304 := by
    refine ⟨?_,by exact p75.live,by exact Framed.extend (t := u76) p75.frame (MemoryFrame.refl _ _)⟩
    change u75.pc + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have r76op := site76 e p76
  let u77 := opf2e04147 u76
  have p77 : At a u77 308 := by
    refine ⟨?_,by exact p76.live,by exact Framed.extend (t := u77) p76.frame (MemoryFrame.refl _ _)⟩
    change u76.pc + 4 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have r77op := site77 e p77
  let u78 := op9ac524e7 u77
  have p78 : At a u78 312 := by
    refine ⟨?_,by exact p77.live,by exact Framed.extend (t := u78) p77.frame (MemoryFrame.refl _ _)⟩
    change u77.pc + 4 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have maskWord : reg u78 7 = 0x20a3e000039c403#64 >>> k := by
    have bits : reg u77 7 = 0x20a3e000039c403#64 := by
      change ((((((50179#64 &&& ~~~(65535#64 <<< 16)) ||| (57#64 <<< 16)) &&& ~~~(65535#64 <<< 32)) ||| (15872#64 <<< 32)) &&& ~~~(65535#64 <<< 48)) ||| (522#64 <<< 48)) = _
      decide +kernel
    change reg u77 7 >>> ((reg s 5).toNat % 64) = _
    rw [bits,r5,value (by omega),Nat.mod_eq_of_lt (by omega)]
  have r78op := site78 e p78
  let u79 := opf24000ff u78
  have p79 : At a u79 316 := by
    refine ⟨?_,by exact p78.live,by exact Framed.extend (t := u79) p78.frame (MemoryFrame.refl _ _)⟩
    change u78.pc + 4 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have r79op := site79 e p79
  have run := r73op.append (r74op.append (r75op.append (r76op.append (r77op.append (r78op.append (r79op))))))
  have bit : ConditionHolds .NE u79.pstate = decide (forbidden k = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change (!(((reg u78 7) &&& 1#64) == 0)) = true ↔ _
    simp only [Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,maskWord]
    exact maskBit h0
  let t := {u79 with pc := (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 444 else 320)}
  have eq : op54000401 u79 = t := by
    unfold op54000401 t
    rw [bit,p79.pc]
    by_cases b : forbidden k = true <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : forbidden k = true
  · rw [if_pos b]
    refine ⟨⟨?_,p79.live,p79.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 444 else 320) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p79.live,p79.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 444 else 320) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
