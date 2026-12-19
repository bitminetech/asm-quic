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

set_option linter.unusedVariables false

theorem doStart (e : Loaded load a)
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a (.start) (if a.b.stop ≤ a.b.first then .reject else .context) := by
  intro s state
  have p2 : At a s 8 := state.pc
  have f := state.fixed
  obtain ⟨r3,r1⟩ : reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first := state.regs
  have r2op := site2 e p2
  let u3 := opeb03003f s
  have p3 : At a u3 12 := by
    refine ⟨?_,by exact p2.live,by exact Framed.extend (t := u3) p2.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  have r3op := site3 e p3
  have run := r2op.append (r3op)
  have bit : ConditionHolds .CS u3.pstate = decide (a.b.stop ≤ a.b.first) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 1) (~~~(reg s 3)) true).2 = _
    rw [unsignedGE,(show reg s 1 = BitVec.ofNat 64 (a.b.first) from r1),(show reg s 3 = BitVec.ofNat 64 (a.b.stop) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u3 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 464 else 16)}
  have eq : op54000e22 u3 = t := by
    unfold op54000e22 t
    rw [bit,p3.pc]
    by_cases b : a.b.stop ≤ a.b.first <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : a.b.stop ≤ a.b.first
  · rw [if_pos b]
    refine ⟨⟨?_,p3.live,p3.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 464 else 16) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p3.live,p3.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r1⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop ≤ a.b.first then 464 else 16) = _
    rw [if_neg b]
    rfl

theorem doBadContext (e : Loaded load a) {c : Nat} :
    Follow a (.badContext c) (.size c illegal) := by
  intro s state
  have p8 : At a s 32 := state.pc
  have f := state.fixed
  obtain ⟨r7,r3,r1⟩ : reg s 7 = BitVec.ofNat 64 c ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first := state.regs
  have r8op := site8 e p8
  let u9 := opd28025e8 s
  have p9 : At a u9 36 := by
    refine ⟨?_,by exact p8.live,by exact Framed.extend (t := u9) p8.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  have run := r8op
  refine ⟨u9,?_,p9,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r7,rfl,r3,r1⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doReady (e : Loaded load a) {base z v : Nat} :
    Follow a (.ready base z v) (.loop base z base v) := by
  intro s state
  have p25 : At a s 100 := state.pc
  have f := state.fixed
  obtain ⟨r4,r6,r8⟩ : reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z ∧
    reg s 8 = BitVec.ofNat 64 v := state.regs
  have r25op := site25 e p25
  let u26 := opaa0603e3 s
  have p26 : At a u26 104 := by
    refine ⟨?_,by exact p25.live,by exact Framed.extend (t := u26) p25.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have r26op := site26 e p26
  let u27 := opaa0403e1 u26
  have p27 : At a u27 108 := by
    refine ⟨?_,by exact p26.live,by exact Framed.extend (t := u27) p26.frame (MemoryFrame.refl _ _)⟩
    change u26.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  have run := r25op.append (r26op)
  refine ⟨u27,?_,p27,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r4,r6,r4,r8⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doKeep (e : Loaded load a) {z base v n : Nat} :
    Follow a (.keep z base v n) (.next z base v n) := by
  intro s state
  have p80 : At a s 320 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r8,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r80op := site80 e p80
  let u81 := op14000020 s
  have p81 : At a u81 448 := by
    refine ⟨?_,by exact p80.live,by exact Framed.extend (t := u81) p80.frame (MemoryFrame.refl _ _)⟩
    change s.pc+128 = _
    rw [p80.pc,BitVec.add_assoc]
    rfl
  have run := r80op
  refine ⟨u81,?_,p81,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doNext (e : Loaded load a) {z base v n : Nat} :
    Follow a (.next z base v n) (.loop n z base v) := by
  intro s state
  have p112 : At a s 448 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r8,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r112op := site112 e p112
  let u113 := opaa0603e1 s
  have p113 : At a u113 452 := by
    refine ⟨?_,by exact p112.live,by exact Framed.extend (t := u113) p112.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p112.pc,BitVec.add_assoc]
    rfl
  have r113op := site113 e p113
  let u114 := op17ffffaa u113
  have p114 : At a u114 108 := by
    refine ⟨?_,by exact p113.live,by exact Framed.extend (t := u114) p113.frame (MemoryFrame.refl _ _)⟩
    change u113.pc-344 = _
    rw [p113.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have run := r112op.append (r113op)
  refine ⟨u114,?_,p114,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r6,r3,r4,r8⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doComplete (e : Loaded load a) {v : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.complete v) (if v ≠ 1 then .publish v else .reject) := by
  intro s state
  have p114 : At a s 456 := state.pc
  have f := state.fixed
  have r8 : reg s 8 = BitVec.ofNat 64 v := state.regs
  have r114op := site114 e p114
  let u115 := opf100051f s
  have p115 : At a u115 460 := by
    refine ⟨?_,by exact p114.live,by exact Framed.extend (t := u115) p114.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p114.pc,BitVec.add_assoc]
    rfl
  have r115op := site115 e p115
  have run := r114op.append (r115op)
  have bit : ConditionHolds .NE u115.pstate = decide (v ≠ 1) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 8) (~~~(BitVec.ofNat 64 (1))) true).2 = _
    rw [different,(show reg s 8 = BitVec.ofNat 64 (v) from r8)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u115 with pc := (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 468 else 464)}
  have eq : op54000041 u115 = t := by
    unfold op54000041 t
    rw [bit,p115.pc]
    by_cases b : v ≠ 1 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : v ≠ 1
  · rw [if_pos b]
    refine ⟨⟨?_,p115.live,p115.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,r8⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 468 else 464) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p115.live,p115.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v ≠ 1 then 468 else 464) = _
    rw [if_neg b]
    rfl

theorem doSkip (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.skip i z base v k n) (if v = illegal then .next z base v n else .beginScan i z base v k n) := by
  intro s state
  have p46 : At a s 184 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r46op := site46 e p46
  let u47 := opf104bd1f s
  have p47 : At a u47 188 := by
    refine ⟨?_,by exact p46.live,by exact Framed.extend (t := u47) p46.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have r47op := site47 e p47
  have run := r46op.append (r47op)
  have alert : illegal = 303 := rfl
  have bit : ConditionHolds .EQ u47.pstate = decide (v = illegal) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 8) (~~~(BitVec.ofNat 64 (303))) true).2 = _
    rw [eqCompare,(show reg s 8 = BitVec.ofNat 64 (v) from r8)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega),alert]
  let t := {u47 with pc := (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 448 else 192)}
  have eq : op54000820 u47 = t := by
    unfold op54000820 t
    rw [bit,p47.pc]
    by_cases b : v = illegal <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : v = illegal
  · rw [if_pos b]
    refine ⟨⟨?_,p47.live,p47.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 448 else 192) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p47.live,p47.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = illegal then 448 else 192) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
