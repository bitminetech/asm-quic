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

theorem doSize (e : Loaded load a) {c v : Nat}
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : c ≤ 131072) :
    Follow a (.size c v) (if a.b.stop < a.b.first+1+c+2 then .reject else .length (a.b.first+1+c) (a.b.first+1+c+2) v) := by
  intro s state
  have p9 : At a s 36 := state.pc
  have f := state.fixed
  obtain ⟨r7,r8,r3,r1⟩ : reg s 7 = BitVec.ofNat 64 c ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first := state.regs
  have r9op := site9 e p9
  let u10 := op8b070021 s
  have p10 : At a u10 40 := by
    refine ⟨?_,by exact p9.live,by exact Framed.extend (t := u10) p9.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have word9 : reg u10 1 = BitVec.ofNat 64 (a.b.first+c) := by
    change reg s 1 + reg s 7 = _
    rw [(show reg s 1 = BitVec.ofNat 64 (a.b.first) from r1),(show reg s 7 = BitVec.ofNat 64 (c) from r7)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r10op := site10 e p10
  let u11 := op91000421 u10
  have p11 : At a u11 44 := by
    refine ⟨?_,by exact p10.live,by exact Framed.extend (t := u11) p10.frame (MemoryFrame.refl _ _)⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have word10 : reg u11 1 = BitVec.ofNat 64 (a.b.first+1+c) := by
    change reg u10 1 + BitVec.ofNat 64 (1) = _
    rw [(show reg u10 1 = BitVec.ofNat 64 (a.b.first+c) from word9)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r11op := site11 e p11
  let u12 := op91000824 u11
  have p12 : At a u12 48 := by
    refine ⟨?_,by exact p11.live,by exact Framed.extend (t := u12) p11.frame (MemoryFrame.refl _ _)⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have word11 : reg u12 4 = BitVec.ofNat 64 (a.b.first+1+c+2) := by
    change reg u11 1 + BitVec.ofNat 64 (2) = _
    rw [(show reg u11 1 = BitVec.ofNat 64 (a.b.first+1+c) from word10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r12op := site12 e p12
  let u13 := opeb03009f u12
  have p13 : At a u13 52 := by
    refine ⟨?_,by exact p12.live,by exact Framed.extend (t := u13) p12.frame (MemoryFrame.refl _ _)⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have r13op := site13 e p13
  have run := r9op.append (r10op.append (r11op.append (r12op.append (r13op))))
  have bit : ConditionHolds .HI u13.pstate = decide (a.b.stop < a.b.first+1+c+2) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u12 4) (~~~(reg u12 3)) true).2 = _
    rw [unsignedHi,(show reg u12 4 = BitVec.ofNat 64 (a.b.first+1+c+2) from word11),(show reg u12 3 = BitVec.ofNat 64 (a.b.stop) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u13 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 464 else 56)}
  have eq : op54000ce8 u13 = t := by
    unfold op54000ce8 t
    rw [bit,p13.pc]
    by_cases b : a.b.stop < a.b.first+1+c+2 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : a.b.stop < a.b.first+1+c+2
  · rw [if_pos b]
    refine ⟨⟨?_,p13.live,p13.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 464 else 56) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p13.live,p13.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨word10,word11,r8,r3⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < a.b.first+1+c+2 then 464 else 56) = _
    rw [if_neg b]
    rfl

theorem doTest (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a (.test i z base v) (if z < i+4 then .reject else .field i z base v) := by
  intro s state
  have p29 : At a s 116 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v := state.regs
  have r29op := site29 e p29
  let u30 := op91001026 s
  have p30 : At a u30 120 := by
    refine ⟨?_,by exact p29.live,by exact Framed.extend (t := u30) p29.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have word29 : reg u30 6 = BitVec.ofNat 64 (i+4) := by
    change reg s 1 + BitVec.ofNat 64 (4) = _
    rw [(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r30op := site30 e p30
  let u31 := opeb0300df u30
  have p31 : At a u31 124 := by
    refine ⟨?_,by exact p30.live,by exact Framed.extend (t := u31) p30.frame (MemoryFrame.refl _ _)⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have r31op := site31 e p31
  have run := r29op.append (r30op.append (r31op))
  have bit : ConditionHolds .HI u31.pstate = decide (z < i+4) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u30 6) (~~~(reg u30 3)) true).2 = _
    rw [unsignedHi,(show reg u30 6 = BitVec.ofNat 64 (i+4) from word29),(show reg u30 3 = BitVec.ofNat 64 (z) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u31 with pc := (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 464 else 128)}
  have eq : op54000aa8 u31 = t := by
    unfold op54000aa8 t
    rw [bit,p31.pc]
    by_cases b : z < i+4 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : z < i+4
  · rw [if_pos b]
    refine ⟨⟨?_,p31.live,p31.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 464 else 128) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p31.live,p31.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,word29⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4 then 464 else 128) = _
    rw [if_neg b]
    rfl

theorem doSig (e : Loaded load a) {i z base n : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a (.sig i z base n) (if n < i+8 then .next z base malformed n else .sigLen i z base n) := by
  intro s state
  have p81 : At a s 324 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r81op := site81 e p81
  let u82 := opd2802648 s
  have p82 : At a u82 328 := by
    refine ⟨?_,by exact p81.live,by exact Framed.extend (t := u82) p81.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have r82op := site82 e p82
  let u83 := op9100202a u82
  have p83 : At a u83 332 := by
    refine ⟨?_,by exact p82.live,by exact Framed.extend (t := u83) p82.frame (MemoryFrame.refl _ _)⟩
    change u82.pc + 4 = _
    rw [p82.pc,BitVec.add_assoc]
    rfl
  have word82 : reg u83 10 = BitVec.ofNat 64 (i+8) := by
    change reg u82 1 + BitVec.ofNat 64 (8) = _
    rw [(show reg u82 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r83op := site83 e p83
  let u84 := opeb06015f u83
  have p84 : At a u84 336 := by
    refine ⟨?_,by exact p83.live,by exact Framed.extend (t := u84) p83.frame (MemoryFrame.refl _ _)⟩
    change u83.pc + 4 = _
    rw [p83.pc,BitVec.add_assoc]
    rfl
  have r84op := site84 e p84
  have run := r81op.append (r82op.append (r83op.append (r84op)))
  have bit : ConditionHolds .HI u84.pstate = decide (n < i+8) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u83 10) (~~~(reg u83 6)) true).2 = _
    rw [unsignedHi,(show reg u83 10 = BitVec.ofNat 64 (i+8) from word82),(show reg u83 6 = BitVec.ofNat 64 (n) from r6)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u84 with pc := (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 448 else 340)}
  have eq : op54000388 u84 = t := by
    unfold op54000388 t
    rw [bit,p84.pc]
    by_cases b : n < i+8 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : n < i+8
  · rw [if_pos b]
    refine ⟨⟨?_,p84.live,p84.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,rfl,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 448 else 340) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p84.live,p84.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r6,rfl⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if n < i+8 then 448 else 340) = _
    rw [if_neg b]
    rfl

theorem doSigCheck (e : Loaded load a) {i z base n h : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072)
    (h2 : h ≤ 131072) :
    Follow a (.sigCheck i z base n h) (if i+6+h ≠ n then .next z base malformed n else .miss z base n (i+6)) := by
  intro s state
  have p93 : At a s 372 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r6,r7,r8⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 7 = BitVec.ofNat 64 h ∧
    reg s 8 = BitVec.ofNat 64 malformed := state.regs
  have r93op := site93 e p93
  let u94 := op9100182a s
  have p94 : At a u94 376 := by
    refine ⟨?_,by exact p93.live,by exact Framed.extend (t := u94) p93.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  have word93 : reg u94 10 = BitVec.ofNat 64 (i+6) := by
    change reg s 1 + BitVec.ofNat 64 (6) = _
    rw [(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r94op := site94 e p94
  let u95 := op8b0a00e7 u94
  have p95 : At a u95 380 := by
    refine ⟨?_,by exact p94.live,by exact Framed.extend (t := u95) p94.frame (MemoryFrame.refl _ _)⟩
    change u94.pc + 4 = _
    rw [p94.pc,BitVec.add_assoc]
    rfl
  have word94 : reg u95 7 = BitVec.ofNat 64 (i+6+h) := by
    change reg u94 7 + reg u94 10 = _
    rw [(show reg u94 7 = BitVec.ofNat 64 (h) from r7),(show reg u94 10 = BitVec.ofNat 64 (i+6) from word93)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r95op := site95 e p95
  let u96 := opeb0600ff u95
  have p96 : At a u96 384 := by
    refine ⟨?_,by exact p95.live,by exact Framed.extend (t := u96) p95.frame (MemoryFrame.refl _ _)⟩
    change u95.pc + 4 = _
    rw [p95.pc,BitVec.add_assoc]
    rfl
  have r96op := site96 e p96
  have run := r93op.append (r94op.append (r95op.append (r96op)))
  have bit : ConditionHolds .NE u96.pstate = decide (i+6+h ≠ n) := by
    change ConditionHolds .NE (AddWithCarry64 (reg u95 7) (~~~(reg u95 6)) true).2 = _
    rw [different,(show reg u95 7 = BitVec.ofNat 64 (i+6+h) from word94),(show reg u95 6 = BitVec.ofNat 64 (n) from r6)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u96 with pc := (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 448 else 388)}
  have eq : op54000201 u96 = t := by
    unfold op54000201 t
    rw [bit,p96.pc]
    by_cases b : i+6+h ≠ n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : i+6+h ≠ n
  · rw [if_pos b]
    refine ⟨⟨?_,p96.live,p96.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 448 else 388) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p96.live,p96.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6,word93⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i+6+h ≠ n then 448 else 388) = _
    rw [if_neg b]
    rfl

theorem doMore (e : Loaded load a) {z base n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a (.more z base n p) (if p+2 ≠ n then .scheme z base n (p+2) else .last z base n) := by
  intro s state
  have p105 : At a s 420 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6,r10,r8⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p ∧
    reg s 8 = BitVec.ofNat 64 mismatch := state.regs
  have r105op := site105 e p105
  let u106 := op9100094a s
  have p106 : At a u106 424 := by
    refine ⟨?_,by exact p105.live,by exact Framed.extend (t := u106) p105.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  have word105 : reg u106 10 = BitVec.ofNat 64 (p+2) := by
    change reg s 10 + BitVec.ofNat 64 (2) = _
    rw [(show reg s 10 = BitVec.ofNat 64 (p) from r10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r106op := site106 e p106
  let u107 := opeb06015f u106
  have p107 : At a u107 428 := by
    refine ⟨?_,by exact p106.live,by exact Framed.extend (t := u107) p106.frame (MemoryFrame.refl _ _)⟩
    change u106.pc + 4 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  have r107op := site107 e p107
  have run := r105op.append (r106op.append (r107op))
  have bit : ConditionHolds .NE u107.pstate = decide (p+2 ≠ n) := by
    change ConditionHolds .NE (AddWithCarry64 (reg u106 10) (~~~(reg u106 6)) true).2 = _
    rw [different,(show reg u106 10 = BitVec.ofNat 64 (p+2) from word105),(show reg u106 6 = BitVec.ofNat 64 (n) from r6)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u107 with pc := (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 392 else 432)}
  have eq : op54fffee1 u107 = t := by
    unfold op54fffee1 t
    rw [bit,p107.pc]
    by_cases b : p+2 ≠ n <;> simp [b,BitVec.add_assoc,BitVec.sub_eq_add_neg]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : p+2 ≠ n
  · rw [if_pos b]
    refine ⟨⟨?_,p107.live,p107.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6,word105,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 392 else 432) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p107.live,p107.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p+2 ≠ n then 392 else 432) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
