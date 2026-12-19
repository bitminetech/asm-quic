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

theorem doLoop (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a (.loop i z base v) (if i = z then .complete v else .test i z base v) := by
  intro s state
  have p27 : At a s 108 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v := state.regs
  have r27op := site27 e p27
  let u28 := opeb03003f s
  have p28 : At a u28 112 := by
    refine ⟨?_,by exact p27.live,by exact Framed.extend (t := u28) p27.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have r28op := site28 e p28
  have run := r27op.append (r28op)
  have bit : ConditionHolds .EQ u28.pstate = decide (i = z) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 1) (~~~(reg s 3)) true).2 = _
    rw [eqCompare,(show reg s 1 = BitVec.ofNat 64 (i) from r1),(show reg s 3 = BitVec.ofNat 64 (z) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u28 with pc := (buffers a).entry + BitVec.ofNat 64 (if i = z then 456 else 116)}
  have eq : op54000ac0 u28 = t := by
    unfold op54000ac0 t
    rw [bit,p28.pc]
    by_cases b : i = z <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : i = z
  · rw [if_pos b]
    refine ⟨⟨?_,p28.live,p28.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,r8⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i = z then 456 else 116) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p28.live,p28.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if i = z then 456 else 116) = _
    rw [if_neg b]
    rfl

theorem doExactLen (e : Loaded load a) {base z v : Nat}
    (h0 : z ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a (.exactLen base z v) (if z = a.b.stop then .ready base z v else .trailing base z) := by
  intro s state
  have p22 : At a s 88 := state.pc
  have f := state.fixed
  obtain ⟨r4,r6,r8,r3⟩ : reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop := state.regs
  have r22op := site22 e p22
  let u23 := opeb0300df s
  have p23 : At a u23 92 := by
    refine ⟨?_,by exact p22.live,by exact Framed.extend (t := u23) p22.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have r23op := site23 e p23
  have run := r22op.append (r23op)
  have bit : ConditionHolds .EQ u23.pstate = decide (z = a.b.stop) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 6) (~~~(reg s 3)) true).2 = _
    rw [eqCompare,(show reg s 6 = BitVec.ofNat 64 (z) from r6),(show reg s 3 = BitVec.ofNat 64 (a.b.stop) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u23 with pc := (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 100 else 96)}
  have eq : op54000040 u23 = t := by
    unfold op54000040 t
    rw [bit,p23.pc]
    by_cases b : z = a.b.stop <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : z = a.b.stop
  · rw [if_pos b]
    refine ⟨⟨?_,p23.live,p23.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r4,r6,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 100 else 96) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p23.live,p23.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r4,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z = a.b.stop then 100 else 96) = _
    rw [if_neg b]
    rfl

theorem doTrailing (e : Loaded load a) {base z : Nat} :
    Follow a (.trailing base z) (.ready base z 1) := by
  intro s state
  have p24 : At a s 96 := state.pc
  have f := state.fixed
  obtain ⟨r4,r6⟩ : reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z := state.regs
  have r24op := site24 e p24
  let u25 := opd2800028 s
  have p25 : At a u25 100 := by
    refine ⟨?_,by exact p24.live,by exact Framed.extend (t := u25) p24.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have run := r24op
  refine ⟨u25,?_,p25,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r4,r6,rfl⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doBeginScan (e : Loaded load a) {i z base v k n : Nat} :
    Follow a (.beginScan i z base v k n) (.scan i z base v k n base) := by
  intro s state
  have p48 : At a s 192 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r48op := site48 e p48
  let u49 := opaa0403ea s
  have p49 : At a u49 196 := by
    refine ⟨?_,by exact p48.live,by exact Framed.extend (t := u49) p48.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have run := r48op
  refine ⟨u49,?_,p49,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6,r4⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doScan (e : Loaded load a) {i z base v k n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : i ≤ 131072) :
    Follow a (.scan i z base v k n p) (if p = i then .place i z base v k n else .prior i z base v k n p) := by
  intro s state
  have p49 : At a s 196 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6,r10⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p := state.regs
  have r49op := site49 e p49
  let u50 := opeb01015f s
  have p50 : At a u50 200 := by
    refine ⟨?_,by exact p49.live,by exact Framed.extend (t := u50) p49.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have r50op := site50 e p50
  have run := r49op.append (r50op)
  have bit : ConditionHolds .EQ u50.pstate = decide (p = i) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~(reg s 1)) true).2 = _
    rw [eqCompare,(show reg s 10 = BitVec.ofNat 64 (p) from r10),(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u50 with pc := (buffers a).entry + BitVec.ofNat 64 (if p = i then 268 else 204)}
  have eq : op54000220 u50 = t := by
    unfold op54000220 t
    rw [bit,p50.pc]
    by_cases b : p = i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : p = i
  · rw [if_pos b]
    refine ⟨⟨?_,p50.live,p50.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p = i then 268 else 204) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p50.live,p50.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6,r10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if p = i then 268 else 204) = _
    rw [if_neg b]
    rfl

theorem doPlace (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a (.place i z base v k n) (if v = 1 then .next z base v n else .typeOf i z base v k n) := by
  intro s state
  have p67 : At a s 268 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r67op := site67 e p67
  let u68 := opf100051f s
  have p68 : At a u68 272 := by
    refine ⟨?_,by exact p67.live,by exact Framed.extend (t := u68) p67.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have r68op := site68 e p68
  have run := r67op.append (r68op)
  have bit : ConditionHolds .EQ u68.pstate = decide (v = 1) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 8) (~~~(BitVec.ofNat 64 (1))) true).2 = _
    rw [eqCompare,(show reg s 8 = BitVec.ofNat 64 (v) from r8)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u68 with pc := (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 448 else 276)}
  have eq : op54000580 u68 = t := by
    unfold op54000580 t
    rw [bit,p68.pc]
    by_cases b : v = 1 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : v = 1
  · rw [if_pos b]
    refine ⟨⟨?_,p68.live,p68.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 448 else 276) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p68.live,p68.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if v = 1 then 448 else 276) = _
    rw [if_neg b]
    rfl

theorem doTypeOf (e : Loaded load a) {i z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a (.typeOf i z base v k n) (if k = 13 then .sig i z base n else .limit z base v k n) := by
  intro s state
  have p69 : At a s 276 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r69op := site69 e p69
  let u70 := opf10034bf s
  have p70 : At a u70 280 := by
    refine ⟨?_,by exact p69.live,by exact Framed.extend (t := u70) p69.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have r70op := site70 e p70
  have run := r69op.append (r70op)
  have bit : ConditionHolds .EQ u70.pstate = decide (k = 13) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 5) (~~~(BitVec.ofNat 64 (13))) true).2 = _
    rw [eqCompare,(show reg s 5 = BitVec.ofNat 64 (k) from r5)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u70 with pc := (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 324 else 284)}
  have eq : op54000160 u70 = t := by
    unfold op54000160 t
    rw [bit,p70.pc]
    by_cases b : k = 13 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : k = 13
  · rw [if_pos b]
    refine ⟨⟨?_,p70.live,p70.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 324 else 284) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p70.live,p70.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r5,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if k = 13 then 324 else 284) = _
    rw [if_neg b]
    rfl

theorem doLimit (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a (.limit z base v k n) (if 57 < k then .next z base v n else .mask z base v k n) := by
  intro s state
  have p71 : At a s 284 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r8,r5,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r71op := site71 e p71
  let u72 := opf100e4bf s
  have p72 : At a u72 288 := by
    refine ⟨?_,by exact p71.live,by exact Framed.extend (t := u72) p71.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have r72op := site72 e p72
  have run := r71op.append (r72op)
  have bit : ConditionHolds .HI u72.pstate = decide (57 < k) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 5) (~~~(BitVec.ofNat 64 (57))) true).2 = _
    rw [unsignedHi,(show reg s 5 = BitVec.ofNat 64 (k) from r5)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u72 with pc := (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 448 else 292)}
  have eq : op54000508 u72 = t := by
    unfold op54000508 t
    rw [bit,p72.pc]
    by_cases b : 57 < k <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append] using run
  by_cases b : 57 < k
  · rw [if_pos b]
    refine ⟨⟨?_,p72.live,p72.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 448 else 292) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p72.live,p72.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r5,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if 57 < k then 448 else 292) = _
    rw [if_neg b]
    rfl

theorem doMiss (e : Loaded load a) {z base n p : Nat} :
    Follow a (.miss z base n p) (.scheme z base n p) := by
  intro s state
  have p97 : At a s 388 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6,r10⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p := state.regs
  have r97op := site97 e p97
  let u98 := opd2802508 s
  have p98 : At a u98 392 := by
    refine ⟨?_,by exact p97.live,by exact Framed.extend (t := u98) p97.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p97.pc,BitVec.add_assoc]
    rfl
  have run := r97op
  refine ⟨u98,?_,p98,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6,r10,rfl⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doLast (e : Loaded load a) {z base n : Nat} :
    Follow a (.last z base n) (.next z base mismatch n) := by
  intro s state
  have p108 : At a s 432 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6,r8⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 8 = BitVec.ofNat 64 mismatch := state.regs
  have r108op := site108 e p108
  let u109 := op14000004 s
  have p109 : At a u109 448 := by
    refine ⟨?_,by exact p108.live,by exact Framed.extend (t := u109) p108.frame (MemoryFrame.refl _ _)⟩
    change s.pc+16 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have run := r108op
  refine ⟨u109,?_,p109,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doFound (e : Loaded load a) {z base n : Nat} :
    Follow a (.found z base n) (.next z base 0 n) := by
  intro s state
  have p109 : At a s 436 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r109op := site109 e p109
  let u110 := opd2800008 s
  have p110 : At a u110 440 := by
    refine ⟨?_,by exact p109.live,by exact Framed.extend (t := u110) p109.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p109.pc,BitVec.add_assoc]
    rfl
  have r110op := site110 e p110
  let u111 := op14000002 u110
  have p111 : At a u111 448 := by
    refine ⟨?_,by exact p110.live,by exact Framed.extend (t := u111) p110.frame (MemoryFrame.refl _ _)⟩
    change u110.pc+8 = _
    rw [p110.pc,BitVec.add_assoc]
    rfl
  have run := r109op.append (r110op)
  refine ⟨u111,?_,p111,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,rfl,r6⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doDuplicate (e : Loaded load a) {z base n : Nat} :
    Follow a (.duplicate z base n) (.next z base illegal n) := by
  intro s state
  have p111 : At a s 444 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n := state.regs
  have r111op := site111 e p111
  let u112 := opd28025e8 s
  have p112 : At a u112 448 := by
    refine ⟨?_,by exact p111.live,by exact Framed.extend (t := u112) p111.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p111.pc,BitVec.add_assoc]
    rfl
  have run := r111op
  refine ⟨u112,?_,p112,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,rfl,r6⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

theorem doReject (e : Loaded load a) :
    Follow a (.reject) (.publish malformed) := by
  intro s state
  have p116 : At a s 464 := state.pc
  have f := state.fixed
  have r116op := site116 e p116
  let u117 := opd2802648 s
  have p117 : At a u117 468 := by
    refine ⟨?_,by exact p116.live,by exact Framed.extend (t := u117) p116.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p116.pc,BitVec.add_assoc]
    rfl
  have run := r116op
  refine ⟨u117,?_,p117,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,rfl⟩
  simpa only [observe,events,List.cons_append,List.nil_append] using run

end Quic.OnCR.ARM64
