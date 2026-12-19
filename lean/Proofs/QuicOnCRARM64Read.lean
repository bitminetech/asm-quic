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

theorem doContext (e : Loaded load a) {other : Bytes} {c : Nat}
    (h0 : one a.b.stop (wire a) other a.b.first c) :
    Follow a (.context) (if c = 0 then .size c missing else .badContext c) := by
  intro s state
  have p4 : At a s 16 := state.pc
  have f := state.fixed
  obtain ⟨r3,r1⟩ : reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first := state.regs
  have boundc := h0.1
  have readc := h0.2.1
  have smallc := octet_small (wire a) a.b.first
  rw [readc] at smallc
  have ok4 : a.b.first < a.b.stop := by omega
  have src4 : reg s 0 = a.b.packet := f.src
  have adr4 : reg s 0 + reg s 1 = ptr a.b (a.b.first) := by
    rw [src4,(show reg s 1 = BitVec.ofNat 64 (a.b.first) from r1)]
    rfl
  have r4op := site4 e p4 (by rw [adr4]; exact allow e p4.frame ok4)
  let u5 := op38616807 s
  have p5 : At a u5 20 := by
    refine ⟨?_,by exact p4.live,by exact Framed.extend (t := u5) p4.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have word4 : reg u5 7 = ((wire a (a.b.first)).toBitVec.zeroExtend 64) := by
    change (s.mem.read8 (reg s 0 + reg s 1)).zeroExtend 64 = _
    rw [adr4,getByte e p4.frame ok4]
  rw [widen,readc] at word4
  have r5op := site5 e p5
  let u6 := opd2802da8 u5
  have p6 : At a u6 24 := by
    refine ⟨?_,by exact p5.live,by exact Framed.extend (t := u6) p5.frame (MemoryFrame.refl _ _)⟩
    change u5.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  have r6op := site6 e p6
  let u7 := opf10000ff u6
  have p7 : At a u7 28 := by
    refine ⟨?_,by exact p6.live,by exact Framed.extend (t := u7) p6.frame (MemoryFrame.refl _ _)⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have r7op := site7 e p7
  have run := r4op.append (r5op.append (r6op.append (r7op)))
  have bit : ConditionHolds .EQ u7.pstate = decide (c = 0) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg u6 7) (~~~(BitVec.ofNat 64 (0))) true).2 = _
    rw [eqCompare,(show reg u6 7 = BitVec.ofNat 64 (c) from word4)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u7 with pc := (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 36 else 32)}
  have eq : op54000040 u7 = t := by
    unfold op54000040 t
    rw [bit,p7.pc]
    by_cases b : c = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr4] using run
  by_cases b : c = 0
  · rw [if_pos b]
    refine ⟨⟨?_,p7.live,p7.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨word4,rfl,r3,r1⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 36 else 32) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p7.live,p7.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨word4,r3,r1⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if c = 0 then 36 else 32) = _
    rw [if_neg b]
    rfl

theorem doLength (e : Loaded load a) {other : Bytes} {i base v h : Nat}
    (h0 : base ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : two a.b.stop (wire a) other i h) :
    Follow a (.length i base v) (if a.b.stop < base+h then .reject else .exactLen base (base+h) v) := by
  intro s state
  have p14 : At a s 56 := state.pc
  have f := state.fixed
  obtain ⟨r1,r4,r8,r3⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop := state.regs
  have boundh := h2.1
  have readh := h2.2.1
  have smallh := pair_small (wire a) i
  rw [readh] at smallh
  have ok14 : i < a.b.stop := by omega
  have src14 : reg s 0 = a.b.packet := f.src
  have adr14 : reg s 0 + reg s 1 = ptr a.b (i) := by
    rw [src14,(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    rfl
  have r14op := site14 e p14 (by rw [adr14]; exact allow e p14.frame ok14)
  let u15 := op38616806 s
  have p15 : At a u15 60 := by
    refine ⟨?_,by exact p14.live,by exact Framed.extend (t := u15) p14.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have word14 : reg u15 6 = ((wire a (i)).toBitVec.zeroExtend 64) := by
    change (s.mem.read8 (reg s 0 + reg s 1)).zeroExtend 64 = _
    rw [adr14,getByte e p14.frame ok14]
  have r15op := site15 e p15
  let u16 := opd378dcc6 u15
  have p16 : At a u16 64 := by
    refine ⟨?_,by exact p15.live,by exact Framed.extend (t := u16) p15.frame (MemoryFrame.refl _ _)⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have word15 : reg u16 6 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u15 6 <<< 8 = _
    rw [word14]
  have r16op := site16 e p16
  let u17 := op9100042b u16
  have p17 : At a u17 68 := by
    refine ⟨?_,by exact p16.live,by exact Framed.extend (t := u17) p16.frame (MemoryFrame.refl _ _)⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  have word16 : reg u17 11 = BitVec.ofNat 64 (i+1) := by
    change reg u16 1 + BitVec.ofNat 64 (1) = _
    rw [(show reg u16 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok17 : i+1 < a.b.stop := by omega
  have src17 : reg u17 0 = a.b.packet := f.src
  have adr17 : reg u17 0 + reg u17 11 = ptr a.b (i+1) := by
    rw [src17,(show reg u17 11 = BitVec.ofNat 64 (i+1) from word16)]
    rfl
  have r17op := site17 e p17 (by rw [adr17]; exact allow e p17.frame ok17)
  let u18 := op386b6809 u17
  have p18 : At a u18 72 := by
    refine ⟨?_,by exact p17.live,by exact Framed.extend (t := u18) p17.frame (MemoryFrame.refl _ _)⟩
    change u17.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have word17 : reg u18 9 = ((wire a (i+1)).toBitVec.zeroExtend 64) := by
    change (u17.mem.read8 (reg u17 0 + reg u17 11)).zeroExtend 64 = _
    rw [adr17,getByte e p17.frame ok17]
  have r18op := site18 e p18
  let u19 := op8b0900c6 u18
  have p19 : At a u19 76 := by
    refine ⟨?_,by exact p18.live,by exact Framed.extend (t := u19) p18.frame (MemoryFrame.refl _ _)⟩
    change u18.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  have word18 : reg u19 6 = BitVec.ofNat 64 (h) := by
    change reg u18 6 + reg u18 9 = _
    rw [(show reg u18 6 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 from word15),word17]
    exact (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readh)
  have r19op := site19 e p19
  let u20 := op8b0400c6 u19
  have p20 : At a u20 80 := by
    refine ⟨?_,by exact p19.live,by exact Framed.extend (t := u20) p19.frame (MemoryFrame.refl _ _)⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have word19 : reg u20 6 = BitVec.ofNat 64 (base+h) := by
    change reg u19 6 + reg u19 4 = _
    rw [(show reg u19 6 = BitVec.ofNat 64 (h) from word18),(show reg u19 4 = BitVec.ofNat 64 (base) from r4)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r20op := site20 e p20
  let u21 := opeb0300df u20
  have p21 : At a u21 84 := by
    refine ⟨?_,by exact p20.live,by exact Framed.extend (t := u21) p20.frame (MemoryFrame.refl _ _)⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  have r21op := site21 e p21
  have run := r14op.append (r15op.append (r16op.append (r17op.append (r18op.append (r19op.append (r20op.append (r21op)))))))
  have bit : ConditionHolds .HI u21.pstate = decide (a.b.stop < base+h) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u20 6) (~~~(reg u20 3)) true).2 = _
    rw [unsignedHi,(show reg u20 6 = BitVec.ofNat 64 (base+h) from word19),(show reg u20 3 = BitVec.ofNat 64 (a.b.stop) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u21 with pc := (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 464 else 88)}
  have eq : op54000be8 u21 = t := by
    unfold op54000be8 t
    rw [bit,p21.pc]
    by_cases b : a.b.stop < base+h <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr14,adr17] using run
  by_cases b : a.b.stop < base+h
  · rw [if_pos b]
    refine ⟨⟨?_,p21.live,p21.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 464 else 88) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p21.live,p21.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r4,word19,r8,r3⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if a.b.stop < base+h then 464 else 88) = _
    rw [if_neg b]
    rfl

theorem doPrior (e : Loaded load a) {other : Bytes} {i z base v k n p u : Nat}
    (h0 : k ≤ 131072)
    (h1 : two a.b.stop (wire a) other p u) :
    Follow a (.prior i z base v k n p) (if u = k then .duplicate z base n else .past i z base v k n p) := by
  intro s state
  have p51 : At a s 204 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6,r10⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p := state.regs
  have boundu := h1.1
  have readu := h1.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  have ok51 : p < a.b.stop := by omega
  have src51 : reg s 0 = a.b.packet := f.src
  have adr51 : reg s 0 + reg s 10 = ptr a.b (p) := by
    rw [src51,(show reg s 10 = BitVec.ofNat 64 (p) from r10)]
    rfl
  have r51op := site51 e p51 (by rw [adr51]; exact allow e p51.frame ok51)
  let u52 := op386a6807 s
  have p52 : At a u52 208 := by
    refine ⟨?_,by exact p51.live,by exact Framed.extend (t := u52) p51.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  have word51 : reg u52 7 = ((wire a (p)).toBitVec.zeroExtend 64) := by
    change (s.mem.read8 (reg s 0 + reg s 10)).zeroExtend 64 = _
    rw [adr51,getByte e p51.frame ok51]
  have r52op := site52 e p52
  let u53 := opd378dce7 u52
  have p53 : At a u53 212 := by
    refine ⟨?_,by exact p52.live,by exact Framed.extend (t := u53) p52.frame (MemoryFrame.refl _ _)⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have word52 : reg u53 7 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u52 7 <<< 8 = _
    rw [word51]
  have r53op := site53 e p53
  let u54 := op9100054b u53
  have p54 : At a u54 216 := by
    refine ⟨?_,by exact p53.live,by exact Framed.extend (t := u54) p53.frame (MemoryFrame.refl _ _)⟩
    change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have word53 : reg u54 11 = BitVec.ofNat 64 (p+1) := by
    change reg u53 10 + BitVec.ofNat 64 (1) = _
    rw [(show reg u53 10 = BitVec.ofNat 64 (p) from r10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok54 : p+1 < a.b.stop := by omega
  have src54 : reg u54 0 = a.b.packet := f.src
  have adr54 : reg u54 0 + reg u54 11 = ptr a.b (p+1) := by
    rw [src54,(show reg u54 11 = BitVec.ofNat 64 (p+1) from word53)]
    rfl
  have r54op := site54 e p54 (by rw [adr54]; exact allow e p54.frame ok54)
  let u55 := op386b6809 u54
  have p55 : At a u55 220 := by
    refine ⟨?_,by exact p54.live,by exact Framed.extend (t := u55) p54.frame (MemoryFrame.refl _ _)⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  have word54 : reg u55 9 = ((wire a (p+1)).toBitVec.zeroExtend 64) := by
    change (u54.mem.read8 (reg u54 0 + reg u54 11)).zeroExtend 64 = _
    rw [adr54,getByte e p54.frame ok54]
  have r55op := site55 e p55
  let u56 := op8b0900e7 u55
  have p56 : At a u56 224 := by
    refine ⟨?_,by exact p55.live,by exact Framed.extend (t := u56) p55.frame (MemoryFrame.refl _ _)⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have word55 : reg u56 7 = BitVec.ofNat 64 (u) := by
    change reg u55 7 + reg u55 9 = _
    rw [(show reg u55 7 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 from word52),word54]
    exact (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  have r56op := site56 e p56
  let u57 := opeb0500ff u56
  have p57 : At a u57 228 := by
    refine ⟨?_,by exact p56.live,by exact Framed.extend (t := u57) p56.frame (MemoryFrame.refl _ _)⟩
    change u56.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have r57op := site57 e p57
  have run := r51op.append (r52op.append (r53op.append (r54op.append (r55op.append (r56op.append (r57op))))))
  have bit : ConditionHolds .EQ u57.pstate = decide (u = k) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg u56 7) (~~~(reg u56 5)) true).2 = _
    rw [eqCompare,(show reg u56 7 = BitVec.ofNat 64 (u) from word55),(show reg u56 5 = BitVec.ofNat 64 (k) from r5)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u57 with pc := (buffers a).entry + BitVec.ofNat 64 (if u = k then 444 else 232)}
  have eq : op540006c0 u57 = t := by
    unfold op540006c0 t
    rw [bit,p57.pc]
    by_cases b : u = k <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr51,adr54] using run
  by_cases b : u = k
  · rw [if_pos b]
    refine ⟨⟨?_,p57.live,p57.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = k then 444 else 232) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p57.live,p57.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6,r10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = k then 444 else 232) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
