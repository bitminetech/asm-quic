import Proofs.QuicOnCRARM64Events
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 10500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.DerTime.ARM64 (different unsignedGE unsignedHi)

set_option linter.unusedVariables false

theorem doPast (e : Loaded load a) {other : Bytes} {i z base v k n p d : Nat}
    (h0 : two a.b.stop (wire a) other (p+2) d) :
    Follow a (.past i z base v k n p) (.scan i z base v k n (p+4+d)) := by
  intro s state
  have p58 : At a s 232 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r5,r6,r10⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p := state.regs
  have boundd := h0.1
  have readd := h0.2.1
  have smalld := pair_small (wire a) (p+2)
  rw [readd] at smalld
  have r58op := site58 e p58
  let u59 := op9100094b s
  have p59 : At a u59 236 := by
    refine ⟨?_,by exact p58.live,by exact Framed.extend (t := u59) p58.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have word58 : reg u59 11 = BitVec.ofNat 64 (p+2) := by
    change reg s 10 + BitVec.ofNat 64 (2) = _
    rw [(show reg s 10 = BitVec.ofNat 64 (p) from r10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok59 : p+2 < a.b.stop := by omega
  have src59 : reg u59 0 = a.b.packet := f.src
  have adr59 : reg u59 0 + reg u59 11 = ptr a.b (p+2) := by
    rw [src59,(show reg u59 11 = BitVec.ofNat 64 (p+2) from word58)]
    rfl
  have r59op := site59 e p59 (by rw [adr59]; exact allow e p59.frame ok59)
  let u60 := op386b6807 u59
  have p60 : At a u60 240 := by
    refine ⟨?_,by exact p59.live,by exact Framed.extend (t := u60) p59.frame (MemoryFrame.refl _ _)⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have word59 : reg u60 7 = ((wire a (p+2)).toBitVec.zeroExtend 64) := by
    change (u59.mem.read8 (reg u59 0 + reg u59 11)).zeroExtend 64 = _
    rw [adr59,getByte e p59.frame ok59]
  have r60op := site60 e p60
  let u61 := opd378dce7 u60
  have p61 : At a u61 244 := by
    refine ⟨?_,by exact p60.live,by exact Framed.extend (t := u61) p60.frame (MemoryFrame.refl _ _)⟩
    change u60.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have word60 : reg u61 7 = ((wire a (p+2)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u60 7 <<< 8 = _
    rw [word59]
  have r61op := site61 e p61
  let u62 := op91000d4b u61
  have p62 : At a u62 248 := by
    refine ⟨?_,by exact p61.live,by exact Framed.extend (t := u62) p61.frame (MemoryFrame.refl _ _)⟩
    change u61.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have word61 : reg u62 11 = BitVec.ofNat 64 (p+3) := by
    change reg u61 10 + BitVec.ofNat 64 (3) = _
    rw [(show reg u61 10 = BitVec.ofNat 64 (p) from r10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok62 : p+3 < a.b.stop := by omega
  have src62 : reg u62 0 = a.b.packet := f.src
  have adr62 : reg u62 0 + reg u62 11 = ptr a.b (p+3) := by
    rw [src62,(show reg u62 11 = BitVec.ofNat 64 (p+3) from word61)]
    rfl
  have r62op := site62 e p62 (by rw [adr62]; exact allow e p62.frame ok62)
  let u63 := op386b6809 u62
  have p63 : At a u63 252 := by
    refine ⟨?_,by exact p62.live,by exact Framed.extend (t := u63) p62.frame (MemoryFrame.refl _ _)⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have word62 : reg u63 9 = ((wire a (p+3)).toBitVec.zeroExtend 64) := by
    change (u62.mem.read8 (reg u62 0 + reg u62 11)).zeroExtend 64 = _
    rw [adr62,getByte e p62.frame ok62]
  have r63op := site63 e p63
  let u64 := op8b0900e7 u63
  have p64 : At a u64 256 := by
    refine ⟨?_,by exact p63.live,by exact Framed.extend (t := u64) p63.frame (MemoryFrame.refl _ _)⟩
    change u63.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have word63 : reg u64 7 = BitVec.ofNat 64 (d) := by
    change reg u63 7 + reg u63 9 = _
    rw [(show reg u63 7 = ((wire a (p+2)).toBitVec.zeroExtend 64) <<< 8 from word60),word62]
    exact (assemble (wire a) (p+2)).trans (congrArg (BitVec.ofNat 64) readd)
  have r64op := site64 e p64
  let u65 := op8b07014a u64
  have p65 : At a u65 260 := by
    refine ⟨?_,by exact p64.live,by exact Framed.extend (t := u65) p64.frame (MemoryFrame.refl _ _)⟩
    change u64.pc + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have word64 : reg u65 10 = BitVec.ofNat 64 (p+d) := by
    change reg u64 10 + reg u64 7 = _
    rw [(show reg u64 10 = BitVec.ofNat 64 (p) from r10),(show reg u64 7 = BitVec.ofNat 64 (d) from word63)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r65op := site65 e p65
  let u66 := op9100114a u65
  have p66 : At a u66 264 := by
    refine ⟨?_,by exact p65.live,by exact Framed.extend (t := u66) p65.frame (MemoryFrame.refl _ _)⟩
    change u65.pc + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have word65 : reg u66 10 = BitVec.ofNat 64 (p+4+d) := by
    change reg u65 10 + BitVec.ofNat 64 (4) = _
    rw [(show reg u65 10 = BitVec.ofNat 64 (p+d) from word64)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r66op := site66 e p66
  let u67 := op17ffffef u66
  have p67 : At a u67 196 := by
    refine ⟨?_,by exact p66.live,by exact Framed.extend (t := u67) p66.frame (MemoryFrame.refl _ _)⟩
    change u66.pc-68 = _
    rw [p66.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have run := r58op.append (r59op.append (r60op.append (r61op.append (r62op.append (r63op.append (r64op.append (r65op.append (r66op))))))))
  refine ⟨u67,?_,p67,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r5,r6,word65⟩⟩
  simpa only [observe,events,List.cons_append,List.nil_append,adr59,adr62] using run

theorem doScheme (e : Loaded load a) {other : Bytes} {z base n p u : Nat}
    (h0 : two a.b.stop (wire a) other p u) :
    Follow a (.scheme z base n p) (if u = 1027 then .found z base n else .more z base n p) := by
  intro s state
  have p98 : At a s 392 := state.pc
  have f := state.fixed
  obtain ⟨r3,r4,r6,r10,r8⟩ : reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p ∧
    reg s 8 = BitVec.ofNat 64 mismatch := state.regs
  have boundu := h0.1
  have readu := h0.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  have ok98 : p < a.b.stop := by omega
  have src98 : reg s 0 = a.b.packet := f.src
  have adr98 : reg s 0 + reg s 10 = ptr a.b (p) := by
    rw [src98,(show reg s 10 = BitVec.ofNat 64 (p) from r10)]
    rfl
  have r98op := site98 e p98 (by rw [adr98]; exact allow e p98.frame ok98)
  let u99 := op386a6807 s
  have p99 : At a u99 396 := by
    refine ⟨?_,by exact p98.live,by exact Framed.extend (t := u99) p98.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p98.pc,BitVec.add_assoc]
    rfl
  have word98 : reg u99 7 = ((wire a (p)).toBitVec.zeroExtend 64) := by
    change (s.mem.read8 (reg s 0 + reg s 10)).zeroExtend 64 = _
    rw [adr98,getByte e p98.frame ok98]
  have r99op := site99 e p99
  let u100 := opd378dce7 u99
  have p100 : At a u100 400 := by
    refine ⟨?_,by exact p99.live,by exact Framed.extend (t := u100) p99.frame (MemoryFrame.refl _ _)⟩
    change u99.pc + 4 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  have word99 : reg u100 7 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u99 7 <<< 8 = _
    rw [word98]
  have r100op := site100 e p100
  let u101 := op9100054b u100
  have p101 : At a u101 404 := by
    refine ⟨?_,by exact p100.live,by exact Framed.extend (t := u101) p100.frame (MemoryFrame.refl _ _)⟩
    change u100.pc + 4 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  have word100 : reg u101 11 = BitVec.ofNat 64 (p+1) := by
    change reg u100 10 + BitVec.ofNat 64 (1) = _
    rw [(show reg u100 10 = BitVec.ofNat 64 (p) from r10)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok101 : p+1 < a.b.stop := by omega
  have src101 : reg u101 0 = a.b.packet := f.src
  have adr101 : reg u101 0 + reg u101 11 = ptr a.b (p+1) := by
    rw [src101,(show reg u101 11 = BitVec.ofNat 64 (p+1) from word100)]
    rfl
  have r101op := site101 e p101 (by rw [adr101]; exact allow e p101.frame ok101)
  let u102 := op386b6809 u101
  have p102 : At a u102 408 := by
    refine ⟨?_,by exact p101.live,by exact Framed.extend (t := u102) p101.frame (MemoryFrame.refl _ _)⟩
    change u101.pc + 4 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  have word101 : reg u102 9 = ((wire a (p+1)).toBitVec.zeroExtend 64) := by
    change (u101.mem.read8 (reg u101 0 + reg u101 11)).zeroExtend 64 = _
    rw [adr101,getByte e p101.frame ok101]
  have r102op := site102 e p102
  let u103 := op8b0900e7 u102
  have p103 : At a u103 412 := by
    refine ⟨?_,by exact p102.live,by exact Framed.extend (t := u103) p102.frame (MemoryFrame.refl _ _)⟩
    change u102.pc + 4 = _
    rw [p102.pc,BitVec.add_assoc]
    rfl
  have word102 : reg u103 7 = BitVec.ofNat 64 (u) := by
    change reg u102 7 + reg u102 9 = _
    rw [(show reg u102 7 = ((wire a (p)).toBitVec.zeroExtend 64) <<< 8 from word99),word101]
    exact (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  have r103op := site103 e p103
  let u104 := opf1100cff u103
  have p104 : At a u104 416 := by
    refine ⟨?_,by exact p103.live,by exact Framed.extend (t := u104) p103.frame (MemoryFrame.refl _ _)⟩
    change u103.pc + 4 = _
    rw [p103.pc,BitVec.add_assoc]
    rfl
  have r104op := site104 e p104
  have run := r98op.append (r99op.append (r100op.append (r101op.append (r102op.append (r103op.append (r104op))))))
  have bit : ConditionHolds .EQ u104.pstate = decide (u = 1027) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg u103 7) (~~~(BitVec.ofNat 64 (1027))) true).2 = _
    rw [eqCompare,(show reg u103 7 = BitVec.ofNat 64 (u) from word102)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,same]
    rw [value (by omega),value (by omega)]
  let t := {u104 with pc := (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 436 else 420)}
  have eq : op540000a0 u104 = t := by
    unfold op540000a0 t
    rw [bit,p104.pc]
    by_cases b : u = 1027 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr98,adr101] using run
  by_cases b : u = 1027
  · rw [if_pos b]
    refine ⟨⟨?_,p104.live,by exact Framed.extend (t := t) p104.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 436 else 420) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p104.live,by exact Framed.extend (t := t) p104.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r6,r10,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if u = 1027 then 436 else 420) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
