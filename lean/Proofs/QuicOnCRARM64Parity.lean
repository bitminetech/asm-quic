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

theorem doSigLen (e : Loaded load a) {other : Bytes} {i z base n h : Nat}
    (h0 : two a.b.stop (wire a) other (i+4) h) :
    Follow a (.sigLen i z base n) (if h % 2 ≠ 0 then .next z base malformed n else .sigCheck i z base n h) := by
  intro s state
  have p85 : At a s 340 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r6,r8⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 8 = BitVec.ofNat 64 malformed := state.regs
  have boundh := h0.1
  have readh := h0.2.1
  have smallh := pair_small (wire a) (i+4)
  rw [readh] at smallh
  have r85op := site85 e p85
  let u86 := op9100102b s
  have p86 : At a u86 344 := by
    refine ⟨?_,by exact p85.live,by exact Framed.extend (t := u86) p85.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p85.pc,BitVec.add_assoc]
    rfl
  have word85 : reg u86 11 = BitVec.ofNat 64 (i+4) := by
    change reg s 1 + BitVec.ofNat 64 (4) = _
    rw [(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok86 : i+4 < a.b.stop := by omega
  have src86 : reg u86 0 = a.b.packet := f.src
  have adr86 : reg u86 0 + reg u86 11 = ptr a.b (i+4) := by
    rw [src86,(show reg u86 11 = BitVec.ofNat 64 (i+4) from word85)]
    rfl
  have r86op := site86 e p86 (by rw [adr86]; exact allow e p86.frame ok86)
  let u87 := op386b6807 u86
  have p87 : At a u87 348 := by
    refine ⟨?_,by exact p86.live,by exact Framed.extend (t := u87) p86.frame (MemoryFrame.refl _ _)⟩
    change u86.pc + 4 = _
    rw [p86.pc,BitVec.add_assoc]
    rfl
  have word86 : reg u87 7 = ((wire a (i+4)).toBitVec.zeroExtend 64) := by
    change (u86.mem.read8 (reg u86 0 + reg u86 11)).zeroExtend 64 = _
    rw [adr86,getByte e p86.frame ok86]
  have r87op := site87 e p87
  let u88 := opd378dce7 u87
  have p88 : At a u88 352 := by
    refine ⟨?_,by exact p87.live,by exact Framed.extend (t := u88) p87.frame (MemoryFrame.refl _ _)⟩
    change u87.pc + 4 = _
    rw [p87.pc,BitVec.add_assoc]
    rfl
  have word87 : reg u88 7 = ((wire a (i+4)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u87 7 <<< 8 = _
    rw [word86]
  have r88op := site88 e p88
  let u89 := op9100142b u88
  have p89 : At a u89 356 := by
    refine ⟨?_,by exact p88.live,by exact Framed.extend (t := u89) p88.frame (MemoryFrame.refl _ _)⟩
    change u88.pc + 4 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  have word88 : reg u89 11 = BitVec.ofNat 64 (i+5) := by
    change reg u88 1 + BitVec.ofNat 64 (5) = _
    rw [(show reg u88 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok89 : i+5 < a.b.stop := by omega
  have src89 : reg u89 0 = a.b.packet := f.src
  have adr89 : reg u89 0 + reg u89 11 = ptr a.b (i+5) := by
    rw [src89,(show reg u89 11 = BitVec.ofNat 64 (i+5) from word88)]
    rfl
  have r89op := site89 e p89 (by rw [adr89]; exact allow e p89.frame ok89)
  let u90 := op386b6809 u89
  have p90 : At a u90 360 := by
    refine ⟨?_,by exact p89.live,by exact Framed.extend (t := u90) p89.frame (MemoryFrame.refl _ _)⟩
    change u89.pc + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  have word89 : reg u90 9 = ((wire a (i+5)).toBitVec.zeroExtend 64) := by
    change (u89.mem.read8 (reg u89 0 + reg u89 11)).zeroExtend 64 = _
    rw [adr89,getByte e p89.frame ok89]
  have r90op := site90 e p90
  let u91 := op8b0900e7 u90
  have p91 : At a u91 364 := by
    refine ⟨?_,by exact p90.live,by exact Framed.extend (t := u91) p90.frame (MemoryFrame.refl _ _)⟩
    change u90.pc + 4 = _
    rw [p90.pc,BitVec.add_assoc]
    rfl
  have word90 : reg u91 7 = BitVec.ofNat 64 (h) := by
    change reg u90 7 + reg u90 9 = _
    rw [(show reg u90 7 = ((wire a (i+4)).toBitVec.zeroExtend 64) <<< 8 from word87),word89]
    exact (assemble (wire a) (i+4)).trans (congrArg (BitVec.ofNat 64) readh)
  have r91op := site91 e p91
  let u92 := opf24000ff u91
  have p92 : At a u92 368 := by
    refine ⟨?_,by exact p91.live,by exact Framed.extend (t := u92) p91.frame (MemoryFrame.refl _ _)⟩
    change u91.pc + 4 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have r92op := site92 e p92
  have run := r85op.append (r86op.append (r87op.append (r88op.append (r89op.append (r90op.append (r91op.append (r92op)))))))
  have bit : ConditionHolds .NE u92.pstate = decide (h % 2 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change (!(((reg u91 7) &&& 1#64) == 0)) = true ↔ _
    simp only [Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,(show reg u91 7 = BitVec.ofNat 64 (h) from word90)]
    exact not_congr (bit0 (n := h) (by omega))
  let t := {u92 with pc := (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 448 else 372)}
  have eq : op54000281 u92 = t := by
    unfold op54000281 t
    rw [bit,p92.pc]
    by_cases b : h % 2 ≠ 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr86,adr89] using run
  by_cases b : h % 2 ≠ 0
  · rw [if_pos b]
    refine ⟨⟨?_,p92.live,p92.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r3,r4,r8,r6⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 448 else 372) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p92.live,p92.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r6,word90,r8⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 448 else 372) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64
