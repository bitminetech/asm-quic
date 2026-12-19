import Proofs.QuicOnCRX86Events
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.DerTime.X86_64 (different unsignedGE unsignedHi)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem doSigLen (e : Loaded load a) {other : Bytes} {i z base n h : Nat}
    (h0 : two a.b.stop (wire a) other (i+4) h) :
    Follow a (.sigLen i z base n) (if h % 2 ≠ 0 then .next z base malformed n else .sigCheck i z base n h) := by
  intro s state
  have p80 : At a s 332 := state.pc
  have f := state.fixed
  obtain ⟨rrsi,rr9,rr8,rr10,rrax⟩ : s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rax = BitVec.ofNat 64 malformed := state.regs
  have boundh := h0.1
  have readh := h0.2.1
  have smallh := pair_small (wire a) (i+4)
  rw [readh] at smallh
  have ok80 : i+4 < a.b.stop := by omega
  have src80 : s.regs.rdi = a.b.packet := f.src
  have adr80 : s.regs.rdi + s.regs.rsi + 4#64 = ptr a.b (i+4) := by
    rw [src80,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r80op := site80 e p80
  let u81 := op4c0fb65c3704 s
  have p81 : At a u81 338 := by
    refine ⟨?_,by exact p80.live,by exact Framed.extend (t := u81) p80.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 6 = _
    rw [p80.pc,BitVec.add_assoc]
    rfl
  have word80 : u81.regs.r11 = ((wire a (i+4)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (s.mem.readSize .b (s.regs.rdi + s.regs.rsi + 4#64)) = _
    rw [adr80,getByte e p80.frame ok80]
  have r81op := site81 e p81
  let u82 := op49c1e308 u81
  have p82 : At a u82 342 := by
    refine ⟨?_,by exact p81.live,by exact Framed.extend (t := u82) p81.frame (MemoryFrame.refl _ _)⟩
    change u81.rip + 4 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have word81 : u82.regs.r11 = ((wire a (i+4)).toBitVec.zeroExtend 64) <<< 8 := by
    change u81.regs.r11 <<< 8 = _
    rw [word80]
  have ok82 : i+5 < a.b.stop := by omega
  have src82 : u82.regs.rdi = a.b.packet := f.src
  have adr82 : u82.regs.rdi + u82.regs.rsi + 5#64 = ptr a.b (i+5) := by
    rw [src82,(show u82.regs.rsi = BitVec.ofNat 64 (i) from rrsi)]
    simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc]
  have r82op := site82 e p82
  let u83 := op480fb65c3705 u82
  have p83 : At a u83 348 := by
    refine ⟨?_,by exact p82.live,by exact Framed.extend (t := u83) p82.frame (MemoryFrame.refl _ _)⟩
    change u82.rip + 6 = _
    rw [p82.pc,BitVec.add_assoc]
    rfl
  have word82 : u83.regs.rbx = ((wire a (i+5)).toBitVec.zeroExtend 64) := by
    change Value.trunc .b (u82.mem.readSize .b (u82.regs.rdi + u82.regs.rsi + 5#64)) = _
    rw [adr82,getByte e p82.frame ok82]
  have r83op := site83 e p83
  let u84 := op4901db u83
  have p84 : At a u84 351 := by
    refine ⟨?_,by exact p83.live,by exact Framed.extend (t := u84) p83.frame (MemoryFrame.refl _ _)⟩
    change u83.rip + 3 = _
    rw [p83.pc,BitVec.add_assoc]
    rfl
  have word83 : u84.regs.r11 = BitVec.ofNat 64 (h) := by
    change u83.regs.r11 + u83.regs.rbx = _
    rw [(show u83.regs.r11 = ((wire a (i+4)).toBitVec.zeroExtend 64) <<< 8 from word81),word82]
    exact (assemble (wire a) (i+4)).trans (congrArg (BitVec.ofNat 64) readh)
  have r84op := site84 e p84
  let u85 := op49f7c301000000 u84
  have p85 : At a u85 358 := by
    refine ⟨?_,by exact p84.live,by exact Framed.extend (t := u85) p84.frame (MemoryFrame.refl _ _)⟩
    change u84.rip + 7 = _
    rw [p84.pc,BitVec.add_assoc]
    rfl
  have r85op := site85 e p85
  have run := r80op.append (r81op.append (r82op.append (r83op.append (r84op.append (r85op)))))
  have bit : Cc.ne.eval u85.flags = decide (h % 2 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.ne.eval (Flags.logic .q ((u84.regs.r11) &&& 1#64) u84.undefBit.1 u84.flags) = true ↔ _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,Bool.not_eq_true',beq_eq_false_iff_ne,(show u84.regs.r11 = BitVec.ofNat 64 (h) from word83)]
    exact not_congr (bit0 (n := h) (by omega))
  let t := {u85 with rip := (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 436 else 360)}
  have eq : op754c u85 = t := by
    unfold op754c t
    rw [bit,p85.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 358 + 2+(76) =
        a.b.entry + BitVec.ofNat 64 436 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 436) (by decide),if_true]
    by_cases b : h % 2 ≠ 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa [Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,ptr,BitVec.ofNat_add,BitVec.add_assoc,observe,events,List.cons_append,List.nil_append,p80.pc,p81.pc,p82.pc,p83.pc,p84.pc,p85.pc,src80,(show s.regs.rsi = BitVec.ofNat 64 (i) from rrsi),src82,(show u82.regs.rsi = BitVec.ofNat 64 (i) from rrsi)] using run
  by_cases b : h % 2 ≠ 0
  · rw [if_pos b]
    refine ⟨⟨?_,p85.live,p85.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rr9,rr8,rrax,rr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 436 else 360) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p85.live,p85.frame⟩,⟨f.src,f.dst,f.mem,f.sp,f.other,f.r12,f.r13,f.r14,f.r15⟩,⟨rrsi,rr9,rr8,rr10,word83,rrax⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if h % 2 ≠ 0 then 436 else 360) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
