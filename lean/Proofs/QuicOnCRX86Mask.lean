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

theorem doMask (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 57) :
    Follow a (.mask z base v k n) (if forbidden k = true then .duplicate z base n else .keep z base v n) := by
  intro s state
  have p70 : At a s 289 := state.pc
  have f := state.fixed
  obtain ⟨rr9,rr8,rrax,rrcx,rr10⟩ : s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n := state.regs
  have r70op := site70 e p70
  let u71 := op49bb03c43900003e0a02 s
  have p71 : At a u71 299 := by
    refine ⟨?_,by exact p70.live,by exact Framed.extend (t := u71) p70.frame (MemoryFrame.refl _ _)⟩
    change s.rip + 10 = _
    rw [p70.pc,BitVec.add_assoc]
    rfl
  have r71op := site71 e p71
  let u72 := op49d3eb u71
  have p72 : At a u72 302 := by
    refine ⟨?_,?_,?_⟩
    · change u71.rip + 3 = _
      rw [p71.pc,BitVec.add_assoc]
      rfl
    · exact (Quic.V3.X86_64.shiftedRunning u71 .shr .q .r11 _ 3).trans p71.live
    · unfold Framed u72 op49d3eb
      rw [Quic.V3.X86_64.shiftedMemory]
      exact p71.frame
  have maskRegs : u72.regs = {u71.regs with r11 := 0x20a3e000039c403#64 >>> k} := by
    unfold u72 op49d3eb
    rw [Quic.V3.X86_64.readShifted]
    have rcxNat : u71.regs.rcx.toNat = k := by
      change s.regs.rcx.toNat = k
      rw [rrcx,value (by omega)]
    have ct : Flags.shiftCount .q ((u71.getReg .b .rcx).setWidth 8) = k := by
      simp only [Flags.shiftCount,Cpu.getReg,Regs.get,Value.trunc,Size.mask,Bool.false_eq_true,
        if_false,BitVec.toNat_setWidth,BitVec.toNat_and,rcxNat]
      change ((k &&& (2^8 - 1)) % 2^8) % 64 = k
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : k < 2^8),
        Nat.mod_eq_of_lt (by omega : k < 2^8),Nat.mod_eq_of_lt (by omega : k < 64)]
    rw [ct]
    simp only [Regs.get,Regs.set,Value.writeView,Value.trunc_q]
    rfl
  have maskWord : u72.regs.r11 = 0x20a3e000039c403#64 >>> k := by rw [maskRegs]
  have fm : Fixed a u72 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [maskRegs]; exact f.src
    · rw [maskRegs]; exact f.dst
    · exact (Quic.V3.X86_64.shiftedMemory u71 .shr .q .r11 _ 3).trans f.mem
    · rw [maskRegs]; exact f.sp
    · exact (Quic.V3.X86_64.shiftedAmbient u71 .shr .q .r11 _ 3).trans f.other
    · rw [maskRegs]; exact f.r12
    · rw [maskRegs]; exact f.r13
    · rw [maskRegs]; exact f.r14
    · rw [maskRegs]; exact f.r15
  have afterr9 : u72.regs.r9 = BitVec.ofNat 64 (z) := by rw [maskRegs]; exact rr9
  have afterr8 : u72.regs.r8 = BitVec.ofNat 64 (base) := by rw [maskRegs]; exact rr8
  have afterrax : u72.regs.rax = BitVec.ofNat 64 (v) := by rw [maskRegs]; exact rrax
  have afterr10 : u72.regs.r10 = BitVec.ofNat 64 (n) := by rw [maskRegs]; exact rr10
  have r72op := site72 e p72
  let u73 := op49f7c301000000 u72
  have p73 : At a u73 309 := by
    refine ⟨?_,by exact p72.live,by exact Framed.extend (t := u73) p72.frame (MemoryFrame.refl _ _)⟩
    change u72.rip + 7 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  have r73op := site73 e p73
  have run := r70op.append (r71op.append (r72op.append (r73op)))
  have bit : Cc.ne.eval u73.flags = decide (forbidden k = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.ne.eval (Flags.logic .q ((u72.regs.r11) &&& 1#64) u72.undefBit.1 u72.flags) = true ↔ _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,Bool.not_eq_true',beq_eq_false_iff_ne,maskWord]
    exact maskBit h0
  let t := {u73 with rip := (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 429 else 311)}
  have eq : op7576 u73 = t := by
    unfold op7576 t
    rw [bit,p73.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 309 + 2+(118) =
        a.b.entry + BitVec.ofNat 64 429 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 429) (by decide),if_true]
    by_cases b : forbidden k = true <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,p70.pc,p71.pc,p72.pc,p73.pc] using run
  by_cases b : forbidden k = true
  · rw [if_pos b]
    refine ⟨⟨?_,p73.live,p73.frame⟩,⟨fm.src,fm.dst,fm.mem,fm.sp,fm.other,fm.r12,fm.r13,fm.r14,fm.r15⟩,⟨afterr9,afterr8,afterr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 429 else 311) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p73.live,p73.frame⟩,⟨fm.src,fm.dst,fm.mem,fm.sp,fm.other,fm.r12,fm.r13,fm.r14,fm.r15⟩,⟨afterr9,afterr8,afterrax,afterr10⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if forbidden k = true then 429 else 311) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.X86_64
