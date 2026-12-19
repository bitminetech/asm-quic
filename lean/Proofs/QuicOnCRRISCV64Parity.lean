import Proofs.QuicOnCRRISCV64Events
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem doSigLen (e : Loaded load a) {other : Bytes} {i z base n h : Nat}
    (h0 : two a.b.stop (wire a) other (i+4) h) :
    Follow a load (.sigLen i z base n) (if h % 2 ≠ 0 then .next z base malformed n else .sigCheck i z base n h) := by
  intro s state
  have p74 : At (a := a) load s 240 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r16,r5⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 5 (BitVec.ofNat 64 malformed) := state.regs
  have boundh := h0.1
  have readh := h0.2.1
  have smallh := pair_small (wire a) (i+4)
  rw [readh] at smallh
  obtain ⟨r74op,p75⟩ := one_add e p74 (by decide) (lhs := 10) (rhs := 11) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r11) rfl
  let u75 := regStep load.actualEntry 240 s 28 (ptr a.b (i))
  change At (a := a) load u75 244 at p75
  have word74 : HasWord u75 28 (ptr a.b (i)) := word_set (validReg _ (by decide)) _
  have ok75 : i+4 < a.b.stop := by omega
  have addr75 : reg u75 .x28 = ptr a.b (i) := by
    have hw : HasWord u75 28 (ptr a.b (i)) := word74
    change u75.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r75op,p76⟩ := one_load1 e p75 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word74) 4 rfl
    (ptr a.b (i+4)) (by change ptr a.b (i) + 4#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok75)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u76 := regStep load.actualEntry 244 u75 17 ((mappedBytes (mapping a u75) (ptr a.b (i+4)) 1).zeroExtend 64)
  change At (a := a) load u76 248 at p76
  have word75 : HasWord u76 17 ((mappedBytes (mapping a u75) (ptr a.b (i+4)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p75.frame ok75] at word75
  obtain ⟨r76op,p77⟩ := one_slli e p76 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word75) 8 rfl
  let u77 := regStep load.actualEntry 248 u76 17 (((wire a (i+4)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u77 250 at p77
  have word76 : HasWord u77 17 (((wire a (i+4)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok77 : i+5 < a.b.stop := by omega
  have addr77 : reg u77 .x28 = ptr a.b (i) := by
    have hw : HasWord u77 28 (ptr a.b (i)) := ((word74).regKeep (by decide)).regKeep (by decide)
    change u77.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r77op,p78⟩ := one_load1 e p77 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word74).regKeep (by decide)).regKeep (by decide)) 5 rfl
    (ptr a.b (i+5)) (by change ptr a.b (i) + 5#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok77)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u78 := regStep load.actualEntry 250 u77 6 ((mappedBytes (mapping a u77) (ptr a.b (i+5)) 1).zeroExtend 64)
  change At (a := a) load u78 254 at p78
  have word77 : HasWord u78 6 ((mappedBytes (mapping a u77) (ptr a.b (i+5)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p77.frame ok77] at word77
  obtain ⟨r78op,p79⟩ := one_add e p78 (by decide) (lhs := 17) (rhs := 6) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word76).regKeep (by decide)) (word77) rfl
  let u79 := regStep load.actualEntry 254 u78 17 ((((wire a (i+4)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+5)).toBitVec.zeroExtend 64))
  change At (a := a) load u79 256 at p79
  have word78 : HasWord u79 17 ((((wire a (i+4)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+5)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join78 : (((wire a (i+4)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+5)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (h) :=
    (assemble (wire a) (i+4)).trans (congrArg (BitVec.ofNat 64) readh)
  rw [join78] at word78
  obtain ⟨r79op,p80⟩ := one_andi e p79 (by decide) (src := 17) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word78) 1 rfl
  let u80 := regStep load.actualEntry 256 u79 29 (BitVec.ofNat 64 (h) &&& 1#64)
  change At (a := a) load u80 260 at p80
  have word79 : HasWord u80 29 (BitVec.ofNat 64 (h) &&& 1#64) := word_set (validReg _ (by decide)) _
  have path := one_branch e p80 (by decide) (lhs := 29) (rhs := 0) (target := 318)
    .ne (58) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) (word79) (rfl) rfl (pc_relative _ _ rfl) (by decide)
  have check : (BitVec.ofNat 64 h &&& 1#64 ≠ 0#64) ↔ (h % 2 ≠ 0) := not_congr (bit0 (n := h) (by omega))
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,check] at path
  by_cases b : h % 2 ≠ 0
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r80op,p81⟩ := path
    have run := r74op.append (r75op.append (r76op.append (r77op.append (r78op.append (r79op.append (r80op))))))
    refine ⟨_,?_,p81,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨(((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr75,addr77,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r80op,p81⟩ := path
    have run := r74op.append (r75op.append (r76op.append (r77op.append (r78op.append (r79op.append (r80op))))))
    refine ⟨_,?_,p81,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨(((((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((word78).regKeep (by decide)).skip,(((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr75,addr77,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

end Quic.OnCR.RISCV64
