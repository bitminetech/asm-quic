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

theorem doMask (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 57) :
    Follow a load (.mask z base v k n) (if forbidden k = true then .duplicate z base n else .keep z base v n) := by
  intro s state
  have p62 : At (a := a) load s 198 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r5,r15,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r62op,p63⟩ := loadMask e p62
  let u63 := regStep load.actualEntry 198 s 17 (273805312#64)
  change At (a := a) load u63 202 at p63
  have word62 : HasWord u63 17 (273805312#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r63op,p64⟩ := one_slli e p63 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word62) 15 rfl
  let u64 := regStep load.actualEntry 202 u63 17 (8972052463616#64)
  change At (a := a) load u64 204 at p64
  have word63 : HasWord u64 17 (8972052463616#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r64op,p65⟩ := one_addi e p64 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word63) 231 rfl
  let u65 := regStep load.actualEntry 204 u64 17 (8972052463847#64)
  change At (a := a) load u65 208 at p65
  have word64 : HasWord u65 17 (8972052463847#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r65op,p66⟩ := one_slli e p65 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word64) 14 rfl
  let u66 := regStep load.actualEntry 208 u65 17 (146998107567669248#64)
  change At (a := a) load u66 210 at p66
  have word65 : HasWord u66 17 (146998107567669248#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r66op,p67⟩ := one_addi e p66 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word65) 1027 rfl
  let u67 := regStep load.actualEntry 210 u66 17 (146998107567670275#64)
  change At (a := a) load u67 214 at p67
  have word66 : HasWord u67 17 (146998107567670275#64) := word_set (validReg _ (by decide)) _
  have amount : (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat = k := by
    have table : ∀ j : Fin 58, (Sail.BitVec.extractLsb (BitVec.ofNat 64 j.val) 5 0).toNat = j.val := by decide +kernel
    exact table ⟨k,by omega⟩
  obtain ⟨r67op,p68⟩ := one_srl e p67 (by decide) (lhs := 17) (rhs := 15) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (word66) ((((((r15).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u68 := regStep load.actualEntry 214 u67 17 (0x20a3e000039c403#64 >>> (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat)
  change At (a := a) load u68 218 at p68
  have word67 : HasWord u68 17 (0x20a3e000039c403#64 >>> (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat) := word_set (validReg _ (by decide)) _
  rw [amount] at word67
  obtain ⟨r68op,p69⟩ := one_andi e p68 (by decide) (src := 17) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word67) 1 rfl
  let u69 := regStep load.actualEntry 218 u68 29 ((0x20a3e000039c403#64 >>> k) &&& 1#64)
  change At (a := a) load u69 222 at p69
  have word68 : HasWord u69 29 ((0x20a3e000039c403#64 >>> k) &&& 1#64) := word_set (validReg _ (by decide)) _
  have path := one_branch e p69 (by decide) (lhs := 29) (rhs := 0) (target := 314)
    .ne (92) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) (word68) (rfl) rfl (pc_relative _ _ rfl) (by decide)
  have check : ((0x20a3e000039c403#64 >>> k) &&& 1#64 ≠ 0#64) ↔ (forbidden k = true) := maskBit h0
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,check] at path
  by_cases b : forbidden k = true
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r69op,p70⟩ := path
    have run := r62op.append (r63op.append (r64op.append (r65op.append (r66op.append (r67op.append (r68op.append (r69op)))))))
    refine ⟨_,?_,p70,⟨((((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨((((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r69op,p70⟩ := path
    have run := r62op.append (r63op.append (r64op.append (r65op.append (r66op.append (r67op.append (r68op.append (r69op)))))))
    refine ⟨_,?_,p70,⟨((((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨((((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.OnCR.RISCV64
