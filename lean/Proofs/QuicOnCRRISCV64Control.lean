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


set_option linter.unusedVariables false

theorem doStart (e : Loaded load a)
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a load (.start) (if a.b.stop ≤ a.b.first then .reject else .context) := by
  intro s state
  have p2 : At (a := a) load s 4 := state.pc
  have f := state.fixed
  obtain ⟨r13,r11⟩ : HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first) := state.regs
  have path := one_branch e p2 (by decide) (lhs := 11) (rhs := 13) (target := 328)
    .ge (324) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (r11) (r13) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : a.b.stop ≤ a.b.first
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r2op,p3⟩ := path
    have run := r2op
    refine ⟨_,?_,p3,⟨(f.src).jump,(f.dst).jump,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r2op,p3⟩ := path
    have run := r2op
    refine ⟨_,?_,p3,⟨(f.src).skip,(f.dst).skip,f.mem⟩,⟨(r13).skip,(r11).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doBadContext (e : Loaded load a) {c : Nat} :
    Follow a load (.badContext c) (.size c illegal) := by
  intro s state
  have p7 : At (a := a) load s 24 := state.pc
  have f := state.fixed
  obtain ⟨r17,r13,r11⟩ : HasWord s 17 (BitVec.ofNat 64 c) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first) := state.regs
  obtain ⟨r7op,p8⟩ := one_addi e p7 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 303 rfl
  let u8 := regStep load.actualEntry 24 s 5 (BitVec.ofNat 64 (303))
  change At (a := a) load u8 28 at p8
  have word7 : HasWord u8 5 (BitVec.ofNat 64 (303)) := word_set (validReg _ (by decide)) _
  have run := r7op
  refine ⟨_,?_,p8,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,⟨(r17).regKeep (by decide),word7,(r13).regKeep (by decide),(r11).regKeep (by decide)⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doReady (e : Loaded load a) {base z v : Nat} :
    Follow a load (.ready base z v) (.loop base z base v) := by
  intro s state
  have p21 : At (a := a) load s 68 := state.pc
  have f := state.fixed
  obtain ⟨r14,r16,r5⟩ : HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z) ∧
    HasWord s 5 (BitVec.ofNat 64 v) := state.regs
  obtain ⟨r21op,p22⟩ := one_add e p21 (by decide) (lhs := 0) (rhs := 16) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (r16) rfl
  let u22 := regStep load.actualEntry 68 s 13 (0#64 + BitVec.ofNat 64 (z))
  change At (a := a) load u22 70 at p22
  have word21 : HasWord u22 13 (0#64 + BitVec.ofNat 64 (z)) := word_set (validReg _ (by decide)) _
  rw [BitVec.zero_add] at word21
  obtain ⟨r22op,p23⟩ := one_add e p22 (by decide) (lhs := 0) (rhs := 14) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ((r14).regKeep (by decide)) rfl
  let u23 := regStep load.actualEntry 70 u22 11 (0#64 + BitVec.ofNat 64 (base))
  change At (a := a) load u23 72 at p23
  have word22 : HasWord u23 11 (0#64 + BitVec.ofNat 64 (base)) := word_set (validReg _ (by decide)) _
  rw [BitVec.zero_add] at word22
  have run := r21op.append (r22op)
  refine ⟨_,?_,p23,⟨((f.src).regKeep (by decide)).regKeep (by decide),((f.dst).regKeep (by decide)).regKeep (by decide),f.mem⟩,⟨word22,(word21).regKeep (by decide),((r14).regKeep (by decide)).regKeep (by decide),((r5).regKeep (by decide)).regKeep (by decide)⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doKeep (e : Loaded load a) {z base v n : Nat} :
    Follow a load (.keep z base v n) (.next z base v n) := by
  intro s state
  have p70 : At (a := a) load s 226 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r5,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r70op,p71⟩ := one_jal e p70 (by decide) (dest := 318) (92) rfl (pc_relative _ _ rfl) (by decide)
  have run := r70op
  refine ⟨_,?_,p71,⟨(f.src).jump,(f.dst).jump,f.mem⟩,⟨(r13).jump,(r14).jump,(r5).jump,(r16).jump⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doNext (e : Loaded load a) {z base v n : Nat} :
    Follow a load (.next z base v n) (.loop n z base v) := by
  intro s state
  have p98 : At (a := a) load s 318 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r5,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r98op,p99⟩ := one_add e p98 (by decide) (lhs := 0) (rhs := 16) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (r16) rfl
  let u99 := regStep load.actualEntry 318 s 11 (0#64 + BitVec.ofNat 64 (n))
  change At (a := a) load u99 320 at p99
  have word98 : HasWord u99 11 (0#64 + BitVec.ofNat 64 (n)) := word_set (validReg _ (by decide)) _
  rw [BitVec.zero_add] at word98
  obtain ⟨r99op,p100⟩ := one_jal e p99 (by decide) (dest := 72) (-248) rfl (pc_relative _ _ rfl) (by decide)
  have run := r98op.append (r99op)
  refine ⟨_,?_,p100,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨(word98).jump,((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r5).regKeep (by decide)).jump⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doComplete (e : Loaded load a) {v : Nat}
    (h0 : v ≤ 131072) :
    Follow a load (.complete v) (if v ≠ 1 then .publish v else .reject) := by
  intro s state
  have p100 : At (a := a) load s 322 := state.pc
  have f := state.fixed
  have r5 : HasWord s 5 (BitVec.ofNat 64 v) := state.regs
  obtain ⟨r100op,p101⟩ := one_addi e p100 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u101 := regStep load.actualEntry 322 s 30 (BitVec.ofNat 64 (1))
  change At (a := a) load u101 324 at p101
  have word100 : HasWord u101 30 (BitVec.ofNat 64 (1)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p101 (by decide) (lhs := 5) (rhs := 30) (target := 332)
    .ne (8) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((r5).regKeep (by decide)) (word100) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : v ≠ 1
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r101op,p102⟩ := path
    have run := r100op.append (r101op)
    refine ⟨_,?_,p102,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,((r5).regKeep (by decide)).jump⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r101op,p102⟩ := path
    have run := r100op.append (r101op)
    refine ⟨_,?_,p102,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doSkip (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a load (.skip i z base v k n) (if v = illegal then .next z base v n else .beginScan i z base v k n) := by
  intro s state
  have p38 : At (a := a) load s 122 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r38op,p39⟩ := one_addi e p38 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 303 rfl
  let u39 := regStep load.actualEntry 122 s 30 (BitVec.ofNat 64 (303))
  change At (a := a) load u39 126 at p39
  have word38 : HasWord u39 30 (BitVec.ofNat 64 (303)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p39 (by decide) (lhs := 5) (rhs := 30) (target := 318)
    .eq (192) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((r5).regKeep (by decide)) (word38) rfl (pc_relative _ _ rfl) (by decide)
  have alert : illegal = 303 := rfl
  rw [alert]
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : v = 303
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r39op,p40⟩ := path
    have run := r38op.append (r39op)
    refine ⟨_,?_,p40,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r5).regKeep (by decide)).jump,((r16).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r39op,p40⟩ := path
    have run := r38op.append (r39op)
    refine ⟨_,?_,p40,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r11).regKeep (by decide)).skip,((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip,((r15).regKeep (by decide)).skip,((r16).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.OnCR.RISCV64
