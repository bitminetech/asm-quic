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

theorem doSize (e : Loaded load a) {c v : Nat}
    (h0 : a.b.first ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : c ≤ 131072) :
    Follow a load (.size c v) (if a.b.stop < a.b.first+1+c+2 then .reject else .length (a.b.first+1+c) (a.b.first+1+c+2) v) := by
  intro s state
  have p8 : At (a := a) load s 28 := state.pc
  have f := state.fixed
  obtain ⟨r17,r5,r13,r11⟩ : HasWord s 17 (BitVec.ofNat 64 c) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first) := state.regs
  obtain ⟨r8op,p9⟩ := one_add e p8 (by decide) (lhs := 11) (rhs := 17) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (r11) (r17) rfl
  let u9 := regStep load.actualEntry 28 s 11 (BitVec.ofNat 64 (a.b.first) + BitVec.ofNat 64 (c))
  change At (a := a) load u9 30 at p9
  have word8 : HasWord u9 11 (BitVec.ofNat 64 (a.b.first) + BitVec.ofNat 64 (c)) := word_set (validReg _ (by decide)) _
  have sum8 : BitVec.ofNat 64 (a.b.first) + BitVec.ofNat 64 (c) = BitVec.ofNat 64 (a.b.first+c) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum8] at word8
  obtain ⟨r9op,p10⟩ := one_addi e p9 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word8) 1 rfl
  let u10 := regStep load.actualEntry 30 u9 11 (BitVec.ofNat 64 (a.b.first+c) + BitVec.ofNat 64 (1))
  change At (a := a) load u10 32 at p10
  have word9 : HasWord u10 11 (BitVec.ofNat 64 (a.b.first+c) + BitVec.ofNat 64 (1)) := word_set (validReg _ (by decide)) _
  have sum9 : BitVec.ofNat 64 (a.b.first+c) + BitVec.ofNat 64 (1) = BitVec.ofNat 64 (a.b.first+1+c) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum9] at word9
  obtain ⟨r10op,p11⟩ := one_addi e p10 (by decide) (src := 11) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word9) 2 rfl
  let u11 := regStep load.actualEntry 32 u10 14 (BitVec.ofNat 64 (a.b.first+1+c) + BitVec.ofNat 64 (2))
  change At (a := a) load u11 36 at p11
  have word10 : HasWord u11 14 (BitVec.ofNat 64 (a.b.first+1+c) + BitVec.ofNat 64 (2)) := word_set (validReg _ (by decide)) _
  have sum10 : BitVec.ofNat 64 (a.b.first+1+c) + BitVec.ofNat 64 (2) = BitVec.ofNat 64 (a.b.first+1+c+2) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum10] at word10
  have path := one_bltu e p11 (by decide) (lhs := 13) (rhs := 14) (target := 328)
    (292) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (word10) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : a.b.stop < a.b.first+1+c+2
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r11op,p12⟩ := path
    have run := r8op.append (r9op.append (r10op.append (r11op)))
    refine ⟨_,?_,p12,⟨((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r11op,p12⟩ := path
    have run := r8op.append (r9op.append (r10op.append (r11op)))
    refine ⟨_,?_,p12,⟨((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨((word9).regKeep (by decide)).skip,(word10).skip,((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doTest (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a load (.test i z base v) (if z < i+4 then .reject else .field i z base v) := by
  intro s state
  have p24 : At (a := a) load s 76 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) := state.regs
  obtain ⟨r24op,p25⟩ := one_addi e p24 (by decide) (src := 11) (dst := 16)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (r11) 4 rfl
  let u25 := regStep load.actualEntry 76 s 16 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (4))
  change At (a := a) load u25 80 at p25
  have word24 : HasWord u25 16 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (4)) := word_set (validReg _ (by decide)) _
  have sum24 : BitVec.ofNat 64 (i) + BitVec.ofNat 64 (4) = BitVec.ofNat 64 (i+4) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum24] at word24
  have path := one_bltu e p25 (by decide) (lhs := 13) (rhs := 16) (target := 328)
    (248) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((r13).regKeep (by decide)) (word24) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : z < i+4
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r25op,p26⟩ := path
    have run := r24op.append (r25op)
    refine ⟨_,?_,p26,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r25op,p26⟩ := path
    have run := r24op.append (r25op)
    refine ⟨_,?_,p26,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r11).regKeep (by decide)).skip,((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip,(word24).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doSig (e : Loaded load a) {i z base n : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a load (.sig i z base n) (if n < i+8 then .next z base malformed n else .sigLen i z base n) := by
  intro s state
  have p71 : At (a := a) load s 228 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r71op,p72⟩ := one_addi e p71 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 306 rfl
  let u72 := regStep load.actualEntry 228 s 5 (BitVec.ofNat 64 (306))
  change At (a := a) load u72 232 at p72
  have word71 : HasWord u72 5 (BitVec.ofNat 64 (306)) := word_set (validReg _ (by decide)) _
  obtain ⟨r72op,p73⟩ := one_addi e p72 (by decide) (src := 11) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((r11).regKeep (by decide)) 8 rfl
  let u73 := regStep load.actualEntry 232 u72 7 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (8))
  change At (a := a) load u73 236 at p73
  have word72 : HasWord u73 7 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (8)) := word_set (validReg _ (by decide)) _
  have sum72 : BitVec.ofNat 64 (i) + BitVec.ofNat 64 (8) = BitVec.ofNat 64 (i+8) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum72] at word72
  have path := one_bltu e p73 (by decide) (lhs := 16) (rhs := 7) (target := 318)
    (82) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (((r16).regKeep (by decide)).regKeep (by decide)) (word72) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : n < i+8
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r73op,p74⟩ := path
    have run := r71op.append (r72op.append (r73op))
    refine ⟨_,?_,p74,⟨(((f.src).regKeep (by decide)).regKeep (by decide)).jump,(((f.dst).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨(((r13).regKeep (by decide)).regKeep (by decide)).jump,(((r14).regKeep (by decide)).regKeep (by decide)).jump,((word71).regKeep (by decide)).jump,(((r16).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r73op,p74⟩ := path
    have run := r71op.append (r72op.append (r73op))
    refine ⟨_,?_,p74,⟨(((f.src).regKeep (by decide)).regKeep (by decide)).skip,(((f.dst).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨(((r11).regKeep (by decide)).regKeep (by decide)).skip,(((r13).regKeep (by decide)).regKeep (by decide)).skip,(((r14).regKeep (by decide)).regKeep (by decide)).skip,(((r16).regKeep (by decide)).regKeep (by decide)).skip,((word71).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doSigCheck (e : Loaded load a) {i z base n h : Nat}
    (h0 : i ≤ 131072)
    (h1 : n ≤ 131072)
    (h2 : h ≤ 131072) :
    Follow a load (.sigCheck i z base n h) (if i+6+h ≠ n then .next z base malformed n else .miss z base n (i+6)) := by
  intro s state
  have p81 : At (a := a) load s 264 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r16,r17,r5⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 17 (BitVec.ofNat 64 h) ∧
    HasWord s 5 (BitVec.ofNat 64 malformed) := state.regs
  obtain ⟨r81op,p82⟩ := one_addi e p81 (by decide) (src := 11) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (r11) 6 rfl
  let u82 := regStep load.actualEntry 264 s 7 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (6))
  change At (a := a) load u82 268 at p82
  have word81 : HasWord u82 7 (BitVec.ofNat 64 (i) + BitVec.ofNat 64 (6)) := word_set (validReg _ (by decide)) _
  have sum81 : BitVec.ofNat 64 (i) + BitVec.ofNat 64 (6) = BitVec.ofNat 64 (i+6) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum81] at word81
  obtain ⟨r82op,p83⟩ := one_add e p82 (by decide) (lhs := 17) (rhs := 7) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((r17).regKeep (by decide)) (word81) rfl
  let u83 := regStep load.actualEntry 268 u82 17 (BitVec.ofNat 64 (h) + BitVec.ofNat 64 (i+6))
  change At (a := a) load u83 270 at p83
  have word82 : HasWord u83 17 (BitVec.ofNat 64 (h) + BitVec.ofNat 64 (i+6)) := word_set (validReg _ (by decide)) _
  have sum82 : BitVec.ofNat 64 (h) + BitVec.ofNat 64 (i+6) = BitVec.ofNat 64 (i+6+h) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum82] at word82
  have path := one_branch e p83 (by decide) (lhs := 17) (rhs := 16) (target := 318)
    .ne (48) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word82) (((r16).regKeep (by decide)).regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : i+6+h ≠ n
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r83op,p84⟩ := path
    have run := r81op.append (r82op.append (r83op))
    refine ⟨_,?_,p84,⟨(((f.src).regKeep (by decide)).regKeep (by decide)).jump,(((f.dst).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨(((r13).regKeep (by decide)).regKeep (by decide)).jump,(((r14).regKeep (by decide)).regKeep (by decide)).jump,(((r5).regKeep (by decide)).regKeep (by decide)).jump,(((r16).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r83op,p84⟩ := path
    have run := r81op.append (r82op.append (r83op))
    refine ⟨_,?_,p84,⟨(((f.src).regKeep (by decide)).regKeep (by decide)).skip,(((f.dst).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨(((r13).regKeep (by decide)).regKeep (by decide)).skip,(((r14).regKeep (by decide)).regKeep (by decide)).skip,(((r16).regKeep (by decide)).regKeep (by decide)).skip,((word81).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doMore (e : Loaded load a) {z base n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : n ≤ 131072) :
    Follow a load (.more z base n p) (if p+2 ≠ n then .scheme z base n (p+2) else .last z base n) := by
  intro s state
  have p92 : At (a := a) load s 302 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16,r7,r5⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch) := state.regs
  obtain ⟨r92op,p93⟩ := one_addi e p92 (by decide) (src := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (r7) 2 rfl
  let u93 := regStep load.actualEntry 302 s 7 (BitVec.ofNat 64 (p) + BitVec.ofNat 64 (2))
  change At (a := a) load u93 304 at p93
  have word92 : HasWord u93 7 (BitVec.ofNat 64 (p) + BitVec.ofNat 64 (2)) := word_set (validReg _ (by decide)) _
  have sum92 : BitVec.ofNat 64 (p) + BitVec.ofNat 64 (2) = BitVec.ofNat 64 (p+2) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum92] at word92
  have path := one_branch e p93 (by decide) (lhs := 7) (rhs := 16) (target := 278)
    .ne (-26) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word92) ((r16).regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : p+2 ≠ n
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r93op,p94⟩ := path
    have run := r92op.append (r93op)
    refine ⟨_,?_,p94,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r16).regKeep (by decide)).jump,(word92).jump,((r5).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r93op,p94⟩ := path
    have run := r92op.append (r93op)
    refine ⟨_,?_,p94,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r16).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.OnCR.RISCV64
