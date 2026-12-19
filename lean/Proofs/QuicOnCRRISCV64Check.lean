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

theorem doLoop (e : Loaded load a) {i z base v : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072) :
    Follow a load (.loop i z base v) (if i = z then .complete v else .test i z base v) := by
  intro s state
  have p23 : At (a := a) load s 72 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) := state.regs
  have path := one_branch e p23 (by decide) (lhs := 11) (rhs := 13) (target := 322)
    .eq (250) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (r11) (r13) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : i = z
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r23op,p24⟩ := path
    have run := r23op
    refine ⟨_,?_,p24,⟨(f.src).jump,(f.dst).jump,f.mem⟩,(r5).jump⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r23op,p24⟩ := path
    have run := r23op
    refine ⟨_,?_,p24,⟨(f.src).skip,(f.dst).skip,f.mem⟩,⟨(r11).skip,(r13).skip,(r14).skip,(r5).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doExactLen (e : Loaded load a) {base z v : Nat}
    (h0 : z ≤ 131072)
    (h1 : a.b.stop ≤ 131072) :
    Follow a load (.exactLen base z v) (if z = a.b.stop then .ready base z v else .trailing base z) := by
  intro s state
  have p19 : At (a := a) load s 62 := state.pc
  have f := state.fixed
  obtain ⟨r14,r16,r5,r13⟩ : HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) := state.regs
  have path := one_branch e p19 (by decide) (lhs := 16) (rhs := 13) (target := 68)
    .eq (6) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (r16) (r13) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : z = a.b.stop
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r19op,p20⟩ := path
    have run := r19op
    refine ⟨_,?_,p20,⟨(f.src).jump,(f.dst).jump,f.mem⟩,⟨(r14).jump,(r16).jump,(r5).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r19op,p20⟩ := path
    have run := r19op
    refine ⟨_,?_,p20,⟨(f.src).skip,(f.dst).skip,f.mem⟩,⟨(r14).skip,(r16).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doTrailing (e : Loaded load a) {base z : Nat} :
    Follow a load (.trailing base z) (.ready base z 1) := by
  intro s state
  have p20 : At (a := a) load s 66 := state.pc
  have f := state.fixed
  obtain ⟨r14,r16⟩ : HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z) := state.regs
  obtain ⟨r20op,p21⟩ := one_addi e p20 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u21 := regStep load.actualEntry 66 s 5 (BitVec.ofNat 64 (1))
  change At (a := a) load u21 68 at p21
  have word20 : HasWord u21 5 (BitVec.ofNat 64 (1)) := word_set (validReg _ (by decide)) _
  have run := r20op
  refine ⟨_,?_,p21,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,⟨(r14).regKeep (by decide),(r16).regKeep (by decide),word20⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doBeginScan (e : Loaded load a) {i z base v k n : Nat} :
    Follow a load (.beginScan i z base v k n) (.scan i z base v k n base) := by
  intro s state
  have p40 : At (a := a) load s 130 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r40op,p41⟩ := one_add e p40 (by decide) (lhs := 0) (rhs := 14) (dst := 7)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (r14) rfl
  let u41 := regStep load.actualEntry 130 s 7 (0#64 + BitVec.ofNat 64 (base))
  change At (a := a) load u41 132 at p41
  have word40 : HasWord u41 7 (0#64 + BitVec.ofNat 64 (base)) := word_set (validReg _ (by decide)) _
  rw [BitVec.zero_add] at word40
  have run := r40op
  refine ⟨_,?_,p41,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,⟨(r11).regKeep (by decide),(r13).regKeep (by decide),(r14).regKeep (by decide),(r5).regKeep (by decide),(r15).regKeep (by decide),(r16).regKeep (by decide),word40⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doScan (e : Loaded load a) {i z base v k n p : Nat}
    (h0 : p ≤ 131072)
    (h1 : i ≤ 131072) :
    Follow a load (.scan i z base v k n p) (if p = i then .place i z base v k n else .prior i z base v k n p) := by
  intro s state
  have p41 : At (a := a) load s 132 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16,r7⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) := state.regs
  have path := one_branch e p41 (by decide) (lhs := 7) (rhs := 11) (target := 178)
    .eq (46) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (r7) (r11) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : p = i
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r41op,p42⟩ := path
    have run := r41op
    refine ⟨_,?_,p42,⟨(f.src).jump,(f.dst).jump,f.mem⟩,⟨(r11).jump,(r13).jump,(r14).jump,(r5).jump,(r15).jump,(r16).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r41op,p42⟩ := path
    have run := r41op
    refine ⟨_,?_,p42,⟨(f.src).skip,(f.dst).skip,f.mem⟩,⟨(r11).skip,(r13).skip,(r14).skip,(r5).skip,(r15).skip,(r16).skip,(r7).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doPlace (e : Loaded load a) {i z base v k n : Nat}
    (h0 : v ≤ 131072) :
    Follow a load (.place i z base v k n) (if v = 1 then .next z base v n else .typeOf i z base v k n) := by
  intro s state
  have p56 : At (a := a) load s 178 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r56op,p57⟩ := one_addi e p56 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u57 := regStep load.actualEntry 178 s 30 (BitVec.ofNat 64 (1))
  change At (a := a) load u57 180 at p57
  have word56 : HasWord u57 30 (BitVec.ofNat 64 (1)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p57 (by decide) (lhs := 5) (rhs := 30) (target := 318)
    .eq (138) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((r5).regKeep (by decide)) (word56) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : v = 1
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r57op,p58⟩ := path
    have run := r56op.append (r57op)
    refine ⟨_,?_,p58,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r5).regKeep (by decide)).jump,((r16).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r57op,p58⟩ := path
    have run := r56op.append (r57op)
    refine ⟨_,?_,p58,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r11).regKeep (by decide)).skip,((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip,((r15).regKeep (by decide)).skip,((r16).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doTypeOf (e : Loaded load a) {i z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a load (.typeOf i z base v k n) (if k = 13 then .sig i z base n else .limit z base v k n) := by
  intro s state
  have p58 : At (a := a) load s 184 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r58op,p59⟩ := one_addi e p58 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 13 rfl
  let u59 := regStep load.actualEntry 184 s 30 (BitVec.ofNat 64 (13))
  change At (a := a) load u59 186 at p59
  have word58 : HasWord u59 30 (BitVec.ofNat 64 (13)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p59 (by decide) (lhs := 15) (rhs := 30) (target := 228)
    .eq (42) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((r15).regKeep (by decide)) (word58) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : k = 13
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r59op,p60⟩ := path
    have run := r58op.append (r59op)
    refine ⟨_,?_,p60,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r11).regKeep (by decide)).jump,((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r16).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r59op,p60⟩ := path
    have run := r58op.append (r59op)
    refine ⟨_,?_,p60,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip,((r15).regKeep (by decide)).skip,((r16).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doLimit (e : Loaded load a) {z base v k n : Nat}
    (h0 : k ≤ 131072) :
    Follow a load (.limit z base v k n) (if 57 < k then .next z base v n else .mask z base v k n) := by
  intro s state
  have p60 : At (a := a) load s 190 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r5,r15,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r60op,p61⟩ := one_addi e p60 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 57 rfl
  let u61 := regStep load.actualEntry 190 s 30 (BitVec.ofNat 64 (57))
  change At (a := a) load u61 194 at p61
  have word60 : HasWord u61 30 (BitVec.ofNat 64 (57)) := word_set (validReg _ (by decide)) _
  have path := one_bltu e p61 (by decide) (lhs := 30) (rhs := 15) (target := 318)
    (124) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word60) ((r15).regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : 57 < k
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r61op,p62⟩ := path
    have run := r60op.append (r61op)
    refine ⟨_,?_,p62,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,((r5).regKeep (by decide)).jump,((r16).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r61op,p62⟩ := path
    have run := r60op.append (r61op)
    refine ⟨_,?_,p62,⟨((f.src).regKeep (by decide)).skip,((f.dst).regKeep (by decide)).skip,f.mem⟩,⟨((r13).regKeep (by decide)).skip,((r14).regKeep (by decide)).skip,((r5).regKeep (by decide)).skip,((r15).regKeep (by decide)).skip,((r16).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doMiss (e : Loaded load a) {z base n p : Nat} :
    Follow a load (.miss z base n p) (.scheme z base n p) := by
  intro s state
  have p84 : At (a := a) load s 274 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16,r7⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) := state.regs
  obtain ⟨r84op,p85⟩ := one_addi e p84 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 296 rfl
  let u85 := regStep load.actualEntry 274 s 5 (BitVec.ofNat 64 (296))
  change At (a := a) load u85 278 at p85
  have word84 : HasWord u85 5 (BitVec.ofNat 64 (296)) := word_set (validReg _ (by decide)) _
  have run := r84op
  refine ⟨_,?_,p85,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,⟨(r13).regKeep (by decide),(r14).regKeep (by decide),(r16).regKeep (by decide),(r7).regKeep (by decide),word84⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doLast (e : Loaded load a) {z base n : Nat} :
    Follow a load (.last z base n) (.next z base mismatch n) := by
  intro s state
  have p94 : At (a := a) load s 308 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16,r5⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch) := state.regs
  obtain ⟨r94op,p95⟩ := one_jal e p94 (by decide) (dest := 318) (10) rfl (pc_relative _ _ rfl) (by decide)
  have run := r94op
  refine ⟨_,?_,p95,⟨(f.src).jump,(f.dst).jump,f.mem⟩,⟨(r13).jump,(r14).jump,(r5).jump,(r16).jump⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doFound (e : Loaded load a) {z base n : Nat} :
    Follow a load (.found z base n) (.next z base 0 n) := by
  intro s state
  have p95 : At (a := a) load s 310 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r95op,p96⟩ := one_addi e p95 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u96 := regStep load.actualEntry 310 s 5 (BitVec.ofNat 64 (0))
  change At (a := a) load u96 312 at p96
  have word95 : HasWord u96 5 (BitVec.ofNat 64 (0)) := word_set (validReg _ (by decide)) _
  obtain ⟨r96op,p97⟩ := one_jal e p96 (by decide) (dest := 318) (6) rfl (pc_relative _ _ rfl) (by decide)
  have run := r95op.append (r96op)
  refine ⟨_,?_,p97,⟨((f.src).regKeep (by decide)).jump,((f.dst).regKeep (by decide)).jump,f.mem⟩,⟨((r13).regKeep (by decide)).jump,((r14).regKeep (by decide)).jump,(word95).jump,((r16).regKeep (by decide)).jump⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doDuplicate (e : Loaded load a) {z base n : Nat} :
    Follow a load (.duplicate z base n) (.next z base illegal n) := by
  intro s state
  have p97 : At (a := a) load s 314 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) := state.regs
  obtain ⟨r97op,p98⟩ := one_addi e p97 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 303 rfl
  let u98 := regStep load.actualEntry 314 s 5 (BitVec.ofNat 64 (303))
  change At (a := a) load u98 318 at p98
  have word97 : HasWord u98 5 (BitVec.ofNat 64 (303)) := word_set (validReg _ (by decide)) _
  have run := r97op
  refine ⟨_,?_,p98,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,⟨(r13).regKeep (by decide),(r14).regKeep (by decide),word97,(r16).regKeep (by decide)⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

theorem doReject (e : Loaded load a) :
    Follow a load (.reject) (.publish malformed) := by
  intro s state
  have p102 : At (a := a) load s 328 := state.pc
  have f := state.fixed
  obtain ⟨r102op,p103⟩ := one_addi e p102 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 306 rfl
  let u103 := regStep load.actualEntry 328 s 5 (BitVec.ofNat 64 (306))
  change At (a := a) load u103 332 at p103
  have word102 : HasWord u103 5 (BitVec.ofNat 64 (306)) := word_set (validReg _ (by decide)) _
  have run := r102op
  refine ⟨_,?_,p103,⟨(f.src).regKeep (by decide),(f.dst).regKeep (by decide),f.mem⟩,word102⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.OnCR.RISCV64
