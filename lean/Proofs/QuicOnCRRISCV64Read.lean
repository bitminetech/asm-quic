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

theorem doContext (e : Loaded load a) {other : Bytes} {c : Nat}
    (h0 : one a.b.stop (wire a) other a.b.first c) :
    Follow a load (.context) (if c = 0 then .size c missing else .badContext c) := by
  intro s state
  have p3 : At (a := a) load s 8 := state.pc
  have f := state.fixed
  obtain ⟨r13,r11⟩ : HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first) := state.regs
  have boundc := h0.1
  have readc := h0.2.1
  have smallc := octet_small (wire a) a.b.first
  rw [readc] at smallc
  obtain ⟨r3op,p4⟩ := one_add e p3 (by decide) (lhs := 10) (rhs := 11) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r11) rfl
  let u4 := regStep load.actualEntry 8 s 28 (ptr a.b (a.b.first))
  change At (a := a) load u4 12 at p4
  have word3 : HasWord u4 28 (ptr a.b (a.b.first)) := word_set (validReg _ (by decide)) _
  have ok4 : a.b.first < a.b.stop := by omega
  have addr4 : reg u4 .x28 = ptr a.b (a.b.first) := by
    have hw : HasWord u4 28 (ptr a.b (a.b.first)) := word3
    change u4.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r4op,p5⟩ := one_load1 e p4 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word3) 0 rfl
    (ptr a.b (a.b.first)) (by change ptr a.b (a.b.first) + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok4)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u5 := regStep load.actualEntry 12 u4 17 ((mappedBytes (mapping a u4) (ptr a.b (a.b.first)) 1).zeroExtend 64)
  change At (a := a) load u5 16 at p5
  have word4 : HasWord u5 17 ((mappedBytes (mapping a u4) (ptr a.b (a.b.first)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p4.frame ok4,widen,readc] at word4
  obtain ⟨r5op,p6⟩ := one_addi e p5 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 365 rfl
  let u6 := regStep load.actualEntry 16 u5 5 (BitVec.ofNat 64 (365))
  change At (a := a) load u6 20 at p6
  have word5 : HasWord u6 5 (BitVec.ofNat 64 (365)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p6 (by decide) (lhs := 17) (rhs := 0) (target := 28)
    .eq (8) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) ((word4).regKeep (by decide)) (rfl) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,BitVec.toNat_zero,decide_eq_true_eq] at path
  rw [value (by omega)] at path
  by_cases b : c = 0
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r6op,p7⟩ := path
    have run := r3op.append (r4op.append (r5op.append (r6op)))
    refine ⟨_,?_,p7,⟨((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨((word4).regKeep (by decide)).jump,(word5).jump,((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr4,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r6op,p7⟩ := path
    have run := r3op.append (r4op.append (r5op.append (r6op)))
    refine ⟨_,?_,p7,⟨((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨((word4).regKeep (by decide)).skip,((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr4,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

theorem doLength (e : Loaded load a) {other : Bytes} {i base v h : Nat}
    (h0 : base ≤ 131072)
    (h1 : a.b.stop ≤ 131072)
    (h2 : two a.b.stop (wire a) other i h) :
    Follow a load (.length i base v) (if a.b.stop < base+h then .reject else .exactLen base (base+h) v) := by
  intro s state
  have p12 : At (a := a) load s 40 := state.pc
  have f := state.fixed
  obtain ⟨r11,r14,r5,r13⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) := state.regs
  have boundh := h2.1
  have readh := h2.2.1
  have smallh := pair_small (wire a) i
  rw [readh] at smallh
  obtain ⟨r12op,p13⟩ := one_add e p12 (by decide) (lhs := 10) (rhs := 11) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r11) rfl
  let u13 := regStep load.actualEntry 40 s 28 (ptr a.b (i))
  change At (a := a) load u13 44 at p13
  have word12 : HasWord u13 28 (ptr a.b (i)) := word_set (validReg _ (by decide)) _
  have ok13 : i < a.b.stop := by omega
  have addr13 : reg u13 .x28 = ptr a.b (i) := by
    have hw : HasWord u13 28 (ptr a.b (i)) := word12
    change u13.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r13op,p14⟩ := one_load1 e p13 (by decide) (src := 28) (dst := 16)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word12) 0 rfl
    (ptr a.b (i)) (by change ptr a.b (i) + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok13)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u14 := regStep load.actualEntry 44 u13 16 ((mappedBytes (mapping a u13) (ptr a.b (i)) 1).zeroExtend 64)
  change At (a := a) load u14 48 at p14
  have word13 : HasWord u14 16 ((mappedBytes (mapping a u13) (ptr a.b (i)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p13.frame ok13] at word13
  obtain ⟨r14op,p15⟩ := one_slli e p14 (by decide) (src := 16) (dst := 16)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word13) 8 rfl
  let u15 := regStep load.actualEntry 48 u14 16 (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u15 50 at p15
  have word14 : HasWord u15 16 (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok15 : i+1 < a.b.stop := by omega
  have addr15 : reg u15 .x28 = ptr a.b (i) := by
    have hw : HasWord u15 28 (ptr a.b (i)) := ((word12).regKeep (by decide)).regKeep (by decide)
    change u15.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r15op,p16⟩ := one_load1 e p15 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word12).regKeep (by decide)).regKeep (by decide)) 1 rfl
    (ptr a.b (i+1)) (by change ptr a.b (i) + 1#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok15)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u16 := regStep load.actualEntry 50 u15 6 ((mappedBytes (mapping a u15) (ptr a.b (i+1)) 1).zeroExtend 64)
  change At (a := a) load u16 54 at p16
  have word15 : HasWord u16 6 ((mappedBytes (mapping a u15) (ptr a.b (i+1)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p15.frame ok15] at word15
  obtain ⟨r16op,p17⟩ := one_add e p16 (by decide) (lhs := 16) (rhs := 6) (dst := 16)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word14).regKeep (by decide)) (word15) rfl
  let u17 := regStep load.actualEntry 54 u16 16 ((((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64))
  change At (a := a) load u17 56 at p17
  have word16 : HasWord u17 16 ((((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join16 : (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (h) :=
    (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readh)
  rw [join16] at word16
  obtain ⟨r17op,p18⟩ := one_add e p17 (by decide) (lhs := 16) (rhs := 14) (dst := 16)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (word16) ((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u18 := regStep load.actualEntry 56 u17 16 (BitVec.ofNat 64 (h) + BitVec.ofNat 64 (base))
  change At (a := a) load u18 58 at p18
  have word17 : HasWord u18 16 (BitVec.ofNat 64 (h) + BitVec.ofNat 64 (base)) := word_set (validReg _ (by decide)) _
  have sum17 : BitVec.ofNat 64 (h) + BitVec.ofNat 64 (base) = BitVec.ofNat 64 (base+h) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum17] at word17
  have path := one_bltu e p18 (by decide) (lhs := 13) (rhs := 16) (target := 328)
    (270) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (word17) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : a.b.stop < base+h
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r18op,p19⟩ := path
    have run := r12op.append (r13op.append (r14op.append (r15op.append (r16op.append (r17op.append (r18op))))))
    refine ⟨_,?_,p19,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr13,addr15,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r18op,p19⟩ := path
    have run := r12op.append (r13op.append (r14op.append (r15op.append (r16op.append (r17op.append (r18op))))))
    refine ⟨_,?_,p19,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨(((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(word17).skip,(((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr13,addr15,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

theorem doPrior (e : Loaded load a) {other : Bytes} {i z base v k n p u : Nat}
    (h0 : k ≤ 131072)
    (h1 : two a.b.stop (wire a) other p u) :
    Follow a load (.prior i z base v k n p) (if u = k then .duplicate z base n else .past i z base v k n p) := by
  intro s state
  have p42 : At (a := a) load s 136 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16,r7⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) := state.regs
  have boundu := h1.1
  have readu := h1.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  obtain ⟨r42op,p43⟩ := one_add e p42 (by decide) (lhs := 10) (rhs := 7) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r7) rfl
  let u43 := regStep load.actualEntry 136 s 28 (ptr a.b (p))
  change At (a := a) load u43 140 at p43
  have word42 : HasWord u43 28 (ptr a.b (p)) := word_set (validReg _ (by decide)) _
  have ok43 : p < a.b.stop := by omega
  have addr43 : reg u43 .x28 = ptr a.b (p) := by
    have hw : HasWord u43 28 (ptr a.b (p)) := word42
    change u43.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r43op,p44⟩ := one_load1 e p43 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word42) 0 rfl
    (ptr a.b (p)) (by change ptr a.b (p) + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok43)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u44 := regStep load.actualEntry 140 u43 17 ((mappedBytes (mapping a u43) (ptr a.b (p)) 1).zeroExtend 64)
  change At (a := a) load u44 144 at p44
  have word43 : HasWord u44 17 ((mappedBytes (mapping a u43) (ptr a.b (p)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p43.frame ok43] at word43
  obtain ⟨r44op,p45⟩ := one_slli e p44 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word43) 8 rfl
  let u45 := regStep load.actualEntry 144 u44 17 (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u45 146 at p45
  have word44 : HasWord u45 17 (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok45 : p+1 < a.b.stop := by omega
  have addr45 : reg u45 .x28 = ptr a.b (p) := by
    have hw : HasWord u45 28 (ptr a.b (p)) := ((word42).regKeep (by decide)).regKeep (by decide)
    change u45.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r45op,p46⟩ := one_load1 e p45 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word42).regKeep (by decide)).regKeep (by decide)) 1 rfl
    (ptr a.b (p+1)) (by change ptr a.b (p) + 1#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok45)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u46 := regStep load.actualEntry 146 u45 6 ((mappedBytes (mapping a u45) (ptr a.b (p+1)) 1).zeroExtend 64)
  change At (a := a) load u46 150 at p46
  have word45 : HasWord u46 6 ((mappedBytes (mapping a u45) (ptr a.b (p+1)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p45.frame ok45] at word45
  obtain ⟨r46op,p47⟩ := one_add e p46 (by decide) (lhs := 17) (rhs := 6) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word44).regKeep (by decide)) (word45) rfl
  let u47 := regStep load.actualEntry 150 u46 17 ((((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64))
  change At (a := a) load u47 152 at p47
  have word46 : HasWord u47 17 ((((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join46 : (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (u) :=
    (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  rw [join46] at word46
  have path := one_branch e p47 (by decide) (lhs := 17) (rhs := 15) (target := 314)
    .eq (162) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word46) ((((((r15).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : u = k
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r47op,p48⟩ := path
    have run := r42op.append (r43op.append (r44op.append (r45op.append (r46op.append (r47op)))))
    refine ⟨_,?_,p48,⟨((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr43,addr45,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r47op,p48⟩ := path
    have run := r42op.append (r43op.append (r44op.append (r45op.append (r46op.append (r47op)))))
    refine ⟨_,?_,p48,⟨((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨((((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r15).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((r7).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr43,addr45,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

end Quic.OnCR.RISCV64
