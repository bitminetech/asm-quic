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

theorem doField (e : Loaded load a) {other : Bytes} {i z base v k d : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072)
    (h2 : two a.b.stop (wire a) other i k)
    (h3 : two a.b.stop (wire a) other (i+2) d) :
    Follow a load (.field i z base v) (if z < i+4+d then .reject else .skip i z base v k (i+4+d)) := by
  intro s state
  have p26 : At (a := a) load s 84 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r16⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 (i+4)) := state.regs
  have boundk := h2.1
  have readk := h2.2.1
  have smallk := pair_small (wire a) i
  rw [readk] at smallk
  have boundd := h3.1
  have readd := h3.2.1
  have smalld := pair_small (wire a) (i+2)
  rw [readd] at smalld
  obtain ⟨r26op,p27⟩ := one_add e p26 (by decide) (lhs := 10) (rhs := 11) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r11) rfl
  let u27 := regStep load.actualEntry 84 s 28 (ptr a.b (i))
  change At (a := a) load u27 88 at p27
  have word26 : HasWord u27 28 (ptr a.b (i)) := word_set (validReg _ (by decide)) _
  have ok27 : i < a.b.stop := by omega
  have addr27 : reg u27 .x28 = ptr a.b (i) := by
    have hw : HasWord u27 28 (ptr a.b (i)) := word26
    change u27.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r27op,p28⟩ := one_load1 e p27 (by decide) (src := 28) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word26) 0 rfl
    (ptr a.b (i)) (by change ptr a.b (i) + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok27)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u28 := regStep load.actualEntry 88 u27 15 ((mappedBytes (mapping a u27) (ptr a.b (i)) 1).zeroExtend 64)
  change At (a := a) load u28 92 at p28
  have word27 : HasWord u28 15 ((mappedBytes (mapping a u27) (ptr a.b (i)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p27.frame ok27] at word27
  obtain ⟨r28op,p29⟩ := one_slli e p28 (by decide) (src := 15) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word27) 8 rfl
  let u29 := regStep load.actualEntry 92 u28 15 (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u29 94 at p29
  have word28 : HasWord u29 15 (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok29 : i+1 < a.b.stop := by omega
  have addr29 : reg u29 .x28 = ptr a.b (i) := by
    have hw : HasWord u29 28 (ptr a.b (i)) := ((word26).regKeep (by decide)).regKeep (by decide)
    change u29.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r29op,p30⟩ := one_load1 e p29 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word26).regKeep (by decide)).regKeep (by decide)) 1 rfl
    (ptr a.b (i+1)) (by change ptr a.b (i) + 1#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok29)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u30 := regStep load.actualEntry 94 u29 6 ((mappedBytes (mapping a u29) (ptr a.b (i+1)) 1).zeroExtend 64)
  change At (a := a) load u30 98 at p30
  have word29 : HasWord u30 6 ((mappedBytes (mapping a u29) (ptr a.b (i+1)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p29.frame ok29] at word29
  obtain ⟨r30op,p31⟩ := one_add e p30 (by decide) (lhs := 15) (rhs := 6) (dst := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word28).regKeep (by decide)) (word29) rfl
  let u31 := regStep load.actualEntry 98 u30 15 ((((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64))
  change At (a := a) load u31 100 at p31
  have word30 : HasWord u31 15 ((((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join30 : (((wire a (i)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+1)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (k) :=
    (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readk)
  rw [join30] at word30
  obtain ⟨r31op,p32⟩ := one_add e p31 (by decide) (lhs := 10) (rhs := 11) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) ((((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u32 := regStep load.actualEntry 100 u31 28 (ptr a.b (i))
  change At (a := a) load u32 104 at p32
  have word31 : HasWord u32 28 (ptr a.b (i)) := word_set (validReg _ (by decide)) _
  have ok32 : i+2 < a.b.stop := by omega
  have addr32 : reg u32 .x28 = ptr a.b (i) := by
    have hw : HasWord u32 28 (ptr a.b (i)) := word31
    change u32.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r32op,p33⟩ := one_load1 e p32 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word31) 2 rfl
    (ptr a.b (i+2)) (by change ptr a.b (i) + 2#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok32)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u33 := regStep load.actualEntry 104 u32 17 ((mappedBytes (mapping a u32) (ptr a.b (i+2)) 1).zeroExtend 64)
  change At (a := a) load u33 108 at p33
  have word32 : HasWord u33 17 ((mappedBytes (mapping a u32) (ptr a.b (i+2)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p32.frame ok32] at word32
  obtain ⟨r33op,p34⟩ := one_slli e p33 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word32) 8 rfl
  let u34 := regStep load.actualEntry 108 u33 17 (((wire a (i+2)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u34 110 at p34
  have word33 : HasWord u34 17 (((wire a (i+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok34 : i+3 < a.b.stop := by omega
  have addr34 : reg u34 .x28 = ptr a.b (i) := by
    have hw : HasWord u34 28 (ptr a.b (i)) := ((word31).regKeep (by decide)).regKeep (by decide)
    change u34.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r34op,p35⟩ := one_load1 e p34 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word31).regKeep (by decide)).regKeep (by decide)) 3 rfl
    (ptr a.b (i+3)) (by change ptr a.b (i) + 3#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok34)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u35 := regStep load.actualEntry 110 u34 6 ((mappedBytes (mapping a u34) (ptr a.b (i+3)) 1).zeroExtend 64)
  change At (a := a) load u35 114 at p35
  have word34 : HasWord u35 6 ((mappedBytes (mapping a u34) (ptr a.b (i+3)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p34.frame ok34] at word34
  obtain ⟨r35op,p36⟩ := one_add e p35 (by decide) (lhs := 17) (rhs := 6) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word33).regKeep (by decide)) (word34) rfl
  let u36 := regStep load.actualEntry 114 u35 17 ((((wire a (i+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+3)).toBitVec.zeroExtend 64))
  change At (a := a) load u36 116 at p36
  have word35 : HasWord u36 17 ((((wire a (i+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+3)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join35 : (((wire a (i+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (i+3)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (d) :=
    (assemble (wire a) (i+2)).trans (congrArg (BitVec.ofNat 64) readd)
  rw [join35] at word35
  obtain ⟨r36op,p37⟩ := one_add e p36 (by decide) (lhs := 16) (rhs := 17) (dst := 16)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (((((((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (word35) rfl
  let u37 := regStep load.actualEntry 116 u36 16 (BitVec.ofNat 64 ((i+4)) + BitVec.ofNat 64 (d))
  change At (a := a) load u37 118 at p37
  have word36 : HasWord u37 16 (BitVec.ofNat 64 ((i+4)) + BitVec.ofNat 64 (d)) := word_set (validReg _ (by decide)) _
  have sum36 : BitVec.ofNat 64 ((i+4)) + BitVec.ofNat 64 (d) = BitVec.ofNat 64 (i+4+d) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum36] at word36
  have path := one_bltu e p37 (by decide) (lhs := 13) (rhs := 16) (target := 328)
    (210) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((((((((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (word36) rfl (pc_relative _ _ rfl) (by decide)
  simp only [decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : z < i+4+d
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r37op,p38⟩ := path
    have run := r26op.append (r27op.append (r28op.append (r29op.append (r30op.append (r31op.append (r32op.append (r33op.append (r34op.append (r35op.append (r36op.append (r37op)))))))))))
    refine ⟨_,?_,p38,⟨((((((((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,trivial⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr27,addr29,addr32,addr34,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r37op,p38⟩ := path
    have run := r26op.append (r27op.append (r28op.append (r29op.append (r30op.append (r31op.append (r32op.append (r33op.append (r34op.append (r35op.append (r36op.append (r37op)))))))))))
    refine ⟨_,?_,p38,⟨((((((((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨((((((((((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,((((((((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((word30).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(word36).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr27,addr29,addr32,addr34,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

end Quic.OnCR.RISCV64
