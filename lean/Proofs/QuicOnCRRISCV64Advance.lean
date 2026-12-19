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

theorem doPast (e : Loaded load a) {other : Bytes} {i z base v k n p d : Nat}
    (h0 : two a.b.stop (wire a) other (p+2) d) :
    Follow a load (.past i z base v k n p) (.scan i z base v k n (p+4+d)) := by
  intro s state
  have p48 : At (a := a) load s 156 := state.pc
  have f := state.fixed
  obtain ⟨r11,r13,r14,r5,r15,r16,r7⟩ : HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) := state.regs
  have boundd := h0.1
  have readd := h0.2.1
  have smalld := pair_small (wire a) (p+2)
  rw [readd] at smalld
  obtain ⟨r48op,p49⟩ := one_add e p48 (by decide) (lhs := 10) (rhs := 7) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r7) rfl
  let u49 := regStep load.actualEntry 156 s 28 (ptr a.b (p))
  change At (a := a) load u49 160 at p49
  have word48 : HasWord u49 28 (ptr a.b (p)) := word_set (validReg _ (by decide)) _
  have ok49 : p+2 < a.b.stop := by omega
  have addr49 : reg u49 .x28 = ptr a.b (p) := by
    have hw : HasWord u49 28 (ptr a.b (p)) := word48
    change u49.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r49op,p50⟩ := one_load1 e p49 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word48) 2 rfl
    (ptr a.b (p+2)) (by change ptr a.b (p) + 2#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok49)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u50 := regStep load.actualEntry 160 u49 17 ((mappedBytes (mapping a u49) (ptr a.b (p+2)) 1).zeroExtend 64)
  change At (a := a) load u50 164 at p50
  have word49 : HasWord u50 17 ((mappedBytes (mapping a u49) (ptr a.b (p+2)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p49.frame ok49] at word49
  obtain ⟨r50op,p51⟩ := one_slli e p50 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word49) 8 rfl
  let u51 := regStep load.actualEntry 164 u50 17 (((wire a (p+2)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u51 166 at p51
  have word50 : HasWord u51 17 (((wire a (p+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok51 : p+3 < a.b.stop := by omega
  have addr51 : reg u51 .x28 = ptr a.b (p) := by
    have hw : HasWord u51 28 (ptr a.b (p)) := ((word48).regKeep (by decide)).regKeep (by decide)
    change u51.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r51op,p52⟩ := one_load1 e p51 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word48).regKeep (by decide)).regKeep (by decide)) 3 rfl
    (ptr a.b (p+3)) (by change ptr a.b (p) + 3#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok51)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u52 := regStep load.actualEntry 166 u51 6 ((mappedBytes (mapping a u51) (ptr a.b (p+3)) 1).zeroExtend 64)
  change At (a := a) load u52 170 at p52
  have word51 : HasWord u52 6 ((mappedBytes (mapping a u51) (ptr a.b (p+3)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p51.frame ok51] at word51
  obtain ⟨r52op,p53⟩ := one_add e p52 (by decide) (lhs := 17) (rhs := 6) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word50).regKeep (by decide)) (word51) rfl
  let u53 := regStep load.actualEntry 170 u52 17 ((((wire a (p+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+3)).toBitVec.zeroExtend 64))
  change At (a := a) load u53 172 at p53
  have word52 : HasWord u53 17 ((((wire a (p+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+3)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join52 : (((wire a (p+2)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+3)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (d) :=
    (assemble (wire a) (p+2)).trans (congrArg (BitVec.ofNat 64) readd)
  rw [join52] at word52
  obtain ⟨r53op,p54⟩ := one_add e p53 (by decide) (lhs := 7) (rhs := 17) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((((((r7).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (word52) rfl
  let u54 := regStep load.actualEntry 172 u53 7 (BitVec.ofNat 64 (p) + BitVec.ofNat 64 (d))
  change At (a := a) load u54 174 at p54
  have word53 : HasWord u54 7 (BitVec.ofNat 64 (p) + BitVec.ofNat 64 (d)) := word_set (validReg _ (by decide)) _
  have sum53 : BitVec.ofNat 64 (p) + BitVec.ofNat 64 (d) = BitVec.ofNat 64 (p+d) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum53] at word53
  obtain ⟨r54op,p55⟩ := one_addi e p54 (by decide) (src := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word53) 4 rfl
  let u55 := regStep load.actualEntry 174 u54 7 (BitVec.ofNat 64 (p+d) + BitVec.ofNat 64 (4))
  change At (a := a) load u55 176 at p55
  have word54 : HasWord u55 7 (BitVec.ofNat 64 (p+d) + BitVec.ofNat 64 (4)) := word_set (validReg _ (by decide)) _
  have sum54 : BitVec.ofNat 64 (p+d) + BitVec.ofNat 64 (4) = BitVec.ofNat 64 (p+4+d) := by
    simp only [BitVec.ofNat_add] <;> ac_rfl
  rw [sum54] at word54
  obtain ⟨r55op,p56⟩ := one_jal e p55 (by decide) (dest := 132) (-44) rfl (pc_relative _ _ rfl) (by decide)
  have run := r48op.append (r49op.append (r50op.append (r51op.append (r52op.append (r53op.append (r54op.append (r55op)))))))
  refine ⟨_,?_,p56,⟨((((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨((((((((r11).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r15).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,((((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(word54).jump⟩⟩
  simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr49,addr51,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

theorem doScheme (e : Loaded load a) {other : Bytes} {z base n p u : Nat}
    (h0 : two a.b.stop (wire a) other p u) :
    Follow a load (.scheme z base n p) (if u = 1027 then .found z base n else .more z base n p) := by
  intro s state
  have p85 : At (a := a) load s 278 := state.pc
  have f := state.fixed
  obtain ⟨r13,r14,r16,r7,r5⟩ : HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch) := state.regs
  have boundu := h0.1
  have readu := h0.2.1
  have smallu := pair_small (wire a) p
  rw [readu] at smallu
  obtain ⟨r85op,p86⟩ := one_add e p85 (by decide) (lhs := 10) (rhs := 7) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (f.src) (r7) rfl
  let u86 := regStep load.actualEntry 278 s 28 (ptr a.b (p))
  change At (a := a) load u86 282 at p86
  have word85 : HasWord u86 28 (ptr a.b (p)) := word_set (validReg _ (by decide)) _
  have ok86 : p < a.b.stop := by omega
  have addr86 : reg u86 .x28 = ptr a.b (p) := by
    have hw : HasWord u86 28 (ptr a.b (p)) := word85
    change u86.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r86op,p87⟩ := one_load1 e p86 (by decide) (src := 28) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (word85) 0 rfl
    (ptr a.b (p)) (by change ptr a.b (p) + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok86)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u87 := regStep load.actualEntry 282 u86 17 ((mappedBytes (mapping a u86) (ptr a.b (p)) 1).zeroExtend 64)
  change At (a := a) load u87 286 at p87
  have word86 : HasWord u87 17 ((mappedBytes (mapping a u86) (ptr a.b (p)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p86.frame ok86] at word86
  obtain ⟨r87op,p88⟩ := one_slli e p87 (by decide) (src := 17) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (word86) 8 rfl
  let u88 := regStep load.actualEntry 286 u87 17 (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat))
  change At (a := a) load u88 288 at p88
  have word87 : HasWord u88 17 (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  have ok88 : p+1 < a.b.stop := by omega
  have addr88 : reg u88 .x28 = ptr a.b (p) := by
    have hw : HasWord u88 28 (ptr a.b (p)) := ((word85).regKeep (by decide)).regKeep (by decide)
    change u88.regs.get? .x28 = some _ at hw
    simp [reg,hw]; rfl
  obtain ⟨r88op,p89⟩ := one_load1 e p88 (by decide) (src := 28) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((word85).regKeep (by decide)).regKeep (by decide)) 1 rfl
    (ptr a.b (p+1)) (by change ptr a.b (p) + 1#64 = _; simp only [ptr,BitVec.ofNat_add,BitVec.add_assoc])
    ⟨.inl rfl,Nat.mod_one _,.inr (payload e ok88)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u89 := regStep load.actualEntry 288 u88 6 ((mappedBytes (mapping a u88) (ptr a.b (p+1)) 1).zeroExtend 64)
  change At (a := a) load u89 292 at p89
  have word88 : HasWord u89 6 ((mappedBytes (mapping a u88) (ptr a.b (p+1)) 1).zeroExtend 64) := word_set (validReg _ (by decide)) _
  rw [getByte e p88.frame ok88] at word88
  obtain ⟨r89op,p90⟩ := one_add e p89 (by decide) (lhs := 17) (rhs := 6) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((word87).regKeep (by decide)) (word88) rfl
  let u90 := regStep load.actualEntry 292 u89 17 ((((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64))
  change At (a := a) load u90 294 at p90
  have word89 : HasWord u90 17 ((((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64)) := word_set (validReg _ (by decide)) _
  have join89 : (((wire a (p)).toBitVec.zeroExtend 64) <<< (8 : Nat)) + ((wire a (p+1)).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (u) :=
    (assemble (wire a) (p)).trans (congrArg (BitVec.ofNat 64) readu)
  rw [join89] at word89
  obtain ⟨r90op,p91⟩ := one_addi e p90 (by decide) (src := 0) (dst := 30)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1027 rfl
  let u91 := regStep load.actualEntry 294 u90 30 (BitVec.ofNat 64 (1027))
  change At (a := a) load u91 298 at p91
  have word90 : HasWord u91 30 (BitVec.ofNat 64 (1027)) := word_set (validReg _ (by decide)) _
  have path := one_branch e p91 (by decide) (lhs := 17) (rhs := 30) (target := 310)
    .eq (12) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((word89).regKeep (by decide)) (word90) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,same,decide_eq_true_eq] at path
  rw [value (by omega),value (by omega)] at path
  by_cases b : u = 1027
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r91op,p92⟩ := path
    have run := r85op.append (r86op.append (r87op.append (r88op.append (r89op.append (r90op.append (r91op))))))
    refine ⟨_,?_,p92,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,f.mem⟩,⟨(((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,(((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr86,addr88,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r91op,p92⟩ := path
    have run := r85op.append (r86op.append (r87op.append (r88op.append (r89op.append (r90op.append (r91op))))))
    refine ⟨_,?_,p92,⟨(((((((f.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((f.dst).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,f.mem⟩,⟨(((((((r13).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r14).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r16).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r7).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip,(((((((r5).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip⟩⟩
    simpa only [observe,events,e.entry,e.width,List.cons_append,List.nil_append,addr86,addr88,ptr,BitVec.ofNat_add,BitVec.add_assoc] using run

end Quic.OnCR.RISCV64
