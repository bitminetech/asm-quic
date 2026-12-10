import Models.QuicTlsHashARM64
namespace Quic.TlsHash.ARM64
open Arm64

private theorem add_with_carry_clear (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).toNat % 2 ^ 64) = (a + b).toNat
  simp only [BitVec.zero_add, BitVec.toNat_add, BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm b.toNat a.toNat]

theorem add_imm (base : BitVec 64) (s : State) (dst src : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  rw [add_with_carry_clear]

theorem call_first (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s =
      (s.writeReg64 .x1 (s.readReg64 .x0 + 616)).advancePC := by
  rw [add_imm]
  rfl

theorem call_second (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) s =
      (s.writeReg64 .x0 (s.readReg64 .x0 + 704)).advancePC := by
  rw [add_imm]
  rfl

theorem call_branch (base : BitVec 64) (s : State) :
    (program base).evalInst (.bl 0x8dcc) s =
      (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + 0x8dcc) := by rfl

theorem call_decode :
  decode words[7]! = some (.addSubImm .W64 .ADD .x1 .x0 616 false) ∧
  decode words[8]! = some (.addSubImm .W64 .ADD .x0 .x0 704 false) ∧
  decode words[9]! = some (.bl 0x8dcc) := by decide +kernel

def staged (s : State) : State :=
  ((s.writeReg64 .x1 (s.readReg64 .x0 + 616)).advancePC.writeReg64 .x0
    (s.readReg64 .x0 + 704)).advancePC

theorem staged_x1 (s : State) : (staged s).readReg64 .x1 = s.readReg64 .x0 + 616 := by
  simp [staged, State.advancePC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write]

theorem staged_x0 (s : State) : (staged s).readReg64 .x0 = s.readReg64 .x0 + 704 := by
  simp [staged, State.advancePC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write]

def callState (base : BitVec 64) (s : State) : State :=
 let p := program base
 let a := p.evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s
 let b := p.evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) a
 p.evalInst (.bl 0x8dcc) b

theorem call_shape (base : BitVec 64) (s : State) :
    callState base s = ((staged s).writeReg64 .lr ((staged s).pc + 4)).setPC
      ((staged s).pc + 0x8dcc) := by
  unfold callState
  dsimp only
  rw [call_first, call_second, call_branch]
  have keep : ((s.writeReg64 .x1 (s.readReg64 .x0 + 616)).advancePC).readReg64 .x0 = s.readReg64 .x0 := by
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  rw [keep]
  rfl

theorem branch_target (base : BitVec 64) (s : State) (h : s.pc = base + 28) :
    (callState base s).pc = base + 0x8df0 ∧
    (callState base s).readReg64 .lr = base + 40 ∧
    (callState base s).readReg64 .x0 = s.readReg64 .x0 + 704 ∧
    (callState base s).readReg64 .x1 = s.readReg64 .x0 + 616 := by
  rw [call_shape]
  simp [staged, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, h, BitVec.add_assoc]

def relocatedCall (base delta : BitVec 64) (s : State) : State :=
 let p := program base
 let a := p.evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s
 let b := p.evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) a
 p.evalInst (.bl delta) b

theorem relocated_shape (base delta : BitVec 64) (s : State) :
    relocatedCall base delta s = ((staged s).writeReg64 .lr ((staged s).pc + 4)).setPC
      ((staged s).pc + delta) := by
  unfold relocatedCall
  dsimp only
  rw [call_first, call_second]
  have keep : ((s.writeReg64 .x1 (s.readReg64 .x0 + 616)).advancePC).readReg64 .x0 = s.readReg64 .x0 := by
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  rw [keep]
  rfl

theorem relocated_target (base delta : BitVec 64) (s : State) (h : s.pc = base + 28) :
    (relocatedCall base delta s).pc = base + 36 + delta ∧
    (relocatedCall base delta s).readReg64 .lr = base + 40 ∧
    (relocatedCall base delta s).readReg64 .x0 = s.readReg64 .x0 + 704 ∧
    (relocatedCall base delta s).readReg64 .x1 = s.readReg64 .x0 + 616 := by
  rw [relocated_shape]
  simp [staged, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, h, BitVec.add_assoc]

theorem relocated_preconditions (base delta : BitVec 64) (s : State) (h : ReadyBeforeCall s) :
    ShaEntry (relocatedCall base delta s) := by
  rw [relocated_shape]
  simpa [ReadyBeforeCall, ShaEntry, staged, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write] using h


theorem crypto_result (base delta : BitVec 64) (s t : State)
    (h : ShaReturn (relocatedCall base delta s) t) :
    t.readReg64 .x0 = 0 ∧
    ∀ i, i < 32 → UInt8.ofNat (t.mem.read8 (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
      (digest s.mem (s.readReg64 .x0 + 704 + 24)
       (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  rw [relocated_shape] at h
  simpa [ShaReturn, staged, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write] using And.intro h.2.2.2.1 h.2.2.2.2.1

theorem conditional_crypto_call (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (ready : ReadyBeforeCall s) (pc : s.pc = base + 28)
    (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, run (relocatedCall base delta s) t ∧
      t.readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat (t.mem.read8 (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  have pre := relocated_preconditions base delta s ready
  have target := (relocated_target base delta s pc).1
  obtain ⟨t, run, post⟩ := contract _ target pre
  exact ⟨t, run, crypto_result base delta s t post⟩

/-- The BL encoding observed in the Linux ARM64 3ec5674 development runner. -/
theorem integrated_call_decode : decode 0x94002397 = some (.bl 0x8e5c) := by decide +kernel


/-- The BL encoding observed in the Windows ARM64 3ec5674 development runner. -/
theorem windows_call_decode : decode 0x97ffd4d7 = some (.bl (-0xaca4 : BitVec 64)) := by decide +kernel
end Quic.TlsHash.ARM64
