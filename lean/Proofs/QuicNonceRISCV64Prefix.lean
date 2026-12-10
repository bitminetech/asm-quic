import Proofs.QuicNonceRISCV64Path

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def initial0 (c : Context) := c.p.entry
def initial1 (c : Context) := advance (initial0 c) (pcAt c 2) .x13 (lowIV c)
def initial2 (c : Context) := advance (initial1 c) (pcAt c 6) .x14 ((highIV c).zeroExtend 64)
def initial3 (c : Context) := advance (initial2 c) (pcAt c 10) .x5 (packetNumber c)
def initial4 (c : Context) := afterWrite (patchWord (initial3 c) c.p.physical (lowIV c)) (pcAt c 12)
def initial5 (c : Context) := afterWrite (patch32 (initial4 c) (c.p.physical + 8)
  (((highIV c).zeroExtend 64).setWidth 32)) (pcAt c 14)
def initial6 (c : Context) := afterWrite (patch32 (initial5 c) (c.p.physical + 12) 0) (pcAt c 18)
def initial7 (c : Context) := advance (initial6 c) (pcAt c 20) .x13 0
def initial8 (c : Context) := advance (initial7 c) (pcAt c 24) .x14 56

def initialStates (c : Context) : List RAMMachine :=
  [initial0 c, initial1 c, initial2 c, initial3 c, initial4 c, initial5 c, initial6 c, initial7 c]

theorem shiftedPhysical (c : Context) (d i : Nat) :
    (c.p.physical + BitVec.ofNat 64 d) + BitVec.ofNat 64 i = physicalAt c (d + i) := by
  rw [physicalAt, BitVec.add_assoc, BitVec.ofNat_add]

theorem initialPath (c : Context) : Path c.p.entry (initialStates c) (initial8 c) ∧
    footprint c (initial8 c) := by
  have f0 : footprint c (initial0 c) := frame_refl _ _
  have f1 : footprint c (initial1 c) := frameAdvance c f0 _ _ _ (by simp [ScratchRegister])
  have f2 : footprint c (initial2 c) := frameAdvance c f1 _ _ _ (by simp [ScratchRegister])
  have f3 : footprint c (initial3 c) := frameAdvance c f2 _ _ _ (by simp [ScratchRegister])
  have f4 : footprint c (initial4 c) := frameAfterWrite c
    (frame_trans f3 (frame_patchWord _ _ _ _ (fun i hi => c.separate i (by omega)))) _
  have f5 : footprint c (initial5 c) := frameAfterWrite c
    (frame_trans f4 (patch32Frame _ _ _ _ (fun i hi => by
      change ¬c.footprint ((c.p.physical + BitVec.ofNat 64 8) + BitVec.ofNat 64 i).toNat
      rw [shiftedPhysical]; exact c.separate (8 + i) (by omega)))) _
  have f6 : footprint c (initial6 c) := frameAfterWrite c
    (frame_trans f5 (patch32Frame _ _ _ _ (fun i hi => by
      change ¬c.footprint ((c.p.physical + BitVec.ofNat 64 12) + BitVec.ofNat 64 i).toNat
      rw [shiftedPhysical]; exact c.separate (12 + i) (by omega)))) _
  have f7 : footprint c (initial7 c) := frameAdvance c f6 _ _ _ (by simp [ScratchRegister])
  have f8 : footprint c (initial8 c) := frameAdvance c f7 _ _ _ (by simp [ScratchRegister])
  refine ⟨?_, f8⟩
  unfold initialStates
  refine .cons (executeIVLow c f0 (by simpa [initial0, pcAt] using c.pc) c.keysReg) ?_
  refine .cons (executeIVHigh c f1 (by simp)
    (by simpa [initial1, initial0] using c.keysReg)) ?_
  refine .cons (executeNumber c f2 (by simp)
    (by simpa [initial2, initial1, initial0] using c.numberReg)) ?_
  refine .cons (retire_storeIVLow c f3 (by simp)
    (by simpa [initial3, initial2, initial1, initial0] using c.outputReg)
    (by simp)) ?_
  refine .cons (retire_storeIVHigh c f4 (by simp)
    (by simpa [initial4, initial3, initial2, initial1, initial0] using c.outputReg)
    (by simp)) ?_
  refine .cons (retire_storePadding c f5 (by simp)
    (by simpa [initial5, initial4, initial3, initial2, initial1, initial0] using c.outputReg)) ?_
  refine .cons (retire_initIndex c f6 (by simp)) ?_
  exact .cons (retire_initShift c f7 (by simp)) (.nil _)

end Quic.Nonce.RISCV64
