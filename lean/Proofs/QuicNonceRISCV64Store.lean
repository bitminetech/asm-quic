import Proofs.QuicNonceRISCV64Setup
noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev r : BitVec 5 → regidx := .Regidx

def afterWrite (s : RAMMachine) (next : Address) := put (put s .nextPC next) .PC next

theorem frameAfterWrite (c : Context) {s : RAMMachine} (frame : footprint c s) (next : Address) :
    footprint c (afterWrite s next) := by
  exact frame_trans (frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))

theorem retire_storeIVLow (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 10))
    (output : s.regs.get? .x12 = some c.p.output)
    (data : s.regs.get? .x13 = some (lowIV c)) :
    (retireFetched executeSite).run s =
      .ok true (afterWrite (patchWord s c.p.physical (lowIV c)) (pcAt c 12)) := by
  let u := staging c s 10 2
  have protectedStage := stageFrame c frame 10 2
  have ram := c.wordPlatform.transport _ _ _ _ protectedStage c.initialWord
  have out := read12 u c.p.output (by simpa [u, staging, read_put_other] using output)
  have payload := read13 u (lowIV c) (by simpa [u, staging, read_put_other] using data)
  have effect := effect_storeIVLow u _ _ payload (registerWordWrite _ out ram c.outputAligned)
  have next : (patchWord u c.p.physical (lowIV c)).regs.get? .nextPC = some (pcAt c 12) := by
    change u.regs.get? .nextPC = _
    simp [u, staging, read_put, pcSucceed c 10 2 12 rfl]
  have step := retireCompressed c 10 (by decide) 0xe214 _ _ rfl rfl frame pc
    (decode_storeIVLow s (compressedEnabled c frame)) effect next
  simpa only [afterWrite, u, staging, pcSucceed c 10 2 12 rfl] using step

theorem retire_storeIVHigh (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 12))
    (output : s.regs.get? .x12 = some c.p.output)
    (data : s.regs.get? .x14 = some ((highIV c).zeroExtend 64)) :
    (retireFetched executeSite).run s = .ok true
      (afterWrite (patch32 s (c.p.physical + 8) (((highIV c).zeroExtend 64).setWidth 32)) (pcAt c 14)) := by
  let u := staging c s 12 2
  have ram := c.write32 u 8 (Or.inl rfl) (stageFrame c frame 12 2)
  have out := read12 u c.p.output (by simpa [u, staging, read_put_other] using output)
  have payload : (rX_bits (r 14)).run u = .ok ((highIV c).zeroExtend 64) u := read14 u ((highIV c).zeroExtend 64) (by simpa [u, staging, read_put_other] using data)
  have al := alignedOffset c.p.output 8 4 (by have h := c.outputAligned; omega)
    (by decide) (by decide)
  have write := registerWidth4Write (r 12) out ram al (((highIV c).zeroExtend 64).setWidth 32)
  have effect := effect_storeIVHigh u _ _ payload write
  have next : (patch32 u (c.p.physical + 8) (((highIV c).zeroExtend 64).setWidth 32)).regs.get? .nextPC = some (pcAt c 14) := by
    change u.regs.get? .nextPC = _
    simp [u, staging, read_put, pcSucceed c 12 2 14 rfl]
  have step := retireCompressed c 12 (by decide) 0xc618 _ _ rfl rfl frame pc
    (decode_storeIVHigh s (compressedEnabled c frame)) effect next
  simpa only [afterWrite, u, staging, pcSucceed c 12 2 14 rfl] using step

theorem retire_storePadding (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 14))
    (output : s.regs.get? .x12 = some c.p.output) :
    (retireFetched executeSite).run s = .ok true
      (afterWrite (patch32 s (c.p.physical + 12) ((0#64).setWidth 32)) (pcAt c 18)) := by
  let u := staging c s 14 4
  have ram := c.write32 u 12 (Or.inr rfl) (stageFrame c frame 14 4)
  have out := read12 u c.p.output (by simpa [u, staging, read_put_other] using output)
  have payload : (rX_bits (r 0)).run u = .ok (0#64) u := by rfl
  have al := alignedOffset c.p.output 12 4 (by have h := c.outputAligned; omega)
    (by decide) (by decide)
  have write := registerWidth4Write (r 12) out ram al ((0#64).setWidth 32)
  have effect := effect_storePadding u _ _ payload write
  have next : (patch32 u (c.p.physical + 12) ((0#64).setWidth 32)).regs.get? .nextPC = some (pcAt c 18) := by
    change u.regs.get? .nextPC = _
    simp [u, staging, read_put, pcSucceed c 14 4 18 rfl]
  have step := retireBase c 14 (by decide) 0x00062623 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_storePadding s (noLanding c frame)) effect next
  simpa only [afterWrite, u, staging, pcSucceed c 14 4 18 rfl] using step

end Quic.Nonce.RISCV64
