import Proofs.QuicNonceRISCV64Setup
noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem retire_initIndex (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 18))
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 20) .x13 (0#64 + 0)) := by
  let u := staging c s 18 2
  have effect := effect_initIndex u 0 (by rfl)
  have next : (put u .x13 (0#64 + 0)).regs.get? .nextPC = some (pcAt c 20) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 18 2 20 rfl]
  have step := retireCompressed c 18 (by decide) 0x4681 _ _ rfl rfl frame pc
    (decode_initIndex s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 18 2 20 rfl] using step

theorem retire_initShift (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 20))
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 24) .x14 (0#64 + 56)) := by
  let u := staging c s 20 4
  have effect := effect_initShift u 0 (by rfl)
  have next : (put u .x14 (0#64 + 56)).regs.get? .nextPC = some (pcAt c 24) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 20 4 24 rfl]
  have step := retireBase c 20 (by decide) 0x03800713 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_initShift s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 20 4 24 rfl] using step

theorem retire_startAddress (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 24))
    (a : Address) (ha : s.regs.get? .x12 = some a)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 28) .x15 (a + 4)) := by
  let u := staging c s 24 4
  have effect := effect_startAddress u a (read12 u a (by simpa [u, staging, read_put_other] using ha))
  have next : (put u .x15 (a + 4)).regs.get? .nextPC = some (pcAt c 28) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 24 4 28 rfl]
  have step := retireBase c 24 (by decide) 0x00460793 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_startAddress s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 24 4 28 rfl] using step

theorem retire_addIndex (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 28))
    (a : Address) (ha : s.regs.get? .x15 = some a)
    (b : Address) (hb : s.regs.get? .x13 = some b)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 30) .x15 (a + b)) := by
  let u := staging c s 28 2
  have effect := effect_addIndex u a b (read15 u a (by simpa [u, staging, read_put_other] using ha)) (read13 u b (by simpa [u, staging, read_put_other] using hb))
  have next : (put u .x15 (a + b)).regs.get? .nextPC = some (pcAt c 30) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 28 2 30 rfl]
  have step := retireCompressed c 28 (by decide) 0x97b6 _ _ rfl rfl frame pc
    (decode_addIndex s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 28 2 30 rfl] using step

theorem retire_selectByte (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 34))
    (a : Address) (ha : s.regs.get? .x5 = some a)
    (b : Address) (hb : s.regs.get? .x14 = some b)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 38) .x17 (a >>> (b.setWidth 6).toNat)) := by
  let u := staging c s 34 4
  have effect := effect_selectByte u a b (read5 u a (by simpa [u, staging, read_put_other] using ha)) (read14 u b (by simpa [u, staging, read_put_other] using hb))
  have next : (put u .x17 (a >>> (b.setWidth 6).toNat)).regs.get? .nextPC = some (pcAt c 38) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 34 4 38 rfl]
  have step := retireBase c 34 (by decide) 0x00e2d8b3 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_selectByte s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 34 4 38 rfl] using step

theorem retire_xorByte (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 38))
    (a : Address) (ha : s.regs.get? .x16 = some a)
    (b : Address) (hb : s.regs.get? .x17 = some b)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 42) .x16 (a ^^^ b)) := by
  let u := staging c s 38 4
  have effect := effect_xorByte u a b (read16 u a (by simpa [u, staging, read_put_other] using ha)) (read17 u b (by simpa [u, staging, read_put_other] using hb))
  have next : (put u .x16 (a ^^^ b)).regs.get? .nextPC = some (pcAt c 42) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 38 4 42 rfl]
  have step := retireBase c 38 (by decide) 0x01184833 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_xorByte s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 38 4 42 rfl] using step

theorem retire_increment (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 46))
    (a : Address) (ha : s.regs.get? .x13 = some a)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 48) .x13 (a + 1)) := by
  let u := staging c s 46 2
  have effect := effect_increment u a (read13 u a (by simpa [u, staging, read_put_other] using ha))
  have next : (put u .x13 (a + 1)).regs.get? .nextPC = some (pcAt c 48) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 46 2 48 rfl]
  have step := retireCompressed c 46 (by decide) 0x0685 _ _ rfl rfl frame pc
    (decode_increment s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 46 2 48 rfl] using step

theorem retire_decrement (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 48))
    (a : Address) (ha : s.regs.get? .x14 = some a)
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 50) .x14 (a + (-8))) := by
  let u := staging c s 48 2
  have effect := effect_decrement u a (read14 u a (by simpa [u, staging, read_put_other] using ha))
  have next : (put u .x14 (a + (-8))).regs.get? .nextPC = some (pcAt c 50) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 48 2 50 rfl]
  have step := retireCompressed c 48 (by decide) 0x1761 _ _ rfl rfl frame pc
    (decode_decrement s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 48 2 50 rfl] using step

theorem retire_clearStatus (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 54))
    : (retireFetched executeSite).run s = .ok true (advance s (pcAt c 56) .x10 (0#64 + 0)) := by
  let u := staging c s 54 2
  have effect := effect_clearStatus u 0 (by rfl)
  have next : (put u .x10 (0#64 + 0)).regs.get? .nextPC = some (pcAt c 56) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 54 2 56 rfl]
  have step := retireCompressed c 54 (by decide) 0x4501 _ _ rfl rfl frame pc
    (decode_clearStatus s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 54 2 56 rfl] using step

end Quic.Nonce.RISCV64
