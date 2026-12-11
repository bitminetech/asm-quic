import Expected.QuicSlotRVIntegration
import Proofs.QuicSlotRVRun
import Proofs.QuicSlotCall

noncomputable section
namespace Quic.Slot.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem byte_effects : BytesExpected := by
  intro m s a footprint scope t admitted complete
  obtain ⟨result, executed, _, store, _, _⟩ := run m s a footprint scope admitted
  have equal : t = result := (EStateM.Result.ok.inj (complete.symm.trans executed)).2
  rw [equal, store]
  exact ⟨patchWord_byte s a.physical (desired m a), patchWord_outside s a.physical (desired m a)⟩

private theorem word_from_bytes (s : RAMMachine) (base value : Word)
    (written : ∀ i, i < 8 → s.mem[(base + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8)) : physicalWord s base = value := by
  have byte (i : Nat) (hi : i < 8) : physicalByte s base i = value.extractLsb' (8 * i) 8 := by
    simp only [physicalByte, written i hi, Option.getD_some, BitVec.setWidth_ushiftRight_eq_extractLsb]
  simp only [physicalWord, byte 7 (by decide), byte 6 (by decide), byte 5 (by decide), byte 4 (by decide),
    byte 3 (by decide), byte 2 (by decide), byte 1 (by decide), byte 0 (by decide)]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem caller_continuation : CallerExpected := by
  intro load m s a footprint scope t kind stack physicalOf entry target admitted complete linked physical
  have output : physicalWord t (physicalOf a.output) = desired m a := by
    rw [physical]
    exact word_from_bytes _ _ _ (byte_effects m s a footprint scope t admitted complete).1
  obtain ⟨result, executed, _, _, _, returned, _⟩ := run m s a footprint scope admitted
  have equal : t = result := (EStateM.Result.ok.inj (complete.symm.trans executed)).2
  obtain ⟨site, member, edgeKind, edge, decoded, continued⟩ :=
    Registered.continued .linuxRV load _ _ kind _ _ _ _ _ _ _
      (fun virtual => physicalWord t (physicalOf virtual)) _ linked output
  exact ⟨site, member, edgeKind, (congrArg (fun u : RAMMachine => u.regs.get? .PC) equal).trans
    (returned.trans (congrArg some target)), edge, decoded, continued⟩

end Quic.Slot.RISCV64
