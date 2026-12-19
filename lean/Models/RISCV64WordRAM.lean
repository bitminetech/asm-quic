import Models.RISCV64LinuxRAM
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.RISCV64.WordRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- An eight-byte little-endian store to the ordinary physical RAM view. -/
def patchWord (s : RAMMachine) (physical value : Address) : RAMMachine :=
  (List.range 8).foldl
    (fun m i => patchRAM m (physical + BitVec.ofNat 64 i)
      ((value >>> (8 * i)).setWidth 8)) s

/-- Explicit platform write lease, adapted from the pinned sibling
Discv5BucketRISCV64RAM adapter. Translation and physical PMA are assumptions
about the platform, not properties of arbitrary virtual memory. -/
structure OrdinaryWordWrite (s : RAMMachine) (address physical : Address) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 8 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : Address,
    (mem_write_value (.Physaddr physical) 8 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWord s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s
/-- Platform transport contract for eight-byte stores. The protected physical
footprint includes translation structures, and the platform must ensure that
preserving it and control registers preserves the output write lease. -/
structure StableWordRAM (s : RAMMachine) (footprint : Nat → Prop) : Prop where
  wordFrom : ∀ (t : RAMMachine) (address physical : Address),
    ProtectedFrame footprint s t → OrdinaryWordWrite s address physical →
      OrdinaryWordWrite t address physical

abbrev StableWordRAM.transport {footprint} (s : RAMMachine)
    (h : StableWordRAM s footprint) := h.wordFrom

end Quic.RISCV64.WordRAM
