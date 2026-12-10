import Models.QuicNonceRISCV64

noncomputable section
namespace Quic.Nonce.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def patch32 (s : RAMMachine) (physical : Address) (value : BitVec 32) : RAMMachine :=
  (List.range 4).foldl
    (fun m i => patchRAM m (physical + BitVec.ofNat 64 i)
      ((value >>> (8 * i)).setWidth 8)) s

/-- The writable word uses the same ordinary-RAM boundary as the existing
    64-bit variant. Translation selects a contiguous four-byte physical region. -/
structure OrdinaryWidth4Write (s : RAMMachine) (address physical : Address) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 4 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ value : BitVec 32,
    (mem_write_value (.Physaddr physical) 4 value (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patch32 s physical value)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

/-- Reading a just-written byte projects the current physical RAM. The
    location is fixed by the caller's mapping and remains valid throughout. -/
def outputByteView (state : RAMMachine) (address physical : Address) : LinuxMapping :=
  ⟨fun a => if a = address then state.mem[physical.toNat]?.getD 0 else 0,
    fun _ => False, fun a => a = address⟩

end Quic.Nonce.RISCV64
