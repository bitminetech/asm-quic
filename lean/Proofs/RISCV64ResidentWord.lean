import Proofs.RISCV64Resident
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.WordRAM

theorem resident_patch (f : Nat → Prop) (s : RAMMachine) (p : Address)
    (v : BitVec 8) (apart : ¬ f p.toNat) : ResidentFrame f s (patchRAM s p v) :=
  let old := frame_patch f s p v apart
  ⟨old.1,old.2,.patchByte s p v⟩

theorem RetainsRAM.patchWordRAM (s : RAMMachine) (p v : Address) :
    RetainsRAM s (patchWord s p v) :=
  RetainsRAM.patchList s p (List.range 8) (fun i => (v >>> (8 * i)).setWidth 8)

theorem resident_patchWord (f : Nat → Prop) (s : RAMMachine) (p v : Address)
    (apart : ∀ i < 8, ¬ f (p + BitVec.ofNat 64 i).toNat) :
    ResidentFrame f s (patchWord s p v) :=
  let old := frame_patchWord f s p v apart
  ⟨old.1,old.2,.patchWordRAM s p v⟩

end Quic.RISCV64.LinuxRAM
