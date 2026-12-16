import Models.RISCV64Resident
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

variable {s t u : RAMMachine} {footprint : Nat → Prop}

theorem RetainsRAM.refl (s : RAMMachine) : RetainsRAM s s := fun _ h => h

theorem RetainsRAM.trans (a : RetainsRAM s t) (b : RetainsRAM t u) : RetainsRAM s u :=
  fun i h => b i (a i h)

theorem RetainsRAM.patchByte (s : RAMMachine) (p : Address) (v : BitVec 8) :
    RetainsRAM s (patchRAM s p v) := by
  intro i hi
  by_cases he : i = p.toNat
  · subst i
    simp [patchRAM,Std.ExtHashMap.getElem?_insert]
  · rw [patchRAM_outside _ _ _ _ he]
    exact hi

theorem RetainsRAM.patchList (s : RAMMachine) (p : Address) (xs : List Nat)
    (byte : Nat → BitVec 8) :
    RetainsRAM s (xs.foldl (fun q i => patchRAM q (p + BitVec.ofNat 64 i) (byte i)) s) := by
  induction xs generalizing s with
  | nil => exact .refl s
  | cons i rest ih => exact (RetainsRAM.patchByte s _ _).trans (ih _)

theorem ResidentFrame.protectedFrame (h : ResidentFrame footprint s t) :
    ProtectedFrame footprint s t := ⟨h.regs,h.ram⟩

theorem resident_refl (f : Nat → Prop) (s : RAMMachine) : ResidentFrame f s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,.refl s⟩

theorem resident_trans (a : ResidentFrame footprint s t) (b : ResidentFrame footprint t u) :
    ResidentFrame footprint s u :=
  ⟨controls_trans a.regs b.regs,fun i hi => (a.ram i hi).trans (b.ram i hi),
    a.retains.trans b.retains⟩

theorem resident_put (f : Nat → Prop) (s : RAMMachine) (r : Register) (v : RegisterType r)
    (scratch : ScratchRegister r) : ResidentFrame f s (put s r v) :=
  ⟨controls_put_scratch s r v scratch,fun _ _ => rfl,.refl s⟩

end Quic.RISCV64.LinuxRAM
