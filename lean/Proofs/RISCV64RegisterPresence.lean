import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D Quic.RISCV64.WordRAM

/-- Register writes may populate a missing Sail register but never remove one. -/
def RetainsRegs (s t : RAMMachine) : Prop :=
  ∀ r, (s.regs.get? r).isSome → (t.regs.get? r).isSome

theorem RetainsRegs.refl (s : RAMMachine) : RetainsRegs s s := fun _ h => h

theorem RetainsRegs.set {s t : RAMMachine} (h : RetainsRegs s t)
    (r : Register) (v : RegisterType r) : RetainsRegs s (put t r v) := by
  intro q live
  by_cases eq : q = r
  · subst q;rw [read_put];rfl
  · rw [read_put_other _ _ _ _ eq];exact h _ live

theorem RetainsRegs.wordStore {s t : RAMMachine} (h : RetainsRegs s t)
    (p v : Address) : RetainsRegs s (patchWord t p v) := by
  intro q live
  have same : (patchWord t p v).regs = t.regs := rfl
  rw [same];exact h q live

end Quic.RISCV64.LinuxRAM
