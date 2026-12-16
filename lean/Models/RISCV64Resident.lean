import Models.RISCV64StableRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM

/-- Sail RAM is a partial map. An ordinary store can allocate or replace a
    byte, but cannot delete the backing of a byte that was already present. -/
def RetainsRAM (s t : RAMMachine) : Prop :=
  ∀ i : Nat, (s.mem[i]?).isSome → (t.mem[i]?).isSome

/-- For grants that read mutable data, protecting code and translation data
    alone would also quantify over states with missing RAM. -/
structure ResidentFrame (footprint : Nat → Prop) (s t : RAMMachine) : Prop where
  regs : ControlsAgree s t
  ram : ∀ i, footprint i → s.mem[i]? = t.mem[i]?
  retains : RetainsRAM s t

end Quic.RISCV64.LinuxRAM
