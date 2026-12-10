import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D Sail.ConcurrencyInterfaceV1

/-- Registers modified by these leaf helpers. Every other register, including
translation and privilege controls, must be preserved by an admissible step. -/
def ScratchRegister (r : Register) : Prop :=
  r = .PC ∨ r = .nextPC ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨
  r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17

def ControlsAgree (s t : RAMMachine) : Prop :=
  ∀ r, ¬ ScratchRegister r → s.regs.get? r = t.regs.get? r

/-- Translation controls and the physical storage on which scoped accesses
rely agree across two states. -/
def ProtectedFrame (footprint : Nat → Prop) (s t : RAMMachine) : Prop :=
  ControlsAgree s t ∧ ∀ i, footprint i → s.mem[i]? = t.mem[i]?

/-- Named platform boundary, not a theorem about Linux page tables. The
footprint physical footprint covers the translation structures and all bytes
backing the scoped code/input reads. The platform establishes it, absence of
concurrent changes, and that virtual mapping synonyms have been accounted for.
When those bytes and every non-scratch register agree, any scoped ordinary RAM
read grant remains valid. In particular, this contract does not follow from
virtual address inequality or from an arbitrary page-table configuration. -/
structure StableOrdinaryRAM (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  transport : ∀ (s t : RAMMachine) (address : Address) (width : Nat)
    (access : MemoryAccessType mem_payload),
    ControlsAgree s t →
    (∀ i, footprint i → s.mem[i]? = t.mem[i]?) →
    scope address width access → OrdinaryRead mapping s address width access →
    OrdinaryRead mapping t address width access
  /-- Ordinary output writes retain their translation, permissions and RAM
  semantics while controls and the protected footprint remain unchanged. -/
  transportWrite : ∀ (s t : RAMMachine) (address physical : Address),
    ControlsAgree s t →
    (∀ i, footprint i → s.mem[i]? = t.mem[i]?) →
    OrdinaryByteWrite s address physical → OrdinaryByteWrite t address physical

end Quic.RISCV64.LinuxRAM
