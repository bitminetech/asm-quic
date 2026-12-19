import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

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

/-- Initial mapped instruction-fetch grant; this definition is available to an
independently pinned expected statement without importing candidate proofs. -/
structure InitialFetchGranules (mapping : LinuxMapping) (s : RAMMachine) (pc : Address)
    (half high : BitVec 16) : Prop where
  word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
    OrdinaryRead mapping s pc 4 (.InstructionFetch ()) ∧ mappedBytes mapping pc 4 = high ++ half
  low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
    OrdinaryRead mapping s pc 2 (.InstructionFetch ()) ∧ mappedBytes mapping pc 2 = half
  upper : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC half = false →
    OrdinaryRead mapping s (pc + 2#64) 2 (.InstructionFetch ()) ∧
      mappedBytes mapping (pc + 2#64) 2 = high

/-- Named platform boundary, not a theorem about Linux page tables. The
physical footprint covers the translation structures and all bytes
backing the scoped code/input reads. The platform establishes it, absence of
concurrent changes, and that virtual mapping synonyms have been accounted for.
A scoped grant at this particular entry state persists when its protected
bytes and non-scratch registers agree. This does not impose a stability
condition on unrelated machines with different page tables. In particular, this contract does not follow from
virtual address inequality or from an arbitrary page-table configuration. -/
structure StableOrdinaryRAM (s : RAMMachine) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  readFrom : ∀ (t : RAMMachine) (address : Address) (width : Nat)
    (access : MemoryAccessType mem_payload),
    ControlsAgree s t →
    (∀ i, footprint i → s.mem[i]? = t.mem[i]?) →
    scope address width access → OrdinaryRead mapping s address width access →
    OrdinaryRead mapping t address width access
  /-- The target's load-address transformation depends only on controls that
  a protected frame preserves. -/
  transformLoad : ∀ (s t : RAMMachine) (address : Address), ControlsAgree s t →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run t =
      .ok (.Virtaddr address) t
  /-- The target's user translation mode is stable across the same frame. -/
  userMode : ∀ (s t : RAMMachine) (mode : SATPMode), ControlsAgree s t →
    (translationMode .User).run s = .ok mode s →
    (translationMode .User).run t = .ok mode t
  /-- Ordinary output writes retain their translation, permissions and RAM
  semantics while controls and the protected footprint remain unchanged. -/
  writeFrom : ∀ (t : RAMMachine) (address physical : Address),
    ControlsAgree s t →
    (∀ i, footprint i → s.mem[i]? = t.mem[i]?) →
    OrdinaryByteWrite s address physical → OrdinaryByteWrite t address physical

abbrev StableOrdinaryRAM.transport {mapping footprint scope} (s : RAMMachine)
    (h : StableOrdinaryRAM s mapping footprint scope) := h.readFrom

abbrev StableOrdinaryRAM.transportWrite {mapping footprint scope} (s : RAMMachine)
    (h : StableOrdinaryRAM s mapping footprint scope) := h.writeFrom

end Quic.RISCV64.LinuxRAM
