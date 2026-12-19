import Models.RISCV64StableRAM
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RISCV64.LinuxRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

/-- The definitions-only initial grant matches the Sail fetch adapter. -/
theorem initialFetchGranules_to_fetchGranules {mapping : LinuxMapping} {s : RAMMachine}
    {pc : Address} {half high : BitVec 16} (initial : InitialFetchGranules mapping s pc half high) :
    FetchGranules mapping s pc half high :=
  ⟨initial.word, initial.low, initial.upper⟩

theorem controls_put_scratch (s : RAMMachine) (r : Register) (v : RegisterType r)
    (scratch : ScratchRegister r) : ControlsAgree s (put s r v) := by
  intro q footprint
  have different : q ≠ r := by
    intro same
    subst q
    exact footprint scratch
  exact (read_put_other s r q v different).symm

theorem controls_patch (s : RAMMachine) (physical : Address) (byte : BitVec 8) :
    ControlsAgree s (patchRAM s physical byte) := by
  intro _ _
  rfl

theorem controls_trans {a b c : RAMMachine} (ab : ControlsAgree a b) (bc : ControlsAgree b c) :
    ControlsAgree a c := by
  intro r keep
  exact (ab r keep).trans (bc r keep)

theorem patch_put_commute (s : RAMMachine) (physical : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) :
    put (patchRAM s physical byte) r v = patchRAM (put s r v) physical byte := rfl

theorem frame_refl (footprint : Nat → Prop) (s : RAMMachine) : ProtectedFrame footprint s s := by
  constructor
  · intro _ _; rfl
  · intro _ _; rfl

theorem frame_trans {footprint : Nat → Prop} {a b c : RAMMachine}
    (ab : ProtectedFrame footprint a b) (bc : ProtectedFrame footprint b c) :
    ProtectedFrame footprint a c := by
  exact ⟨controls_trans ab.1 bc.1, fun i h => (ab.2 i h).trans (bc.2 i h)⟩

theorem frame_put (footprint : Nat → Prop) (s : RAMMachine)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r) :
    ProtectedFrame footprint s (put s r v) := by
  exact ⟨controls_put_scratch s r v scratch, by intro _ _; rfl⟩

theorem frame_patch (footprint : Nat → Prop) (s : RAMMachine)
    (physical : Address) (byte : BitVec 8) (separate : ¬ footprint physical.toNat) :
    ProtectedFrame footprint s (patchRAM s physical byte) := by
  refine ⟨controls_patch s physical byte, ?_⟩
  intro i hi
  apply Eq.symm
  apply patchRAM_outside
  intro equal
  exact separate (equal ▸ hi)

/-- Three ordinary scratch updates form a framed instruction effect. -/
theorem frame_three_registers (footprint : Nat → Prop) (s : RAMMachine)
    (r1 : Register) (v1 : RegisterType r1) (h1 : ScratchRegister r1)
    (r2 : Register) (v2 : RegisterType r2) (h2 : ScratchRegister r2)
    (r3 : Register) (v3 : RegisterType r3) (h3 : ScratchRegister r3) :
    ProtectedFrame footprint s (put (put (put s r1 v1) r2 v2) r3 v3) := by
  exact frame_trans (frame_trans (frame_put footprint s r1 v1 h1)
    (frame_put footprint _ r2 v2 h2)) (frame_put footprint _ r3 v3 h3)

/-- A scratch update, non-aliasing store and further scratch update form a
framed instruction effect. -/
theorem frame_register_store_register (footprint : Nat → Prop) (s : RAMMachine)
    (r1 : Register) (v1 : RegisterType r1) (h1 : ScratchRegister r1)
    (physical : Address) (byte : BitVec 8) (separate : ¬ footprint physical.toNat)
    (r2 : Register) (v2 : RegisterType r2) (h2 : ScratchRegister r2) :
    ProtectedFrame footprint s (put (patchRAM (put s r1 v1) physical byte) r2 v2) := by
  exact frame_trans (frame_trans (frame_put footprint s r1 v1 h1)
    (frame_patch footprint _ physical byte separate)) (frame_put footprint _ r2 v2 h2)

/-- The RV64GC compressed-instruction profile is unchanged by a protected frame. -/
theorem zca_of_frame {footprint : Nat → Prop} {s t : RAMMachine}
    (frame : ProtectedFrame footprint s t)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_Zca).run t = .ok true t := by
  apply zca_enabled
  rw [← frame.1 .misa (by simp [ScratchRegister])]
  exact misa

/-- Privilege and landing-pad controls likewise persist across framed states. -/
theorem landing_disabled_of_frame {footprint : Nat → Prop} {s t : RAMMachine}
    (frame : ProtectedFrame footprint s t)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (supervisor : s.regs.get? .senvcfg = some 0#64)
    (machine : s.regs.get? .menvcfg = some 0#64)
    (privilege : s.regs.get? .cur_privilege = some .User) :
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t := by
  have mi : t.regs.get? .misa = some 0x800000000014112d#64 := by
    rw [← frame.1 .misa (by simp [ScratchRegister])]; exact misa
  have su : t.regs.get? .senvcfg = some 0#64 := by
    rw [← frame.1 .senvcfg (by simp [ScratchRegister])]; exact supervisor
  have ma : t.regs.get? .menvcfg = some 0#64 := by
    rw [← frame.1 .menvcfg (by simp [ScratchRegister])]; exact machine
  have pr : t.regs.get? .cur_privilege = some .User := by
    rw [← frame.1 .cur_privilege (by simp [ScratchRegister])]; exact privilege
  exact landing_pads_disabled t pr (user_landing_disabled t mi su ma)

/-- Transport a fetch granule grant across any framed execution prefix. -/
theorem fetchGranules_of_frame
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s t : RAMMachine} (platform : StableOrdinaryRAM s mapping footprint scope)
    (frame : ProtectedFrame footprint s t)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping s pc half high) : FetchGranules mapping t pc half high := by
  constructor
  · intro aligned
    obtain ⟨read, image⟩ := grant.word aligned
    exact ⟨platform.transport s t pc 4 _ frame.1 frame.2 wordScope read, image⟩
  · intro aligned
    obtain ⟨read, image⟩ := grant.low aligned
    exact ⟨platform.transport s t pc 2 _ frame.1 frame.2 lowScope read, image⟩
  · intro aligned full
    obtain ⟨read, image⟩ := grant.upper aligned full
    exact ⟨platform.transport s t (pc + 2#64) 2 _ frame.1 frame.2 upperScope read, image⟩

/-- Re-establish actual Sail fetch after an arbitrary framed prefix from an
entry-state code grant and unchanged target profile. -/
theorem fetch_from_initial_frame
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    {s t : RAMMachine} (platform : StableOrdinaryRAM s mapping footprint scope)
    (frame : ProtectedFrame footprint s t)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (initial : InitialFetchGranules mapping s pc half high)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64)
    (atPC : t.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1) :
    (fetch ()).run t = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) t := by
  exact fetch_from_mapping pc half high atPC aligned (zca_of_frame frame misa)
    (fetchGranules_of_frame platform frame pc half high wordScope lowScope upperScope
      (initialFetchGranules_to_fetchGranules initial))

/-- Register-only changes preserve scoped ordinary read and write grants. -/
theorem ordinaryRead_after_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (address : Address) (width : Nat) (access : MemoryAccessType mem_payload)
    (inScope : scope address width access) (grant : OrdinaryRead mapping s address width access) :
    OrdinaryRead mapping (put s r v) address width access := by
  exact platform.transport s _ address width access (controls_put_scratch s r v scratch)
    (by intro _ _; rfl) inScope grant

theorem ordinaryWrite_after_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (address physical : Address) (grant : OrdinaryByteWrite s address physical) :
    OrdinaryByteWrite (put s r v) address physical := by
  exact platform.transportWrite s _ address physical (controls_put_scratch s r v scratch)
    (by intro _ _; rfl) grant

/-- Transport any footprint read through a scratch-register update and a
physical output write that cannot alias the footprint RAM footprint. -/
theorem ordinaryRead_after_store_and_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (physical : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (separate : ¬ footprint physical.toNat)
    (address : Address) (width : Nat) (access : MemoryAccessType mem_payload)
    (inScope : scope address width access) (grant : OrdinaryRead mapping s address width access) :
    OrdinaryRead mapping (put (patchRAM s physical byte) r v) address width access := by
  apply platform.transport s _ address width access
  · exact controls_trans (controls_patch s physical byte) (controls_put_scratch _ r v scratch)
  · intro i hi
    change s.mem[i]? = (patchRAM s physical byte).mem[i]?
    apply Eq.symm
    apply patchRAM_outside
    intro equal
    exact separate (equal ▸ hi)
  · exact inScope
  · exact grant

/-- A prior non-aliasing store and scratch update also preserve the next
ordinary output write grant under the same named platform contract. -/
theorem ordinaryWrite_after_store_and_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (physical : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (separate : ¬ footprint physical.toNat)
    (address nextPhysical : Address) (grant : OrdinaryByteWrite s address nextPhysical) :
    OrdinaryByteWrite (put (patchRAM s physical byte) r v) address nextPhysical := by
  apply platform.transportWrite s _ address nextPhysical
  · exact controls_trans (controls_patch s physical byte) (controls_put_scratch _ r v scratch)
  · intro i hi
    change s.mem[i]? = (patchRAM s physical byte).mem[i]?
    apply Eq.symm
    apply patchRAM_outside
    intro equal
    exact separate (equal ▸ hi)
  · exact grant

/-- All instruction-fetch granules survive a scratch-register update. -/
theorem fetchGranules_after_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping s pc half high) :
    FetchGranules mapping (put s r v) pc half high := by
  constructor
  · intro aligned
    obtain ⟨read, image⟩ := grant.word aligned
    exact ⟨ordinaryRead_after_register s platform r v scratch pc 4 (.InstructionFetch ()) wordScope read, image⟩
  · intro aligned
    obtain ⟨read, image⟩ := grant.low aligned
    exact ⟨ordinaryRead_after_register s platform r v scratch pc 2 (.InstructionFetch ()) lowScope read, image⟩
  · intro aligned full
    obtain ⟨read, image⟩ := grant.upper aligned full
    exact ⟨ordinaryRead_after_register s platform r v scratch (pc + 2#64) 2 (.InstructionFetch ()) upperScope read, image⟩

/-- Preserve every granule needed by the pinned Sail fetch operation. -/
theorem fetchGranules_after_store_and_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (physical : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (separate : ¬ footprint physical.toNat)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping s pc half high) :
    FetchGranules mapping (put (patchRAM s physical byte) r v) pc half high := by
  constructor
  · intro aligned
    obtain ⟨read, image⟩ := grant.word aligned
    exact ⟨ordinaryRead_after_store_and_register s platform physical byte r v scratch separate
      pc 4 (.InstructionFetch ()) wordScope read, image⟩
  · intro aligned
    obtain ⟨read, image⟩ := grant.low aligned
    exact ⟨ordinaryRead_after_store_and_register s platform physical byte r v scratch separate
      pc 2 (.InstructionFetch ()) lowScope read, image⟩
  · intro aligned full
    obtain ⟨read, image⟩ := grant.upper aligned full
    exact ⟨ordinaryRead_after_store_and_register s platform physical byte r v scratch separate
      (pc + 2#64) 2 (.InstructionFetch ()) upperScope read, image⟩

/-- Fetch succeeds in the changed state once its PC and compressed-profile
conditions are established; instruction bytes come from the original grant. -/
theorem fetch_after_store_and_register
    {mapping : LinuxMapping} {footprint : Nat → Prop}
    {scope : Address → Nat → MemoryAccessType mem_payload → Prop}
    (s : RAMMachine) (platform : StableOrdinaryRAM s mapping footprint scope)
    (physical : Address) (byte : BitVec 8)
    (r : Register) (v : RegisterType r) (scratch : ScratchRegister r)
    (separate : ¬ footprint physical.toNat)
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping s pc half high)
    (atPC : (put (patchRAM s physical byte) r v).regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (put (patchRAM s physical byte) r v) =
      .ok true (put (patchRAM s physical byte) r v)) :
    (fetch ()).run (put (patchRAM s physical byte) r v) =
      .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half))
        (put (patchRAM s physical byte) r v) := by
  exact fetch_from_mapping pc half high atPC aligned compressed
    (fetchGranules_after_store_and_register s platform physical byte r v scratch separate pc half high
      wordScope lowScope upperScope grant)

end Quic.RISCV64.LinuxRAM
