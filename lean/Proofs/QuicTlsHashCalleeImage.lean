import Expected.QuicTlsHashCalleeImage
import Proofs.QuicTlsHashLinkedProfiles

namespace Quic.TlsHash.LinkedProfiles

theorem arm64_callee_loaded (os : OS) (slide : BitVec 64) (s : Arm64.State)
    (entry : ARM64.EntryConditions (slide + arm64Entry os) (arm64Delta os) s)
    (loaded : Arm64CalleeLoaded os slide s)
    (disjoint : ∀ i < arm64CalleeImage.size, ∀ j < 96,
      slide + arm64Callee os + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j) :
    Arm64CalleeLoaded os slide (ARM64.expectedCall (slide + arm64Entry os)
      (arm64Delta os) (ARM64.savePrologue (slide + arm64Entry os) s)) := by
  let prologue := ARM64.savePrologue (slide + arm64Entry os) s
  change Arm64CalleeLoaded os slide (ARM64.relocatedCall _ _ prologue)
  rw [ARM64.relocated_shape]
  change Arm64CalleeLoaded os slide prologue
  rcases loaded with ⟨extent, execute, image⟩
  have same (i : Nat) (hi : i < arm64CalleeImage.size) :
      prologue.mem.cells (slide + arm64Callee os + BitVec.ofNat 64 i) =
        s.mem.cells (slide + arm64Callee os + BitVec.ofNat 64 i) :=
    ARM64.save_prologue_outside _ s _ entry.aligned entry.frameAligned entry.grants (disjoint i hi)
  refine ⟨extent, ?_, ?_⟩
  · simpa only [Arm64.Memory.canExec,
      ARM64.allPerm_agrees s.mem prologue.mem (slide + arm64Callee os) arm64CalleeImage.size _ same] using execute
  · have bytes : ARM64.bytes prologue.mem (slide + arm64Callee os) arm64CalleeImage.size =
        ARM64.bytes s.mem (slide + arm64Callee os) arm64CalleeImage.size := by
      unfold ARM64.bytes
      apply congrArg List.toByteArray
      apply List.map_congr_left
      intro i hi
      simp only [Arm64.Memory.read8, same i (List.mem_range.mp hi)]
    simpa only [bytes] using image

theorem x86_callee_loaded (os : OS) (slide : BitVec 64) (s : X86.Cpu)
    (entry : X86_64.EntryConditions (x86Profile os) (slide + x86Entry os) s)
    (loaded : X86CalleeLoaded os slide s)
    (disjoint : ∀ i < x86CalleeImage.size, X86_64.outside
      (slide + x86Callee os + BitVec.ofNat 64 i) (s.regs.rsp.toNat - 96) 96) :
    X86CalleeLoaded os slide (X86_64.entered (x86Profile os) s) := by
  rcases loaded with ⟨extent, image⟩
  have bytes := X86_64.bytes_agree (X86_64.callMemory s) s.mem (slide + x86Callee os)
    x86CalleeImage.size (fun i hi => X86_64.call_memory_outside entry (disjoint i hi))
  refine ⟨extent, ?_⟩
  change x86CalleeImage.Matches
    (X86_64.memoryBytes (X86_64.callMemory s) (slide + x86Callee os) x86CalleeImage.size).toByteArray
  simpa only [bytes] using image

open Quic.RISCV64.LinuxRAM in
theorem riscv_callee_loaded (p : RISCV64.Placement) (slide : BitVec 64) (s : RAMMachine)
    (entry : RISCV64.EntryConditions p .linux (slide + riscvEntry) s)
    (loaded : RISCV64CalleeLoaded p slide s)
    (disjoint : ∀ i < riscvCalleeImage.size,
      ¬ RISCV64.callerWrites p s (p.physical (slide + riscvCallee + BitVec.ofNat 64 i)).toNat) :
    RISCV64CalleeLoaded p slide (RISCV64.entered (profile := .linux) p s (slide + riscvEntry)) := by
  rcases loaded with ⟨extent, execute, image⟩
  have bytes := RISCV64.bytes_agree p _ s (slide + riscvCallee) riscvCalleeImage.size
    (fun i hi => RISCV64.view_agrees (RISCV64.entered_frame entry) _ (disjoint i hi))
  refine ⟨extent, execute, ?_⟩
  simpa only [bytes] using image

theorem linked_callee_image : CalleeImageExpected := by
  refine ⟨?_, ?_, ?_⟩
  · intro os slide run s entry loaded disjoint contract
    let base := slide + arm64Entry os
    let delta := arm64Delta os
    let mid := ARM64.savePrologue base s
    have layout := ARM64.prologue_tls_layout base s entry.aligned entry.frameAligned
      entry.grants entry.transcriptSeparate entry.layout
    have saved := ARM64.save_prologue base s entry.aligned entry.frameAligned entry.grants
    have pc : mid.pc = base + 28 := by
      change (ARM64.savePrologue base s).pc = _
      rw [saved.2.2.2.2, entry.pc]
    apply ARM64.outcome_from_post run base delta s entry
    exact contract _ ((ARM64.relocated_target base delta mid pc).1.trans (arm64_target os slide))
      (arm64_callee_loaded os slide s entry loaded disjoint)
      (ARM64.relocated_preconditions base delta mid (ARM64.layout_satisfies mid layout))
  · intro os slide run s entry loaded disjoint contract
    apply X86_64.outcome_from_post run entry
    have pc : (X86_64.entered (x86Profile os) s).rip = slide + x86Callee os := by
      change X86_64.target (x86Profile os) s.rip = _
      rw [entry.pc, x86_target]
    exact contract _ pc (x86_callee_loaded os slide s entry loaded disjoint) (X86_64.entered_layout entry)
  · intro p slide run s entry loaded disjoint contract
    apply RISCV64.outcome_from_post run entry
    have target : (RISCV64.entered (profile := .linux) p s (slide + riscvEntry)).regs.get? .PC =
        some (slide + riscvCallee) := by
      unfold RISCV64.entered
      rw [Quic.RISCV64.LinuxRAM.read_put, riscv_target]
    exact contract _ target (riscv_callee_loaded p slide s entry loaded disjoint) (RISCV64.entered_layout entry)

#print axioms linked_callee_image

end Quic.TlsHash.LinkedProfiles
