import Expected.QuicTlsHashLinkedProfiles
import Proofs.QuicTlsHashARM64Equal
import Proofs.QuicTlsHashX86_64Equal
import Proofs.QuicTlsHashRISCV64Equal

namespace Quic.TlsHash.LinkedProfiles

private theorem arm64_target (os : OS) (slide : BitVec 64) :
    slide + arm64Entry os + 36 + arm64Delta os = slide + arm64Callee os := by
  cases os <;> simp only [arm64Entry, arm64Delta, arm64Callee, BitVec.add_assoc] <;> rfl

private theorem x86_target (os : OS) (slide : BitVec 64) :
    X86_64.target (x86Profile os) (slide + x86Entry os) = slide + x86Callee os := by
  cases os <;>
    simp only [X86_64.target, x86Profile, X86_64.callDisplacement, x86Entry, x86Callee,
      BitVec.add_assoc] <;> rfl

private theorem riscv_target (slide : BitVec 64) :
    RISCV64.target .linux (slide + riscvEntry) = slide + riscvCallee := by
  simp only [RISCV64.target, riscvEntry, riscvCallee, BitVec.add_assoc]
  rfl

theorem linked : LinkedArchitecturalExpected := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro os
    cases os <;> decide +kernel
  · intro os slide run s entry contract
    apply ARM64.equal run _ _ s entry
    rwa [arm64_target]
  · intro os slide run s entry contract
    apply X86_64.equal run _ _ s entry
    intro c pc
    exact contract c (pc.trans (x86_target os slide))
  · intro p slide run s entry contract
    apply RISCV64.equal p run _ _ s entry
    intro c pc
    rw [riscv_target] at pc
    exact contract c pc

#print axioms linked

end Quic.TlsHash.LinkedProfiles
