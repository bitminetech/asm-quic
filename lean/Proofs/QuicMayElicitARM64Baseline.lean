import Proofs.QuicMayElicitARM64Execution
import Proofs.QuicMayElicitContract

namespace Quic.MayElicit.ARM64Frame

open Arm64 Quic.Put24.Contract Contract
open Quic.RingFree.ARM64 (OS registered CountedSteps)

private theorem write64_byte (m : Memory) (address value : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 address value).read8 (address + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

private theorem baseline (os : OS) (exec : ExecutionExpected os)
    (cert : Baseline.Equal (registered os).Requirements) :
    Baseline.Equal (machine os).Requirements := by
  apply equal_from_execution
  · intro a h
    change Invocation os at a
    obtain ⟨c, r, t, f1, nested, f2, f3, ok, mem, sp, fp, lr, status, pc, kept⟩ :=
      exec a.load a.base a.cpu h.1
    obtain ⟨v, path⟩ := trace_execution os cert a h.1
    have same : v = t := by
      obtain ⟨c', r', first, last, h1, n1, h2, h3, n3, _⟩ := path
      have head := h1.counted
      have tail := h3.counted
      rw [n1] at head
      rw [n3] at tail
      cases counted_unique (fun _ => rfl) f1 head
      cases counted_unique (fun _ => rfl) f2 h2
      exact counted_unique (fun _ => rfl) tail f3
    subst v
    refine ⟨?_, t, path, congrArg some status, ⟨ok, sp, fp, lr, pc, kept⟩, mem, ?_⟩
    · intro other first
      cases counted_unique (fun _ => rfl) f1 first
      exact nested
    · intro i hi
      change some (t.mem.read8 (reg a.cpu 4 + BitVec.ofNat 64 i)) = _
      rw [mem]
      exact congrArg some (write64_byte _ _ _ i hi)
  · intro a left right t u _ first second
    obtain ⟨c, r, front, back, h1, n1, h2, h3, n3, h⟩ := first
    obtain ⟨c', r', front', back', k1, m1, k2, k3, m3, k⟩ := second
    obtain ⟨rfl, rfl⟩ := h1.unique k1 (n1.trans m1.symm)
    cases counted_unique (fun _ => rfl) h2 k2
    obtain ⟨rfl, rfl⟩ := h3.unique k3 (n3.trans m3.symm)
    exact ⟨h.trans k.symm, rfl⟩

theorem linux_equal : LinuxExpected := baseline .linux linux_execution Quic.RingFree.ARM64.linux_equal
theorem windows_equal : WindowsExpected :=
  baseline .windows windows_execution Quic.RingFree.ARM64.windows_equal
theorem macos_equal : MacosExpected := baseline .macos macos_execution Quic.RingFree.ARM64.macos_equal

end Quic.MayElicit.ARM64Frame
