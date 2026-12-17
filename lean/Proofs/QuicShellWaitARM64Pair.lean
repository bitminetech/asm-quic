import Proofs.QuicShellWaitARM64Timeout



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem writeTimeout (g : Geometry .wait .linuxArm p) (us : Nat) (a b : Word)
    (sec : a = BitVec.ofNat 64 (us / 1000000))
    (ns : b = BitVec.ofNat 64 (us % 1000000 * 1000))
    (out : z = (m.write64 (Wait.timeout .linuxArm p) a).write64 (Wait.timeout .linuxArm p+8) b) :
    MemoryFrame (transient .linux p) m z ∧ Timeout p us z := by
  let addr := Wait.timeout .linuxArm p
  have hi : addr+8 = plus (p.frame .wait .linuxArm) 136 := by
    change p.frame .wait .linuxArm+128+8 = _
    simp [plus,BitVec.add_assoc]
  subst z a b
  constructor
  · refine MemoryFrame.trans (MemoryFrame.word _ _ _ ?_) (MemoryFrame.word _ _ _ ?_)
    · exact fun j hj => tempAt (os := .linux) g (i := 128) (n := 8) (by decide) (by decide) hj
    · change ∀ j < 8, transient .linux p (addr+8+BitVec.ofNat 64 j)
      rw [hi]
      exact fun j hj => tempAt (os := .linux) g (i := 136) (n := 8) (by decide) (by decide) hj
  · let first := m.write64 addr (BitVec.ofNat 64 (us / 1000000))
    have f := MemoryFrame.word (allowed := fun x => ∃ i < 8, x = addr+8+BitVec.ofNat 64 i)
      first (addr+8) (BitVec.ofNat 64 (us % 1000000 * 1000)) (fun i hi => ⟨i,hi,rfl⟩)
    refine ⟨(MemoryFrame.read64 f addr ?_).trans (Quic.StreamCredit.ARM64.read64_write64 _ _ _),Quic.StreamCredit.ARM64.read64_write64 _ _ _⟩
    intro j hj hit
    obtain ⟨i,bi,same⟩ := hit
    rw [BitVec.add_assoc] at same
    have eq := congrArg (fun v : Word => (v-addr).toNat) same
    simp only [BitVec.add_comm addr,BitVec.add_sub_cancel,BitVec.toNat_add,
      BitVec.toNat_ofNat] at eq
    change j % 2^64 = (8+i%2^64)%2^64 at eq
    omega

end Quic.ShellTime.ARM64.WaitProof
