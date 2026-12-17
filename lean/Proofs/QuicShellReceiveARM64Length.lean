import Proofs.QuicShellReceiveARM64Result
import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)

private theorem read8_write8_same (m : Memory) (p : Word) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write32_other (m : Memory) (p q : Word) (v : BitVec 32)
    (outside : ∀ k : Nat, k < 4 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write32 p v).read8 q = m.read8 q := by
  unfold Memory.write32
  rw [read8_write8_other _ _ _ _ (outside 3 (by decide)), read8_write8_other _ _ _ _ (outside 2 (by decide)), read8_write8_other _ _ _ _ (outside 1 (by decide)), read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write32_same (m : Memory) (p : Word) (v : BitVec 32) (k : Nat) (lt : k < 4) :
    (m.write32 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with h | h | h | h <;> subst k <;>
    simp [Memory.write32, read8_write8_same, read8_write8_other, different]

theorem lengthWrite (m : Memory) (a : Word) :
    MemoryFrame (Within a 4) m (m.write32 a 32) :=
  ⟨fun x no => read8_write32_other m a x 32 (fun i hi eq => no ⟨i,hi,eq⟩),
   fun x => Quic.StreamAdvance.ARM64.perm_write32 _ _ _ _,
   fun x n ok => Quic.HeapAlloc.ARM64.readable_write32 _ _ _ _ _ ok⟩

theorem lengthValue (m : Memory) (a : Word) :
    (m.write32 a 32).readSized .W32 false a = 32 := by
  simp only [Memory.readSized,Memory.read32]
  erw [read8_write32_same m a 32 3 (by decide),read8_write32_same m a 32 2 (by decide),
    read8_write32_same m a 32 1 (by decide),read8_write32_same m a 32 0 (by decide)]
  rfl

theorem lenSafe (g : Geometry .receive (profile os) p) (x : Address)
    (hit : Within (lenPtr (profile os) p) 4 x) : transient os p x := by
  have room := lengthRoom g
  have hr := withinSelf (Nat.le_trans room.2 g.stackValid) hit
  have lo : (lenPtr (profile os) p).toNat ≤ x.toNat := hr.1
  have hi : x.toNat < (lenPtr (profile os) p).toNat+4 := hr.2
  rw [lenNat g] at lo hi
  refine ⟨withinRegion g.stackValid room hit,?_⟩
  right; exact Nat.le_trans (Nat.add_le_add_left (by cases os <;> decide) _) lo

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
