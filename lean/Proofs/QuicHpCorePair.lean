import Proofs.QuicHpCoreLayout
import Expected.QuicHpCoreMemory

namespace Quic.HpCore
open Quic.HkdfExtract (Addr atByte within inside plus)
open Quic.StreamCredit.ARM64 (read64_write64 read64_write64_other)

attribute [local irreducible] Arm64.Memory.read64 Arm64.Memory.write64

def copyPair (m : Arm64.Memory) (src dst : Addr) :=
  (m.write64 dst (m.read64 src)).write64 (dst+8) (m.read64 (src+8))

theorem copyPair_bytes (m : Arm64.Memory) (src dst : Addr) (i : Fin 16) :
    (copyPair m src dst).read8 (atByte dst i.val) = m.read8 (atByte src i.val) := by
  have sep : ∀ a < 8, ∀ b < 8, dst + BitVec.ofNat 64 a ≠ dst+8 + BitVec.ofNat 64 b := by
    intro a ha b hb
    bv_omega
  rw [bytePair _ _ i,bytePair m _ i,copyPair,read64_write64_other _ _ _ _ sep,
    read64_write64,read64_write64]

theorem maskAway {dst p : Addr} (bound : dst.toNat + 16 ≤ 2^64)
    (notIn : ¬within dst 16 p) (i : Nat) (fit : i+8 ≤ 16) :
    ∀ j < 8, p ≠ atByte dst i + BitVec.ofNat 64 j := by
  intro j hj eq
  change p = atByte (atByte dst i) j at eq
  rw [plus] at eq
  exact notIn (eq.symm ▸ inside bound (show i+j < 16 by omega))

end Quic.HpCore
