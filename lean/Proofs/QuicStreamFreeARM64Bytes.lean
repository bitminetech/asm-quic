import Proofs.QuicStreamFreeARM64Frame
import Proofs.QuicStreamFreeView
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem read_word (m : Memory) (v : Address) (fit : v.toNat + 8 ≤ 2^64) :
    m.read64 v = wordAt (bytes m) v := by
  have eq := Quic.HeapAlloc.ARM64.le64 m v fit
  refine Eq.trans ?_ (congrArg (BitVec.ofNat 64) eq.symm)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem store8_bytes (m : Memory) (v w : Address) (fit : v.toNat + 8 ≤ 2^64) :
    bytes (m.write64 v w) = written (bytes m) v w := by
  funext i
  have eq := Quic.HeapAlloc.ARM64.write64_bytes m v.toNat w fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  refine (congrFun eq i).trans ?_
  unfold written Write.apply
  dsimp only
  split
  · rename_i hit
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
    apply UInt8.toNat_inj.mp
    simp [EthLib.Base.ByteOrder.toLE, Vector.getD, show i-v.toNat < 8 by omega,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · rfl

theorem store4_bytes (m : Memory) (v : Address) (fit : v.toNat + 4 ≤ 2^64) :
    bytes (m.write32 v 0) = cleared (bytes m) v := by
  funext i
  have eq := Quic.HeapAlloc.ARM64.write32_bytes m v.toNat 0 fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  refine (congrFun eq i).trans ?_
  unfold cleared Write.apply
  dsimp only
  split
  · rename_i hit
    simp [EthLib.Base.ByteOrder.toLE, Vector.getD, show i-v.toNat < 4 by omega]
  · rfl

end Quic.StreamFree.ARM64
