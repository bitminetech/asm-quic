import Proofs.QuicStreamFreeView
import Proofs.QuicOnMaxStreamDataARM64Frame
namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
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

end Quic.OnMaxStreamData.ARM64
