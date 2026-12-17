import Proofs.QuicStreamFreeX86Frame
import Proofs.QuicStreamFreeView
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem read_word (m : Mem) (v : Address) (fit : v.toNat + 8 ≤ 2^64) :
    m.readSize .q v = wordAt (bytes m) v := by
  have eq := Quic.HeapFree.X86_64.le64 m v fit
  refine Eq.trans ?_ (congrArg (BitVec.ofNat 64) eq.symm)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem store8_bytes (m : Mem) (v w : Address) (fit : v.toNat + 8 ≤ 2^64) :
    bytes (m.writeSize .q v w) = written (bytes m) v w := by
  funext i
  have eq := Quic.HeapFree.X86_64.write8_bytes m v.toNat w i fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  refine eq.trans ?_
  unfold written Write.apply
  dsimp only
  split
  · rename_i hit
    exact (Quic.HeapFree.X86_64.toLE_shift 8 w _ (by omega)).symm
  · rfl

theorem store4_bytes (m : Mem) (v : Address) (fit : v.toNat + 4 ≤ 2^64) :
    bytes (m.writeSize .d v 0) = cleared (bytes m) v := by
  funext i
  have eq := Quic.HeapFree.X86_64.write4_bytes m v.toNat 0 i fit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  refine eq.trans ?_
  unfold cleared Write.apply
  dsimp only
  split
  · rename_i hit
    simp [EthLib.Base.ByteOrder.toLE, Vector.getD, show i-v.toNat < 4 by omega]
  · rfl

end Quic.StreamFree.X86_64
