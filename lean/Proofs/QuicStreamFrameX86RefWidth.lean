import Proofs.QuicStreamFrameMixed
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86RefSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open Quic.StreamFree.Registered (wordAt)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Write)

theorem readFour (m : Mem) (v : Address) (fit : v.toNat+4 ≤ 2^64) :
    (m.readSize .d v).setWidth 32 = (wordAt (bytes m) v).setWidth 32 := by
  rw [lowFour,Quic.HeapFree.X86_64.le32 m v fit,BitVec.ofNat_toNat]

theorem storeSmall (m : Mem) {d n : Nat} (g : Geometry os.profile a.b)
    (bound : d+n ≤ 128) (pos : 0 < n) (small : n ≤ 8) (v : Val) (val : v.toNat < 256^n) :
    let ptr := localPtr os.profile a.b d
    MemoryFrame (Writable os.profile a.b) m (m.writeN ptr v n) ∧
    Stored (bytes m) (bytes (m.writeN ptr v n)) ptr n v.toNat := by
  dsimp only
  have stored : Stored (bytes m) (bytes (m.writeN (localPtr os.profile a.b d) v n))
      (localPtr os.profile a.b d) n v.toNat := by
    apply Stored.ofWrite _ val
    funext i
    have eq := Quic.HeapFree.X86_64.writeN_bytes m _ v n small (g.localValid bound pos) i
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    refine eq.trans ?_
    unfold Write.apply
    dsimp only
    split
    · rename_i hit
      exact (Quic.HeapFree.X86_64.toLE_shift n v _ (by omega)).symm
    · rfl
  refine ⟨?_,stored⟩
  intro q away
  have eq := stored.scratch g bound pos q away
  rw [byteAtAddress,byteAtAddress] at eq
  exact congrArg UInt8.toBitVec eq

end Quic.StreamFrame.X86_64
