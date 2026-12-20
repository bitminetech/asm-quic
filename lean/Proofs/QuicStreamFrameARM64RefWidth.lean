import Proofs.QuicStreamFrameMixed
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open Quic.StreamFree.Registered (wordAt)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Write)
open Arm64

theorem readFour (m : Memory) (v : Address) (fit : v.toNat+4 ≤ 2^64) :
    m.read32 v = (wordAt (bytes m) v).setWidth 32 := by
  erw [lowFour,Quic.HeapAlloc.ARM64.le32 m v fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem halfBytes (m : Memory) (v : Address) (k : Nat) (small : k < 2^16)
    (fit : v.toNat+2 ≤ 2^64) :
    bytes (m.write16 v ((BitVec.ofNat 64 k).setWidth 16)) =
      (Write.mk v.toNat 2 k).apply (bytes m) := by
  have next : (v+1#64).toNat = v.toNat+1 := by
    rw [BitVec.toNat_add,show (1#64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  funext j
  unfold Write.apply
  dsimp only
  split
  · next hit =>
      have cases : j = v.toNat ∨ j = (v+1#64).toNat := by omega
      rcases cases with rfl|rfl <;> rw [byteAtAddress] <;> apply UInt8.toNat_inj.mp <;>
        simp [Memory.write16,Memory.write8,Memory.read8,EthLib.Base.ByteOrder.toLE,Vector.getD,
          next,← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : k < 2^64),
          Nat.mod_eq_of_lt small] <;> rfl
  · next hit =>
      unfold bytes Quic.HeapFree.ARM64.bytes
      split
      · next valid =>
          have ne : BitVec.ofNat 64 j ≠ v := by
            intro eq;have := congrArg BitVec.toNat eq;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt valid] at this;omega
          have ne' : BitVec.ofNat 64 j ≠ v+1#64 := by
            intro eq;have := congrArg BitVec.toNat eq;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt valid] at this;omega
          simp [Memory.read8,Memory.write16,Memory.write8,ne,ne']
      · rfl


theorem storeHalf (m : Memory) {d : Nat} (g : Geometry os.profile a.b)
    (bound : d+2 ≤ 128) (v : BitVec 16) :
    let ptr := localPtr os.profile a.b d
    MemoryFrame (Writable os.profile a.b) m (m.write16 ptr v) ∧
    Stored (bytes m) (bytes (m.write16 ptr v)) ptr 2 v.toNat := by
  dsimp only
  constructor
  · unfold Memory.write16
    exact (byteFrame _ (g.localWritable bound (by decide) 0 (by decide)) _).trans
      (byteFrame _ (g.localWritable bound (by decide) 1 (by decide)) _)
  · have eq := halfBytes m _ _ v.isLt (g.localValid bound (by decide))
    simp at eq
    exact Stored.ofWrite eq v.isLt

theorem storeFour (m : Memory) {d : Nat} (g : Geometry os.profile a.b)
    (bound : d+4 ≤ 128) (v : BitVec 32) :
    let ptr := localPtr os.profile a.b d
    MemoryFrame (Writable os.profile a.b) m (m.write32 ptr v) ∧
    Stored (bytes m) (bytes (m.write32 ptr v)) ptr 4 v.toNat := by
  dsimp only
  constructor
  · have ok := g.localWritable bound (by decide)
    unfold Memory.write32
    exact (((byteFrame _ (ok 0 (by decide)) _).trans (byteFrame _ (ok 1 (by decide)) _)).trans
      (byteFrame _ (ok 2 (by decide)) _)).trans (byteFrame _ (ok 3 (by decide)) _)
  · apply Stored.ofWrite _ v.isLt
    funext i
    have eq := Quic.HeapAlloc.ARM64.write32_bytes m _ v (g.localValid bound (by decide))
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    refine (congrFun eq i).trans ?_
    unfold Write.apply
    dsimp only
    split
    · rename_i hit
      rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
      apply UInt8.toNat_inj.mp
      simp [EthLib.Base.ByteOrder.toLE, Vector.getD,
        show i-(localPtr os.profile a.b d).toNat < 4 by omega,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · rfl

end Quic.StreamFrame.ARM64
