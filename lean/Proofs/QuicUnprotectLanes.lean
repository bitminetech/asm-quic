import Requirements.QuicMaskHeader
import Proofs.QuicUnprotectLayout

namespace Quic.Unprotect
open Quic.MaskHeader
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader Span)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def pack (b : ByteArray) : Addr :=
  (List.range 8).foldl (fun word i =>
    word ||| ((b[i]!).toBitVec.zeroExtend 64 <<< (8 * i))) 0

theorem unpack (b : ByteArray) (i : Nat) (hi : i < 5) : lane (pack b) i = b[i]! := by
  apply UInt8.toBitVec_inj.mp
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [lane,pack,UInt8.toBitVec_ofBitVec,List.range_succ,List.range_zero,
      List.foldl_append,List.foldl_cons,List.foldl_nil] <;>
    apply BitVec.eq_of_getLsbD_eq
  all_goals
    repeat'
      rw [Nat.forall_lt_succ_right]
      constructor
  all_goals simp +decide [BitVec.getLsbD_ofNat,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

private theorem arrayGet (a : Array UInt8) (i : Nat) :
    (⟨a⟩ : ByteArray)[i]! = a[i]! := by
  simp only [getElem!_def,getElem?_def]
  rfl

theorem laneResult (x w mask : Addr) (i : Nat) (hi : i < 5) :
    lane (referenceWord x w mask) i = lane x i ^^^
      Pinned.maskByte ((lane x 0 &&& 0x80) != 0) 1 (widthOfWord w) (maskBytes mask) i := by
  rw [show referenceWord x w mask = pack (maskedBytes x mask (widthOfWord w)) from rfl,unpack _ _ hi]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [maskedBytes,Pinned.applyMask,bytes,List.range,List.range.loop,List.mapIdx,List.mapIdx.go,arrayGet]

def mask5 (p : Args) (m : Reader) : Vector UInt8 5 :=
  Quic.HpMask.pinnedAesHeaderMask (Quic.HpCore.read16 m p.hp.key) (sample (p.packet m) p.pn.toNat)

def size (p : Args) (m : Reader) : Addr :=
  BitVec.ofNat 64 ((width (p.packet m 0) (mask5 p m)[0]).val + 1)

theorem width_ok (p : Args) (m : Reader) :
    ValidWidth (size p m) ∧ widthOfWord (size p m) = width (p.packet m 0) (mask5 p m)[0] := by
  unfold size
  generalize width _ _ = w
  obtain ⟨i,h⟩ := w
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> exact ⟨by unfold ValidWidth; decide +revert,rfl⟩

end Quic.Unprotect
