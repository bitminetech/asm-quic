import Proofs.QuicFrameAckPairRegions
import Proofs.QuicV2Decode

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.Vget (relativeAddress wireBytes)
open Quic.V2.Registered (Public publicKey)
open Quic.TPRead (Stores)

variable {p : Profile} {b : Buffers} {wire : Wire} {l : Load p} {calls : Calls p}
  {read : Address → BitVec 8}

def widthAt (bs : Wire) (i : Nat) : Nat :=
  if hi : i < bs.length then 2 ^ (bs[i].toBitVec.toNat / 64) else 0

def key (p : Profile) (b : Buffers) (wire : Wire) : Public :=
  let bs := window .extra wire
  let a := widthAt bs 0
  ⟨b.child .pair,b.child .single,b.entry + BitVec.ofNat 64 (Call.extra.next p),
    childSP p b,b.slot p,arg p b 16,arg p b 24,clipped .extra wire,a,widthAt bs a⟩

theorem length (wire : Wire) :
    (clipped .extra wire).toNat = (window .extra wire).length := by
  have := window_le .extra wire
  rw [clipped,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem layout (p : Profile) (b : Buffers) (wire : Wire) : Layout p b (key p b wire) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change (clipped .extra wire).toNat ≤ 16
  rw [length]
  exact window_le _ _

theorem input (h : Stores read (b.slot p) (window .extra wire)) :
    wireBytes (clipped .extra wire) read (b.slot p) = window .extra wire := by
  apply List.ext_getElem
  · simp only [wireBytes,List.length_map,List.length_range,length]
  · intro i hi hj
    simp only [wireBytes,List.getElem_map,List.getElem_range]
    exact congrArg UInt8.ofBitVec (h i hj)

theorem firstWidth (h : Stores read (b.slot p) (window .extra wire)) :
    Vget.width (clipped .extra wire) read (b.slot p) = widthAt (window .extra wire) 0 := by
  have len := length wire
  have empty : clipped .extra wire = 0 ↔ ¬ 0 < (window .extra wire).length := by
    rw [← BitVec.toNat_inj,len];change _ = 0 ↔ _;omega
  unfold Vget.width widthAt
  by_cases pos : 0 < (window .extra wire).length
  · rw [if_neg (mt empty.mp (fun h => h pos)),dif_pos pos]
    have eq : read (b.slot p) = (window .extra wire)[0].toBitVec := by
      simpa [Quic.Equal.address] using h 0 pos
    rw [eq]
  · rw [if_pos (empty.mpr pos),dif_neg pos]

theorem identify (linked : l.linkedEntry = (linkMap p).entry)
    (loc : Located l calls b) (bind : Resolved l calls)
    (h : Stores read (b.slot p) (window .extra wire)) :
    publicKey (calls (site p)) (childSP p b) (b.slot p) (arg p b 16) (arg p b 24)
      (clipped .extra wire) read = key p b wire := by
  have body : (calls (site p)).actualEntry = b.child .pair := (Call.extra.target loc).symm
  unfold publicKey key
  rw [body,leaf loc bind,resume linked loc bind,firstWidth h,length]
  dsimp only
  congr 1
  let i := widthAt (window .extra wire) 0
  change (if i < (window .extra wire).length then
    2 ^ ((read (relativeAddress (b.slot p) i)).toNat / 64) else 0) = widthAt _ i
  unfold widthAt
  split
  · rename_i hi
    rw [show read (relativeAddress (b.slot p) i) = _ from h i hi]
  · rfl

end Quic.FrameAck.Registered.PairCall
