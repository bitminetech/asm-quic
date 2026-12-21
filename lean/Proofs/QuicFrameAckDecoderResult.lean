import Proofs.QuicFrameAckDecoderData
import Proofs.QuicV3Baseline

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)
open Quic.Put24.Contract (Load)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Selector observations depend only on bytes at the current packet suffix. -/
def tags : Nat → Wire → List Nat
  | 0,_ => []
  | _+1,[] => []
  | k+1,x::xs =>
    let n := 2 ^ (x.toBitVec.toNat / 64)
    n :: tags k ((x::xs).drop n)

namespace TripleSite

variable {p : Profile} {b : Buffers} {i : Nat} {m : Bytes} {read : Address → BitVec 8}
    {wire : Wire} (j : TripleSite)

theorem wireEq (g : Geometry p b)
    (same : ∀ v, b.input.Contains v → read v = byte m v) (i : Nat) :
    (j.args p b i).input read = bytesAt b m i := by
  unfold V3.Args.input bytesAt Vget.wireBytes
  apply List.map_congr_left
  intro k hk
  have := g.bounded
  change k ∈ List.range (BitVec.ofNat 64 (b.stop-i)).toNat at hk
  rw [List.mem_range,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hk
  have hit := Quic.HeapAlloc.Registered.offset_in g.input
    (inside_offset g.input (d := i) (w := b.stop-i) (by change i+_ ≤ b.stop;omega) (by omega)) hk
  exact congrArg UInt8.ofBitVec (same _ hit)

theorem selectors (g : Geometry p b)
    (same : ∀ v, b.input.Contains v → read v = byte m v) (k pos : Nat) :
    V3.selectors (j.args p b i) read k pos = tags k (bytesAt b m pos) := by
  induction k generalizing pos with
  | zero => rfl
  | succ k ih =>
    rw [V3.selectors]
    change (if pos < b.stop then _ else _) = _
    split
    · rename_i lt
      have len := bytesAt_length (m := m) (i := pos) g
      have head : (bytesAt b m pos)[0]? =
          some (UInt8.ofBitVec (read ((j.args p b i).byte pos))) := by
        have ptr := inside_offset g.input (d := pos) (w := 1) lt (by decide)
        have hit : b.input.Contains ((j.args p b i).byte pos) :=
          submem ptr (by change (Region.mk ((j.args p b i).byte pos) 1).Contains _
                         simp [Region.Contains])
        rw [same _ hit,List.getElem?_eq_getElem (by omega)]
        simp [bytesAt,Vget.wireBytes,Vget.relativeAddress,V3.Args.byte,atByte,args]
      obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil
        (show bytesAt b m pos ≠ [] from fun h => by rw [h,List.length_nil] at len;omega)
      rw [hx,List.getElem?_cons_zero] at head
      rw [hx,tags,← hx]
      simp only [Option.some.inj head,UInt8.toBitVec_ofBitVec,ih,bytesAt_suffix g]
    · rename_i ge
      have empty : bytesAt b m pos = [] := List.length_eq_zero_iff.mp (by rw [bytesAt_length g]; omega)
      rw [empty,tags]

def Decoded (p : Profile) (b : Buffers) (i : Nat) (wire : Wire) (m : Bytes)
    (status : Option Address) : Prop :=
  match triple wire with
  | none => status = some 2
  | some (x,y,z,rest) =>
    let next := i + (wire.length - rest.length)
    next ≤ b.stop ∧ status = some 0 ∧
      V3.Published (j.args p b i) (wordAt m)
        [BitVec.ofNat 64 x,BitVec.ofNat 64 y,BitVec.ofNat 64 z,BitVec.ofNat 64 next]

theorem decoded {status : Option Address} {word : Address → Address}
    (eq : ∀ k, k < 4 → word ((j.args p b i).slot k) = wordAt m ((j.args p b i).slot k))
    (ok : match V3.reference i wire with
      | .ok (vs,next) => vs.length = 3 ∧ next ≤ b.stop ∧ status = some 0 ∧
          V3.Published (j.args p b i) word (vs ++ [BitVec.ofNat 64 next])
      | .error code => code = 2 ∧ status = some 2) :
    j.Decoded p b i wire m status := by
  rw [triple_v3] at ok
  unfold Decoded
  cases he : triple wire with
  | none => rw [he] at ok; exact ok.2
  | some a =>
    obtain ⟨x,y,z,rest⟩ := a
    rw [he] at ok
    obtain ⟨_,le,success,pub⟩ := ok
    refine ⟨le,success,?_⟩
    intro k hk
    rw [← eq k hk]
    exact pub k hk

end TripleSite
end Quic.FrameAck.Registered
