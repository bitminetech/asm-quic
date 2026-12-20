import Proofs.QuicStreamOutRecordArea

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.StreamDropRx (readLE_succ readLE_bound)

structure RecordData (b : Buffers) (m : Bytes) (count : UInt64) : Prop where
  used : wordAt m (b.packet+48) = count.toBitVec
  generation : (wordAt m b.stream).setWidth 32 = b.q.generation.toBitVec
  space : count.toNat < AddRef.capacity

variable {p : Profile} {b : Buffers} {m t : Bytes} {count : UInt64}
    {slots : List (Nat × Address)}

theorem RecordData.live (data : RecordData b m count) (g : Geometry p b)
    (bank : Installed p b m t slots) : RecordData b t count := by
  have gen : wordAt t b.stream = wordAt m b.stream :=
    sameWord g.slot (includes (by change 8 ≤ 352;decide))
      (fun v hit => bank.state g (Quic.StreamFree.Registered.submem g.streamRange hit))
  exact ⟨(sameWord g.record g.usedRange (fun _ => bank.record g)).trans data.used,
    by rw [gen];exact data.generation,data.space⟩

private theorem splitWord (m : Bytes) (a : Nat) :
    readLE m a 8 = readLE m a 4 + 2^32 * readLE m (a+4) 4 := by
  rw [readLE_succ m a 7,readLE_succ m _ 6,readLE_succ m _ 5,readLE_succ m _ 4,
    readLE_succ m a 3,readLE_succ m _ 2,readLE_succ m _ 1,readLE_succ m _ 0]
  have h : readLE m (a+1+1+1+1) 0 = 0 := rfl
  rw [h,show a+1+1+1+1 = a+4 from rfl]
  omega

theorem RecordData.low (data : RecordData b m count) :
    readLE m b.stream.toNat 4 = b.q.generation.toNat := by
  have eq := congrArg BitVec.toNat data.generation
  simp only [wordAt,BitVec.toNat_setWidth,BitVec.toNat_ofNat,UInt32.toNat_toBitVec] at eq
  have full : readLE m b.stream.toNat 8 < 2^64 := readLE_bound _ _ _
  rw [Nat.mod_eq_of_lt full,splitWord] at eq
  have bound : readLE m b.stream.toNat 4 < 2^32 := readLE_bound _ _ _
  omega

end Quic.StreamOut.Registered
