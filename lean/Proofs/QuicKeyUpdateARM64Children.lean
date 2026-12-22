import Proofs.QuicKeyUpdateARM64Resident
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}

theorem Entry.workAligned (e : Entry base s) : inner s &&& 15#64 = 0#64 := by
  have h : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using e.aligned
  have aligned := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at aligned
  change s.sp.toNat &&& (2^4-1) = 0 at aligned
  rw [Nat.and_two_pow_sub_one_eq_mod] at aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,innerNat e]
  change (s.sp.toNat-144) &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := e.room
  omega

theorem Resident.align (h : Resident base s t) (e : Entry base s) :
    t.spAligned = true := by simpa [State.spAligned,h.sp] using e.workAligned

theorem samePointers (pub : Public s x) (base : Address) : pointers base s = pointers base x := by
  obtain ⟨sp,c,_,_⟩ := pub
  simp only [pointers,c,sp,inner]

theorem tempSpan (e : Entry base s) :
    Quic.ExpandLabel.Span (inner s-1408) 1408 (inner s) 32 := by
  have := e.room
  have := s.sp.isLt
  have b := innerNat e
  have z := Quic.ExpandLabel.ARM64.minusNat (inner s) 1408 (by omega)
  change (inner s-1408).toNat = _ at z
  refine ⟨by omega,?_⟩
  unfold within
  intros
  omega

end Quic.KeyUpdate.ARM64
