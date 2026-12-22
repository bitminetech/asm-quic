import Proofs.QuicKeyUpdateARM64CopyCall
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


open Quic.HkdfExtract (inside)

theorem saveTransfer (e : Entry base s) :
    Transfer base s (reg s 19+1608) 1944 48 := by
  refine ⟨by decide,by decide,by decide,
    (e.inputs.span (i:=1608) (k:=48) (by decide) (by decide)).bound,?_,?_⟩
  · intro a ha hb
    change within (field (pointers base s) 1944) 48 a at ha
    change within (field (pointers base s) 1608) 48 a at hb
    have := e.inputs.loc (i:=1944) (by decide)
    have := e.inputs.loc (i:=1608) (by decide)
    unfold within at *
    omega
  · intro i k h
    exact ⟨e.copyRead _ (.inl rfl) i k h,e.copyWrite _ (.inl rfl) i k h⟩

theorem moveTransfer (e : Entry base s) :
    Transfer base s (reg s 19+1896) 1608 48 := by
  refine ⟨by decide,by decide,by decide,
    (e.inputs.span (i:=1896) (k:=48) (by decide) (by decide)).bound,?_,?_⟩
  · intro a ha hb
    change within (field (pointers base s) 1608) 48 a at ha
    change within (field (pointers base s) 1896) 48 a at hb
    have := e.inputs.loc (i:=1608) (by decide)
    have := e.inputs.loc (i:=1896) (by decide)
    unfold within at *
    omega
  · intro i k h
    exact ⟨e.copyRead _ (.inr rfl) i k h,e.copyWrite _ (.inr rfl) i k h⟩

theorem secretTransfer (e : Entry base s) (d : Side) :
    Transfer base s (inner s) d.slot 32 := by
  refine ⟨by cases d <;> decide,by decide,by cases d <;> decide,(tempSpan e).bound,?_,?_⟩
  · exact fun a ha hb => (e.inputs.slotSpan d).apart a ha (e.inputs.scratch a hb)
  · exact fun i k h => ⟨e.workRead i k h,e.slotWrite d i k h⟩

theorem mask (z : Address) (h : z.toNat % 8 = 0) : z &&& 7#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change z.toNat &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem ptrAligned (e : Entry base s) {i : Nat} (fit : i < 2024) (al : i % 8 = 0) :
    field (pointers base s) i &&& 7#64 = 0 := by
  apply mask
  rw [e.inputs.loc fit]
  have := e.inputs.aligned
  omega

theorem workAligned (e : Entry base s) : inner s &&& 7#64 = 0 := by
  rw [show 7#64 = 15#64 &&& 7#64 by decide,← BitVec.and_assoc,e.workAligned,BitVec.zero_and]
  rfl

theorem alignedPair {x y : Address} (hx : x &&& 7#64 = 0) (hy : y &&& 7#64 = 0) :
    (x ||| y) &&& 7#64 = 0 := by
  rw [BitVec.and_or_distrib_right,hx,hy]
  rfl

theorem saveAligned (e : Entry base s) :
    ((reg s 19+1944) ||| (reg s 19+1608)) &&& 7#64 = 0 :=
  alignedPair (ptrAligned e (i:=1944) (by decide) (by decide))
    (ptrAligned e (i:=1608) (by decide) (by decide))

theorem moveAligned (e : Entry base s) :
    ((reg s 19+1608) ||| (reg s 19+1896)) &&& 7#64 = 0 :=
  alignedPair (ptrAligned e (i:=1608) (by decide) (by decide))
    (ptrAligned e (i:=1896) (by decide) (by decide))

theorem secretAligned (e : Entry base s) (d : Side) :
    (KeyUpdate.slot (pointers base s) d ||| inner s) &&& 7#64 = 0 :=
  alignedPair (ptrAligned e (i:=d.slot) (by cases d <;> decide) (by cases d <;> decide))
    (workAligned e)

theorem saveLength (base : Address) (s : State) (src : Address) (i : Nat) :
    (copyLog base s src i 48).length = 42 := by
  simp [copyLog,Quic.Copy.ARM64.expectedTrace,Quic.Copy.ARM64.loopTrace,
    Quic.Copy.ARM64.coreTrace,Quic.Copy.ARM64.chunkWidth]

theorem secretLength (base : Address) (s : State) (src : Address) (i : Nat) :
    (copyLog base s src i 32).length = 30 := by
  simp [copyLog,Quic.Copy.ARM64.expectedTrace,Quic.Copy.ARM64.loopTrace,
    Quic.Copy.ARM64.coreTrace,Quic.Copy.ARM64.chunkWidth]

#print axioms secretAligned
end Quic.KeyUpdate.ARM64
