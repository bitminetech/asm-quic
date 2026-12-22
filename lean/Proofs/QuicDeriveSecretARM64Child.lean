import Proofs.QuicDeriveSecretARM64Prefix
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


theorem savedRead {a : Address} {k : Nat} (h : s.mem.canRead a k = true) (n : Nat) :
    (saves s n).canRead a k = true := by
  unfold saves
  induction n with
  | zero => exact h
  | succ n ih => exact write64_preserves_read _ _ _ _ _ (write64_preserves_read _ _ _ _ _ ih)

theorem savedWrite {a : Address} {k : Nat} (h : s.mem.canWrite a k = true) (n : Nat) :
    (saves s n).canWrite a k = true := by
  unfold saves
  induction n with
  | zero => exact h
  | succ n ih => rw [savedMemory,write64_canWrite,write64_canWrite,ih]

theorem childAway (e : Entry base delta s) (h : free s p) :
    (child base s).mem.cells p = s.mem.cells p := by
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi h

theorem tlsNat (e : Entry base delta s) {i : Nat} (fit : i < 8168) :
    (offset (tls s) i).toNat = (tls s).toNat + i := by
  have endTLS : (tls s).toNat + 8168 ≤ 2^64 := e.hash.layout.extent
  unfold offset
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem tlsFree (e : Entry base delta s) {i : Nat} (fit : i < 8168) :
    free s (offset (tls s) i) := by
  unfold free
  rw [tlsNat e fit]
  have := e.separate
  omega

theorem childWord (e : Entry base delta s) (k : Nat) (fit : k ≤ 16) :
    (child base s).mem.read64 (tls s + 704 + BitVec.ofNat 64 k) =
      s.mem.read64 (tls s + 704 + BitVec.ofNat 64 k) := by
  apply read64_agrees
  intro i hi
  apply childAway e
  change free s (offset (tls s) 704 + BitVec.ofNat 64 k + BitVec.ofNat 64 i)
  rw [addOffset,addOffset]
  exact tlsFree e (by omega)

theorem childCount (e : Entry base delta s) : Native.countAt (child base s) = count s :=
  congrArg BitVec.toNat (childWord e 16 (by decide))

theorem childVisible (e : Entry base delta s) (f : Entry base delta t) (pub : Public s t) :
    Native.Public (child base s) (child base t) :=
  ⟨⟨rfl,congrArg (· - 96) pub.1,pub.2.1,rfl⟩,
    (childCount e).trans (pub.2.2.2.1.trans (childCount f).symm)⟩

theorem childLayout (e : Entry base delta s) :
    TlsLayout ((child base s).writeReg64 .sp ((child base s).sp-96)) := by
  have h := e.hash.layout
  have size := childWord e 0 (by decide)
  simp only [BitVec.add_zero] at size
  refine ⟨h.aligned,h.extent,(congrArg BitVec.toNat size).trans h.size,
    (congrArg BitVec.toNat (childWord e 8 (by decide))).trans h.offset,?_,
    savedRead (s:=s) h.readHeader 6,?_,savedWrite (s:=s) h.writeDigest 6,
    h.running,h.stackLower,h.stackAligned,savedRead (s:=s) h.stackRead 6,
    savedWrite (s:=s) h.stackWrite 6,h.separate⟩
  · exact Nat.le_trans (Nat.le_of_eq (childCount e)) h.count
  · change (saves s 6).canRead (tls s + 704 + 24) (Native.countAt (child base s)) = true
    rw [childCount e]
    exact savedRead (s:=s) h.readBytes 6

theorem childFetch (e : Entry base delta s) (n : Nat) (fit : n+4 ≤ 68) :
    (Quic.TlsHash.ARM64.program (hashPC base)).fetchMem (child base s).mem (offset (hashPC base) n) =
    (Quic.TlsHash.ARM64.program (hashPC base)).fetchMem s.mem (offset (hashPC base) n) := by
  apply fetch_agrees
  intro i hi
  rw [addOffset]
  exact childAway e (e.hashFree _ (by omega))

theorem childEntry (e : Entry base delta s) :
    Native.Entry (hashPC base) delta (child base s) := by
  have h := e.hash
  refine ⟨⟨h.aligned,h.frameAligned,fun i hi => savedWrite (s:=s) (h.grants i hi) 6,
    fun i hi => savedRead (s:=s) (h.readable i hi) 6,h.running,h.pc,?_,?_,?_,h.codeSeparate,
    childLayout e,⟨h.separate.stack,h.separate.code⟩,h.transcriptSeparate⟩,?_,h.stack,h.codeExtent,h.shaExtent,?_,
    h.shaStack,h.shaDigest,fun p hp => savedRead (s:=s) (h.inputRead p hp) 6,
    fun p hp => savedRead (s:=s) (h.stackRead p hp) 6,
    fun p hp => savedWrite (s:=s) (h.stackWrite p hp) 6,
    fun p hp => savedWrite (s:=s) (h.outputWrite p hp) 6⟩
  · have first := childFetch e 0 (by decide)
    simp [offset] at first
    exact ⟨first.trans h.saveImage.first,(childFetch e 4 (by decide)).trans h.saveImage.tail.fp,
      (childFetch e 8 (by decide)).trans h.saveImage.tail.save1,
      (childFetch e 12 (by decide)).trans h.saveImage.tail.save2,
      (childFetch e 16 (by decide)).trans h.saveImage.tail.save3,
      (childFetch e 20 (by decide)).trans h.saveImage.tail.save4,
      (childFetch e 24 (by decide)).trans h.saveImage.tail.save5⟩
  · exact ⟨(childFetch e 28 (by decide)).trans h.callImage.first,
      (childFetch e 32 (by decide)).trans h.callImage.second,
      (childFetch e 36 (by decide)).trans h.callImage.branch⟩
  · exact ⟨(childFetch e 40 (by decide)).trans h.restoreImage.fetch1,
      (childFetch e 44 (by decide)).trans h.restoreImage.fetch2,
      (childFetch e 48 (by decide)).trans h.restoreImage.fetch3,
      (childFetch e 52 (by decide)).trans h.restoreImage.fetch4,
      (childFetch e 56 (by decide)).trans h.restoreImage.fetch5,
      (childFetch e 60 (by decide)).trans h.restoreImage.finalPair,
      (childFetch e 64 (by decide)).trans h.restoreImage.ret⟩
  · apply Crypto.ARM64.Imported.codeLoaded_of_cells h.wrapperLoaded
    intro i hi
    exact childAway e (e.hashFree i hi)
  · apply Crypto.ARM64.Imported.codeLoaded_of_cells h.shaLoaded
    intro i hi
    rw [Crypto.ARM64.Imported.program_code_length] at hi
    exact childAway e (e.shaFree i hi)

#print axioms childEntry
end Quic.DeriveSecret.ARM64
