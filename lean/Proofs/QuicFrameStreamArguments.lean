import Proofs.QuicFrameStreamSelectors
import Proofs.QuicFrameStreamRecord
import Proofs.QuicDropSpaceRecordsWords

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {r : Resources b m}
  {o : Owned r} {h : Header}

theorem decodedFacts (g : Geometry p b) (ok : decoded r = some h) :
    h.offset < 2^64 ∧ h.fin = finBit r.q := by
  have cap := r.cap
  have base := r.ordered
  rw [decoded_eq g] at ok
  obtain ⟨r₁,x⟩ := scan (cpuRead m) b.packet r.q.stop r.q.first cap true
  match r₁ with
  | none =>
    obtain ⟨_,fail⟩ := x.truncated cap
    simp [fields,fail] at ok
  | some (id,j) =>
    obtain ⟨r₂,y⟩ := scan (cpuRead m) b.packet r.q.stop j cap (offsetBit r.q)
    match r₂ with
    | none =>
      have fail := y.missing cap
      cases x with
      | read _ _ _ raw => simp [fields,raw,fail] at ok
    | some (off,k) =>
      obtain ⟨r₃,z⟩ := scan (cpuRead m) b.packet r.q.stop k cap (lengthBit r.q)
      match r₃ with
      | none =>
        have fail := z.missing cap
        cases x with
        | read _ _ _ raw => simp [fields,raw,y.fieldValue,finish,fail] at ok
      | some (len,l) =>
        rw [fieldResult cap base x y z] at ok
        split at ok
        · cases ok
          exact ⟨Nat.lt_trans off.isLt (by decide),rfl⟩
        · contradiction

theorem skipMask (g : Geometry p b) (ok : decoded r = some h) :
    BitVec.ofNat 64 h.cursor &&& 7#64 = BitVec.ofNat 64 h.skip := by
  have bd := (headerBounds g ok).2.2.1
  have cap := r.cap
  unfold Header.next at bd
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change h.cursor &&& (2^3 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Header.skip,BitVec.toNat_ofNat]
  omega

theorem baseMask (g : Geometry p b) (ok : decoded r = some h) :
    BitVec.ofNat 64 h.cursor &&& 18446744073709551608#64 = BitVec.ofNat 64 h.base := by
  let x := BitVec.ofNat 64 h.cursor
  have apart : (x &&& ~~~7#64) &&& (x &&& 7#64) = 0#64 := by
    rw [BitVec.and_comm x 7#64,← BitVec.and_assoc,BitVec.and_assoc x,
      BitVec.and_comm (~~~7#64),BitVec.and_not_self]
    simp
  have joined : (x &&& ~~~7#64) + (x &&& 7#64) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ apart,← BitVec.and_or_distrib_left,
      BitVec.not_or_self,BitVec.and_allOnes]
  have sum : BitVec.ofNat 64 h.base + BitVec.ofNat 64 h.skip = x := by
    rw [← BitVec.ofNat_add,(headerBounds g ok).2.2.2.2.1]
  change x &&& ~~~7#64 = _
  rw [← skipMask g ok] at sum
  have eq := joined.trans sum.symm
  have cancel := congrArg (fun v => v - (x &&& 7#64)) eq
  simpa only [x,BitVec.add_sub_cancel] using cancel

theorem finMask (g : Geometry p b) (ok : decoded r = some h) :
    BitVec.ofNat 64 r.q.kind &&& 1#64 = BitVec.ofNat 64 h.size.fin := by
  rw [(requestBits r.q r.lo r.hi).2.2.2.2,Header.size,(decodedFacts g ok).2]
  cases finBit r.q <;> rfl

def argsWords (q : Request) (h : Header) : List Address :=
  [BitVec.ofNat 64 q.conn, BitVec.ofNat 64 h.id.val, BitVec.ofNat 64 h.offset,
    BitVec.ofNat 64 h.count, BitVec.ofNat 64 h.skip, BitVec.ofNat 64 h.size.fin]

theorem wordRead (g : Geometry p b) {n d : Nat} (hi : n < 2^64) (hd : d+8 ≤ 48)
    (val : wordAt mem (b.args p + BitVec.ofNat 64 d) = BitVec.ofNat 64 n) :
    readLE mem (b.inner.request.toNat + d) 8 = n := by
  have eq := congrArg BitVec.toNat val
  unfold wordAt at eq
  have cap : readLE mem (b.args p + BitVec.ofNat 64 d).toNat 8 < 2^64 := DropSpaceRecords.readBound _ _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,g.args_pos _ hd] at eq
  rw [g.receiverArgs]
  exact eq

theorem staged (g : Geometry p b) (ok : decoded r = some h) (keep : View b mem m)
    (ws : Records p b mem (argsWords r.q h)) (o : Owned r) : Staged o h mem := by
  have bd := headerBounds g ok
  have cap := r.cap
  have next := bd.2.2.1
  have payload := bd.2.2.2.2.2.2
  have small := bd.2.2.2.2.2.1
  unfold Header.next at next
  have owner : r.q.conn < 2^64 := by rw [← r.conn]; exact DropSpaceRecords.readBound _ _
  have fin : h.size.fin < 2^64 := by simp only [Header.size]; split <;> decide
  refine ⟨ok,?_,?_,wordRead g (d := 0) owner (by decide) (ws 0 (by simp [argsWords])),
    wordRead g (d := 8) (Nat.lt_trans h.id.isLt (by decide)) (by decide) (ws 1 (by simp [argsWords])),
    wordRead g (d := 16) (decodedFacts g ok).1 (by decide) (ws 2 (by simp [argsWords])),
    wordRead g (d := 24) (by omega) (by decide) (ws 3 (by simp [argsWords])),
    wordRead g (d := 32) (by omega) (by decide) (ws 4 (by simp [argsWords])),
    wordRead g (d := 40) fin (by decide) (ws 5 (by simp [argsWords]))⟩
  · intro i hi
    let v := b.state + BitVec.ofNat 64 i
    have pos : v.toNat = b.state.toNat + i :=
      HeapAlloc.Registered.offset_nat (w := 1) (d := i) g.state hi (by decide)
    have hit : b.arena.Contains v := by simp only [Region.Contains,Buffers.arena,pos];omega
    unfold view
    rw [← pos]
    exact (keep v (.inr (.inl hit))).symm
  · intro i hi
    have enough := r.extent
    let v := b.packet + BitVec.ofNat 64 (h.base+i)
    have pos : v.toNat = b.packet.toNat + (h.base+i) :=
      HeapAlloc.Registered.offset_nat (w := 1) (d := h.base+i) g.source
        (by change h.base+i+1 ≤ b.capacity;omega) (by decide)
    have ptr : (b.receiver h).data.toNat = b.packet.toNat + h.base :=
      HeapAlloc.Registered.offset_nat (w := 1) (d := h.base) g.source
        (by change h.base+1 ≤ b.capacity;omega) (by decide)
    have hit : b.source.Contains v := by simp only [Region.Contains,Buffers.source,pos];omega
    dsimp only [view]
    rw [ptr,Nat.add_assoc,← pos]
    exact (keep v (.inr (.inr (.inr hit)))).symm

end Quic.FrameStream.Registered
