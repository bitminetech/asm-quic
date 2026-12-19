import Proofs.QuicFrameStreamSnapshot

namespace Quic.FrameStream.Registered

open Quic.Baseline
open Quic.Vget (Word wireBytes relativeAddress tailBytes tagWidth)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

def offsetBit (q : Request) := bit q.kind 4
def lengthBit (q : Request) := bit q.kind 2
def finBit (q : Request) := bit q.kind 1

def enabled (present : Bool) := if present then 1 else 0
def counts (q : Request) := enabled (lengthBit q) + enabled (offsetBit q) + 1

theorem requestBits (q : Request) (lo : 8 ≤ q.kind) (hi : q.kind < 16) :
    counts q = 1 + q.kind / 4 % 2 + q.kind / 2 % 2 ∧
    true = decide (BitVec.ofNat 64 q.kind &&& 8#64 ≠ 0#64) ∧
    offsetBit q = decide (BitVec.ofNat 64 q.kind &&& 4#64 ≠ 0#64) ∧
    lengthBit q = decide (BitVec.ofNat 64 q.kind &&& 2#64 ≠ 0#64) ∧
    (BitVec.ofNat 64 q.kind &&& 1#64) = BitVec.ofNat 64 (finBit q).toNat := by
  have h : q.kind = 8 ∨ q.kind = 9 ∨ q.kind = 10 ∨ q.kind = 11 ∨ q.kind = 12 ∨
      q.kind = 13 ∨ q.kind = 14 ∨ q.kind = 15 := by omega
  unfold counts enabled lengthBit offsetBit finBit bit
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem wire_succ (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (positive : available ≠ 0#64) :
    wireBytes available readByte input =
      UInt8.ofBitVec (readByte input) :: tailBytes readByte input (available.toNat - 1) := by
  have hb : available.toNat ≠ 0 := fun h => positive (BitVec.eq_of_toNat_eq h)
  unfold wireBytes tailBytes
  conv => lhs; rw [show available.toNat = (available.toNat - 1) + 1 by omega]
  simp [List.range_succ_eq_map, relativeAddress, Nat.succ_eq_add_one]


def tags (f : V3.Bytes) (base : Word) (stop i n : Nat) :=
  widths n (V3.slice f base i stop)

def nextTags (p : Bool) (ts : List Nat) := if p then ts.tail else ts
def nextPos (p : Bool) (ts : List Nat) (i : Nat) := if p then i + ts.headD 0 else i
abbrev cut (p : Bool) (ts : List Nat) (i stop : Nat) :=
  p = true ∧ (stop ≤ i ∨ stop < i + ts.headD 0)

variable {f : V3.Bytes} {base : Word} {stop i n j : Nat} {p : Bool} {v : Varint}

theorem tags_head (n : Nat) (hi : i < stop) (cap : stop < 2^64) :
    tags f base stop i (n+1) =
      V3.span f base i :: widths n ((V3.slice f base i stop).drop (V3.span f base i)) := by
  have ne : BitVec.ofNat 64 (stop-i) ≠ 0#64 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_zero] at h
    omega
  unfold tags V3.slice V3.span
  rw [wire_succ _ _ _ ne]
  simp only [widths,tagWidth,UInt8.toNat_ofBitVec]

theorem tags_next (h : Scan f base stop i p (some (v,j))) (n : Nat)
    (start : i ≤ stop) (cap : stop < 2^64) :
    let ts := tags f base stop i (n + enabled p)
    ¬ cut p ts i stop ∧
    nextPos p ts i = j ∧ nextTags p ts = tags f base stop j n := by
  cases h with
  | absent => simp [cut,nextPos,nextTags,enabled]
  | read a fit val raw =>
    have size := V3.size f base i
    have ne : i < stop := by omega
    simp only [enabled,if_true,tags_head n ne cap,V3.tail _ _ _ _ _ cap fit,
      List.headD_cons,List.tail_cons,cut,nextPos,nextTags]
    refine ⟨fun u => by omega,?_⟩
    simp [tags]

theorem tags_cut (h : Scan f base stop i p none) (n : Nat) (cap : stop < 2^64) :
    cut p (tags f base stop i (n+enabled p)) i stop := by
  cases h with
  | short bad =>
    refine ⟨rfl,?_⟩
    by_cases hi : stop ≤ i
    · exact .inl hi
    · right
      simpa only [enabled,if_true,tags_head n (Nat.lt_of_not_ge hi) cap,List.headD_cons] using bad

theorem selectors_eq {b : Buffers} {m : Bytes} {prof : Profile} (g : Geometry prof b)
    (r : Resources b m) :
    selectors r = tags (cpuRead m) b.packet r.q.stop r.q.first (counts r.q) := by
  rw [selectors,tags,packetSlice g r,(requestBits r.q r.lo r.hi).1]

theorem decoded_eq {b : Buffers} {m : Bytes} {prof : Profile} (g : Geometry prof b)
    (r : Resources b m) :
    decoded r = fields r.q.stop (offsetBit r.q) (lengthBit r.q) (finBit r.q)
      (V3.slice (cpuRead m) b.packet r.q.first r.q.stop) := by
  rw [decoded,packetSlice g r,decode r.lo r.hi]
  rfl

end Quic.FrameStream.Registered
