import Proofs.QuicCertExtsDelta
import Proofs.QuicCertExtsCapacity
import Proofs.QuicCertExtsPacked

namespace Quic.CertExts.Registered
open EthLib.Serialization
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
open Quic.StreamDropRx (readLE_agree)
variable {p : Profile} {b : Buffers} {m q orig : Bytes} {i n d : Nat} {x : Input}

/-- A table row records a nonempty OID in the original input, with both
    the offset from the aligned base and the length in little endian. -/
structure Row (p : Profile) (b : Buffers) (orig m : Bytes) (j : Nat) (k : Key) : Prop where
  nonempty : 0 < k.length
  length : k.length ≤ 2048
  index : ∃ off < 2056, Window b orig off ⟨k.toArray⟩ ∧
    readLE m ((b.stage p).toNat + 96 + 4*j) 2 = off ∧
    readLE m ((b.stage p).toNat + 96 + 4*j + 2) 2 = k.length

def Table (p : Profile) (b : Buffers) (orig m : Bytes) (seen : List Key) :=
  ∀ j (hj : j < seen.length), Row p b orig m j seen[j]

theorem Table.empty : Table p b orig m [] := fun _ h => by contradiction

theorem Table.preserve {seen : List Key} (h : Table p b orig m seen)
    (eq : ∀ j, (b.stage p).toNat + 96 ≤ j →
      j < (b.stage p).toNat + 96 + 4*seen.length → m j = q j) :
    Table p b orig q seen := by
  intro j hj
  obtain ⟨pos,len,off,lt,w,a,c⟩ := h j hj
  refine ⟨pos,len,off,lt,w,?_,?_⟩
  · refine Eq.trans (readLE_agree ?_) a
    intro k hk
    exact (eq _ (by omega) (by omega)).symm
  · refine Eq.trans (readLE_agree ?_) c
    intro k hk
    exact (eq _ (by omega) (by omega)).symm

theorem Table.below {seen : List Key} (h : Table p b orig m seen)
    {lo hi : Nat} (delta : ChangedWithin lo hi m q) (fit : hi ≤ (b.stage p).toNat+96) :
    Table p b orig q seen := by
  apply h.preserve
  intro j l _
  apply Classical.byContradiction
  intro neq
  have := delta j (Ne.symm neq)
  omega

structure Scan (p : Profile) (b : Buffers) (orig m : Bytes) (input : Input)
    (base : Nat) (body : Input) (pos : Nat) (st : ScanState) : Prop where
  bytes : Window b orig (b.start+base) body
  fits : base + body.size = input.size
  position : pos ≤ body.size
  cursor : st.cursor = base + pos
  capacity : st.seen.length * 7 ≤ pos
  acc : Accumulator p b m st.result
  table : Table p b orig m st.seen

variable {body : Input} {base pos : Nat} {st : ScanState}

theorem Scan.work (h : Scan p b orig m x base body pos st)
    (g : Geometry p b) (w : Work p b m q) : Scan p b orig q x base body pos st :=
  { h with acc := h.acc.work g w, table := h.table.below w (by omega) }

theorem Window.value {h : Der.Header} (w : Window b orig i x) (lim : x.size ≤ 2048)
    (e : next x n = some h) : Window b orig (i+h.start) (h.value x).content :=
  w.cut (next_bounds lim e).2.2.1 (next_bounds lim e).2.2.2

theorem startScan {h : Der.Header} (src : Source b orig x) (e : next x 0 = some h)
    (stop : h.stop = x.size) (a : Accumulator p b m reject) :
    Scan p b orig m x h.start (h.value x).content 0 (.initial h.start) := by
  refine ⟨src.borrow.value src.limit e,?_,Nat.zero_le _,rfl,Nat.le_refl _,a,Table.empty⟩
  have bound := (next_bounds src.limit e).2.2.1
  rw [(sizes src.limit e).2]
  omega

theorem natWord {i j : Nat} (a : i < 2^64) (c : j < 2^64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c] using congrArg BitVec.toNat h
  · intro h;rw [h]

theorem tagNe (tag value : UInt8) :
    (BitVec.ofNat 64 tag.toNat ≠ BitVec.ofNat 64 value.toNat) ↔ tag ≠ value := by
  rw [ne_eq,natWord (by have := tag.toNat_lt;omega) (by have := value.toNat_lt;omega),UInt8.toNat_inj]

theorem endNe (src : Source b orig x) {off : Nat} (h : off ≤ x.size) :
    (BitVec.ofNat 64 (b.start+off) ≠ BitVec.ofNat 64 (b.start+x.size)) ↔ off ≠ x.size := by
  have := src.stopFits
  rw [ne_eq,natWord (by omega) (by omega),Nat.add_left_cancel_iff]

theorem Scan.atEnd (h : Scan p b orig m x base body pos st) (src : Source b orig x) :
    BitVec.ofNat 64 (b.start + base + pos) = BitVec.ofNat 64 (b.start+x.size) ↔ pos = body.size := by
  have := src.stopFits
  have := h.fits
  have := h.position
  rw [natWord (by omega) (by omega)]
  omega

end Quic.CertExts.Registered
