import Proofs.QuicCertExtsAccumulator

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
variable {p : Profile} {b : Buffers} {m q orig : Bytes} {i : Nat} {x : Input}

def descriptor (p : Profile) (b : Buffers) (m : Bytes) (i n : Nat) :=
  written (written m (b.stage p) (BitVec.ofNat 64 n)) (b.slot p 8) (BitVec.ofNat 64 i)

structure Arguments (p : Profile) (b : Buffers) (m : Bytes) (i n : Nat) : Prop where
  size : wordAt m (b.stage p) = BitVec.ofNat 64 n
  offset : wordAt m (b.slot p 8) = BitVec.ofNat 64 i

theorem descriptorOk (g : Geometry p b) (m : Bytes) (i n : Nat) :
    Work p b m (descriptor p b m i n) ∧
    Arguments p b (descriptor p b m i n) i n := by
  have addr := g.stageOffset (off := 8) (by decide)
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · unfold descriptor
    refine ChangedWithin.chain (ChangedWithin.store m _ ?_ ?_) (ChangedWithin.store _ _ ?_ ?_)
    all_goals try unfold workStart
    all_goals omega
  · unfold descriptor
    rw [wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]

theorem descSize {n : Nat} (h : Within b i n) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := h.stop;omega)]

theorem spanSubtract (i n : Nat) :
    BitVec.ofNat 64 (i+n) - BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  bv_omega

theorem Window.slice (w : Window b orig i x) (g : Geometry p b) (h : View b m orig)
    (read : Address → BitVec 8) (eq : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v)) :
    DerNext.slice read (b.base + BitVec.ofNat 64 i) x.data.toList.length = x.data.toList := by
  apply slice_eq
  intro j hj
  have hi : j < x.size := by rw [Array.length_toList] at hj; exact hj
  have stop := w.within.stop
  have pos : (b.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat = b.base.toNat + i + j := by
    rw [BitVec.toNat_add,w.within.cursor,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have byte := eq (b.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
  rw [pos,w.atByte g h hi] at byte
  rw [Array.getElem_toList]
  exact (congrArg UInt8.toBitVec byte).symm

theorem Window.listWithin (w : Window b orig i x) : Within b i x.data.toList.length := by
  rw [Array.length_toList]
  exact w.within

end Quic.CertExts.Registered
