import Proofs.QuicCertExtsResultSlots

namespace Quic.CertExts.Registered
open Quic.HeapAlloc (Bytes Write)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten)
open Quic.Baseline

variable {p : Profile} {b : Buffers} {m q : Bytes} {x y z : UInt8}

def putOctet (m : Bytes) (ptr : Address) (x : UInt8) : Bytes :=
  (Write.mk ptr.toNat 1 x.toNat).apply m

theorem putOctet.eq (m : Bytes) (ptr : Address) (x : UInt8) :
    putOctet m ptr x ptr.toNat = x := by
  simp [putOctet,Write.apply,EthLib.Base.ByteOrder.toLE,Vector.getD]

theorem putOctet.ne (m : Bytes) (ptr : Address) (x : UInt8) {i : Nat} (h : i ≠ ptr.toNat) :
    putOctet m ptr x i = m i := by
  unfold putOctet Write.apply;dsimp only;rw [if_neg (by omega)]

def policyBuffer (p : Profile) (b : Buffers) (m : Bytes) (x y z : UInt8) : Bytes :=
  let u := putOctet m (b.slot p 64) x
  let v := putOctet u (b.slot p 65) y
  written (putOctet v (b.slot p 66) z) (b.slot p 72) 3

structure PolicyData (p : Profile) (b : Buffers) (m : Bytes) (x y z : UInt8) : Prop where
  one : m (b.slot p 64).toNat = x
  two : m (b.slot p 65).toNat = y
  three : m (b.slot p 66).toNat = z
  count : wordAt m (b.slot p 72) = 3

theorem policyBuffer_ok (g : Geometry p b) (m : Bytes) (x y z : UInt8) :
    ChangedWithin ((b.stage p).toNat+64) ((b.stage p).toNat+80) m (policyBuffer p b m x y z) ∧
    PolicyData p b (policyBuffer p b m x y z) x y z := by
  have a := g.stageOffset (off := 64) (by decide)
  have c := g.stageOffset (off := 65) (by decide)
  have d := g.stageOffset (off := 66) (by decide)
  have e := g.stageOffset (off := 72) (by decide)
  let u := putOctet m (b.slot p 64) x
  let v := putOctet u (b.slot p 65) y
  let t := putOctet v (b.slot p 66) z
  have octets : ChangedWithin ((b.stage p).toNat+64) ((b.stage p).toNat+80) m t := by
    refine ChangedWithin.chain (q := u) ?_ (ChangedWithin.chain (q := v) ?_ ?_)
    all_goals exact ChangedWithin.store _ _ (by omega) (by omega)
  have last : ChangedWithin ((b.stage p).toNat+72) ((b.stage p).toNat+80)
      t (policyBuffer p b m x y z) := ChangedWithin.store _ _ (by omega) (by omega)
  have unchanged (j : Nat) (lt : j < (b.stage p).toNat+72) : policyBuffer p b m x y z j = t j :=
    Classical.byContradiction (fun ne => Nat.not_le_of_gt lt (last j ne).1)
  refine ⟨octets.chain (fun j h => by have := last j h;omega),?_,?_,?_,wordWritten _ _ _⟩
  · rw [unchanged _ (by omega)]
    unfold t v u
    rw [putOctet.ne _ _ _ (by omega),putOctet.ne _ _ _ (by omega),putOctet.eq]
  · rw [unchanged _ (by omega)]
    unfold t v
    rw [putOctet.ne _ _ _ (by omega),putOctet.eq]
  · rw [unchanged _ (by omega)];exact putOctet.eq _ _ _

theorem PolicyData.slice (h : PolicyData p b m x y z) (read : Address → BitVec 8)
    (eq : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v)) :
    ExtUnderstood.slice read (b.slot p 64) 3 = [x,y,z] := by
  have at1 : b.slot p 64 + 1 = b.slot p 65 := b.slotAdd p 64 1
  have at2 : b.slot p 65 + 1 = b.slot p 66 := b.slotAdd p 65 1
  have byte (v : Address) : UInt8.ofNat (read v).toNat = m v.toNat := by
    rw [eq];simp
  simp only [ExtUnderstood.slice,at1,at2,byte,h.one,h.two,h.three]

theorem PolicyData.returnCell (h : PolicyData p b m x y z) (g : Geometry p b)
    (w : ChangedWithin (workStart p b) ((b.stage p).toNat) m q) :
    PolicyData p b q x y z := by
  have same (k : Nat) (lt : k < 1264) : q (b.slot p k).toNat = m (b.slot p k).toNat := by
    apply Classical.byContradiction
    intro ne
    have := w _ ne
    rw [g.stageOffset lt] at this
    omega
  refine ⟨(same 64 (by decide)).trans h.one,(same 65 (by decide)).trans h.two,
    (same 66 (by decide)).trans h.three,?_⟩
  rw [ChangedWithin.word w (.inr (by rw [g.stageOffset (by decide)];omega)),h.count]

end Quic.CertExts.Registered
