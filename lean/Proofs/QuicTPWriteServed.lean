import Proofs.QuicTPWriteTicket
import Proofs.QuicTPWritePacket

namespace Quic.TPWrite.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamDropRx (readLE_agree)

def IntegerArea (p : Profile) (b : Buffers) (v : Address) :=
  (childStack p b).Contains v ∨ (Region.mk (field p b 32) 32).Contains v

structure Served (p : Profile) (b : Buffers) (m t : Bytes) (key v : Varint) : Prop where
  kept : ∀ a : Address, ¬ IntegerArea p b a → t a.toNat = m a.toNat
  size : wordAt t (field p b 32) = BitVec.ofNat 64 (TPInt.encode key v).length
  wire : ∀ i (hi : i < (TPInt.encode key v).length),
    t ((field p b 40).toNat+i) = (TPInt.encode key v)[i]

variable {p : Profile} {b : Buffers} {key v : Varint} {m t : Bytes}

theorem Geometry.outFit (g : Geometry p b) :
    inside (b.scratch p) (field p b 32) 32 :=
  (g.workFit (by decide) (by decide) (by decide)).1

theorem Geometry.loanFit (g : Geometry p b) {a} (h : IntegerArea p b a) :
    (b.scratch p).Contains a :=
  h.elim (fun ok => submem g.stackLoan ok) (fun ok => submem g.outFit ok)

theorem Geometry.wireByte (g : Geometry p b) {i : Nat} (hi : i < 24) :
    (field p b 32 + 8 + BitVec.ofNat 64 i).toNat = (field p b 40).toNat+i := by
  have eq : field p b 32 + 8 = field p b 40 := by rw [field,field,BitVec.add_assoc]; rfl
  rw [eq]
  exact offset_nat (g.workValid (i := 40) (n := 24) (by decide) (by decide) (by decide))
    (d := i) (w := 1) hi (by decide)

theorem Geometry.unchanged (g : Geometry p b) {a : Address} (outside : ¬ IntegerArea p b a)
    {n : Nat} (bound : n ≤ nestedFrame p + p.stack) :
    (∀ i < n, a ≠ b.stackBase p + BitVec.ofNat 64 i) ∧
    (∀ i < 32, a ≠ field p b 32 + BitVec.ofNat 64 i) := by
  constructor
  · intro i hi eq
    apply outside
    left
    have valid := subvalid g.scratch g.stackLoan
    rw [eq,← g.stackLayout.1]
    apply offset_in valid (w := (childStack p b).size) ⟨Nat.le_refl _,Nat.le_refl _⟩
    rw [show (childStack p b).size = nestedFrame p + p.stack by cases p <;> rfl]
    omega
  · intro i hi eq
    apply outside
    right
    rw [eq]
    exact offset_in (subvalid g.scratch g.outFit) (w := 32) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi

theorem Served.packet (h : Served p b m t key v) (g : Geometry p b) : SamePacket b m t := by
  intro j hj
  have eq : (b.answer + 8 + BitVec.ofNat 64 j).toNat = (b.answer + 8).toNat + j :=
    offset_nat g.state (d := j) (w := 1) hj (by decide)
  rw [← eq]
  apply h.kept
  intro hit
  apply g.stateApart (r := b.stack p) (by simp) _ _
    (submem (Geometry.scratchStack p b) (g.loanFit hit))
  simp only [Region.Contains,Buffers.arena,eq]
  omega

theorem Served.word (h : Served p b m t key v) (g : Geometry p b) {a : Address}
    (fit : a.toNat+8 ≤ 2^64) (localSlot : (b.fp p).toNat ≤ a.toNat)
    (apart : a.toNat+8 ≤ (field p b 32).toNat ∨ (field p b 32).toNat+32 ≤ a.toNat) :
    wordAt t a = wordAt m a := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  have eq : (a + BitVec.ofNat 64 i).toNat = a.toNat+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [← eq]
  apply h.kept
  have := g.stackLayout.2
  simp only [IntegerArea,Region.Contains,eq]
  omega

theorem Served.fieldWord (h : Served p b m t key v) (g : Geometry p b) {i : Nat}
    (fit : i+8 ≤ 32) (al : i%8 = 0) :
    wordAt t (field p b i) = wordAt m (field p b i) := by
  have w := g.workFit (i := i) (n := 8) (by omega) (by decide) al
  have := (g.workFit (i := 32) (n := 32) (by decide) (by decide) (by decide)).2.1
  have eq := w.2.1
  apply h.word g (a := field p b i) (subvalid g.scratch w.1) <;> omega

end Quic.TPWrite.Registered
