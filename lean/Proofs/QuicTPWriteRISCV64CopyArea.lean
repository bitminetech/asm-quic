import Proofs.QuicTPWriteRISCV64ByteLoop
import Proofs.QuicTPWriteRISCV64WordLoop
import Proofs.QuicTPIntRISCV64CopySelect

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside)
variable {j : Fin 4} {c : CopyMaterial} {p : Address} {n : Nat}

def src (c : CopyMaterial) : Region := ⟨c.pointers.src,c.wire.length⟩
def dst (c : CopyMaterial) : Region := ⟨c.pointers.dst,c.wire.length⟩
def keepSource (a : Invocation) (c : CopyMaterial) (p : Nat) : Prop :=
  ∃ x, (src c).Contains x ∧ p = (a.physical x).toNat

def Holds (a : Invocation) (c : CopyMaterial) (s : RAMMachine) :=
  ∀ i (hi : i < c.wire.length),
    s.mem[(a.physical (c.pointers.src + BitVec.ofNat 64 i)).toNat]? = some c.wire[i]

structure CopyArea (a : Invocation) (c : CopyMaterial) : Prop where
  bound : c.wire.length ≤ 24
  source : inside (a.b.scratch .linuxRV) c.pointers.src c.wire.length
  target : inside (a.b.scratch .linuxRV) c.pointers.dst c.wire.length
  disjoint : (dst c).Disjoint (src c)
  physical : ∀ i < c.wire.length, c.physical i = a.physical (c.pointers.dst + BitVec.ofNat 64 i)
  represented : CopyWordsRepresent c

theorem CopyArea.sourceValid (h : CopyArea a c) (e : Loaded l a) : (src c).Valid :=
  subvalid e.geometry.scratch h.source

theorem CopyArea.destValid (h : CopyArea a c) (e : Loaded l a) : (dst c).Valid :=
  subvalid e.geometry.scratch h.target

theorem CopyArea.write (h : CopyArea a c) (e : Loaded l a) {i : Nat} (hi : i < c.wire.length) :
    canWrite a.b (c.pointers.dst + BitVec.ofNat 64 i) 1 :=
  ⟨by decide,Nat.mod_one _,.inr (.inr (subinside h.target
    (inside_offset (h.destValid e) (d := i) (w := 1) hi (by decide))))⟩

theorem CopyArea.free (h : CopyArea a c) (e : Loaded l a) {i p : Nat} (hi : i < c.wire.length)
    (hp : keepSource a c p) : p ≠ (c.physical i).toNat := by
  obtain ⟨x,hx,rfl⟩ := hp
  rw [h.physical i hi]
  intro alias
  have eq : c.pointers.dst + BitVec.ofNat 64 i = x := by
    simpa using e.writeInjective _ x _ (h.write e hi) 0 (by decide)
      (by simpa using BitVec.eq_of_toNat_eq alias.symm)
  exact h.disjoint _ (offset_in (h.destValid e) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi) (eq.symm ▸ hx)

theorem CopyArea.injective (h : CopyArea a c) (e : Loaded l a)
    (i j : Nat) (hi : i < c.wire.length) (hj : j < c.wire.length)
    (eq : c.physical i = c.physical j) : i = j := by
  rw [h.physical i hi,h.physical j hj] at eq
  have same : c.pointers.dst + BitVec.ofNat 64 i = c.pointers.dst + BitVec.ofNat 64 j := by
    simpa using e.writeInjective _ (c.pointers.dst+BitVec.ofNat 64 j) _
      (h.write e hi) 0 (by decide) (by simpa using eq)
  have ne := congrArg BitVec.toNat same
  have len := h.bound
  bv_omega

theorem CopyArea.agree (h : CopyArea a c) (e : Loaded l a) (live : Holds a c s)
    (eq : ∀ p, keepSource a c p → t.mem[p]? = s.mem[p]?) : Holds a c t := by
  intro i hi
  exact (eq _ ⟨_,offset_in (h.sourceValid e) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi,rfl⟩).trans (live i hi)

theorem masked8 (x : Address) (eq : x &&& 7 = 0) : x.toNat % 8 = 0 := by
  have val := congrArg BitVec.toNat eq
  rw [BitVec.toNat_and] at val
  change x.toNat &&& (2^3-1) = 0 at val
  rw [Nat.and_two_pow_sub_one_eq_mod] at val
  exact val

theorem copyAligned (p : CopyPointers) (al : copyMask p = 0) :
    p.dst.toNat % 8 = 0 ∧ p.src.toNat % 8 = 0 := by
  rw [copyMask,BitVec.and_or_distrib_right] at al
  have al := BitVec.or_eq_zero_iff.mp al
  exact ⟨masked8 _ al.1,masked8 _ al.2⟩

theorem copyBound (c : CopyMaterial) : 8 * copyWords c ≤ c.wire.length := by
  unfold copyWords
  split <;> omega

theorem copyEven {i : Nat} (lt : i < copyWords c) : copyMask c.pointers = 0 := by
  unfold copyWords at lt
  split at lt <;> simp_all

end Quic.TPWrite.RISCV64
