import Proofs.QuicTPReadRISCV64CIDByteSites
import Proofs.QuicTPReadCIDRounds

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def cidByteLog (k : Identity) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 0),fetchWidth (address b.entry (cidByteOffset k + 0)) (cidByteOffset k + 0),[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 4),fetchWidth (address b.entry (cidByteOffset k + 4)) (cidByteOffset k + 4),[(.write,relativeAddress (b.slot .linuxRV) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 8),fetchWidth (address b.entry (cidByteOffset k + 8)) (cidByteOffset k + 8),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 10),fetchWidth (address b.entry (cidByteOffset k + 10)) (cidByteOffset k + 10),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 12),fetchWidth (address b.entry (cidByteOffset k + 12)) (cidByteOffset k + 12),[]⟩]

theorem cidByteScope (k : Identity) (e : Loaded l a)
    (seg : Segment a.b m cur last wire) (small : wire.length ≤ 20) (hi : i < wire.length) :
    Scoped .linuxRV a.b (cidByteLog k a.b cur i) := by
  have g := e.geometry
  have top : cidByteOffset k ≤ 828 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 0))
    (by change cidByteOffset k + 0 + _ ≤ 1088;have := (fw (cidByteOffset k + 0)).2;omega) (fw (cidByteOffset k + 0)).1 (singleAccess
      (x := (.read,relativeAddress cur i,1))
      (show reads .linuxRV a.b (relativeAddress cur i) 1 from seg.cidAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 4))
    (by change cidByteOffset k + 4 + _ ≤ 1088;have := (fw (cidByteOffset k + 4)).2;omega) (fw (cidByteOffset k + 4)).1 (singleAccess
      (x := (.write,relativeAddress (a.b.slot .linuxRV) i,1))
      (show writes .linuxRV a.b (relativeAddress (a.b.slot .linuxRV) i) 1 from g.cidAccess small hi))) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 8))
    (by change cidByteOffset k + 8 + _ ≤ 1088;have := (fw (cidByteOffset k + 8)).2;omega) (fw (cidByteOffset k + 8)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 10))
    (by change cidByteOffset k + 10 + _ ≤ 1088;have := (fw (cidByteOffset k + 10)).2;omega) (fw (cidByteOffset k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 12))
    (by change cidByteOffset k + 12 + _ ≤ 1088;have := (fw (cidByteOffset k + 12)).2;omega) (fw (cidByteOffset k + 12)).1 noAccess) ?_
  exact Scoped.empty

def cidBytePC (k : Identity) (wire : Wire) (i : Nat) :=
  if i < wire.length then cidByteOffset k else cidByteOffset k + 16

structure CIDByteAt (l : Load .linuxRV) (a : Invocation) (k : Identity)
    (origin s : RAMMachine) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  pc : At (a := a) l s (cidBytePC k wire i)
  src : HasWord s 5 (relativeAddress cur i)
  slot : HasWord s 6 (relativeAddress (a.b.slot .linuxRV) i)
  finish : HasWord s 24 (relativeAddress cur wire.length)
  kept : ∀ j ∉ [Register.PC,.nextPC,.x5,.x6,.x7], s.regs.get? j = origin.regs.get? j
  filled : StagedID .linuxRV a.b (bytes a origin) (bytes a s) wire i

def CIDKept (s t : RAMMachine) := ∀ j ∉ [Register.PC,.nextPC,.x5,.x6,.x7], t.regs.get? j = s.regs.get? j

theorem CIDKept.move {pos dst : Nat} {d b : Address} (h : CIDKept s t)
    (yes : xreg dst ∈ [Register.x5,.x6,.x7]) : CIDKept s (regStep b pos t dst d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  have ne : j ≠ xreg dst := by rintro rfl;exact hj (by simp [yes])
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem CIDKept.skip {pos : Nat} {b : Address} (h : CIDKept s t) : CIDKept s (skipStep b pos t) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold skipStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx]
  exact h j hj

theorem CIDKept.jump {pos : Nat} {d b : Address} (h : CIDKept s t) : CIDKept s (jumpStep b pos t d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold jumpStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx,read_put_other _ _ _ _ nx]
  exact h j hj

theorem CIDKept.store {pos n : Nat} {ptr b : Address} {d : BitVec (8*n)}
    (h : CIDKept s t) : CIDKept s (storeStep b pos t ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
  exact h j hj

theorem fillCIDByte {origin : RAMMachine} (e : Loaded l a) (h : StagedID .linuxRV a.b (bytes a origin) (bytes a s) wire i)
    (hi : i < wire.length) (off : Nat) :
    let dst := relativeAddress (a.b.slot .linuxRV) i
    StagedID .linuxRV a.b (bytes a origin)
      (bytes a (storeStep l.actualEntry off s (a.physical dst) 1 wire[i].toBitVec)) wire (i+1) := by
  intro dst
  have acc := (e.geometry.slot_part (i := i) (n := 1) (by have := h.limit;omega)
    (by have := h.limit;omega)).1
  have fit : dst.toNat + 1 ≤ 2^64 := subvalid e.geometry.scratch acc
  have ok : canWrite a.b dst 1 := ⟨by decide,by omega,.inr acc⟩
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 wire[i].toBitVec) =
      bytes a (patch s (a.physical dst) 1 wire[i].toBitVec) := bytes_mem_congr rfl
  rw [eq,store_bytes e fit ok]
  apply h.step e.geometry hi
  intro v
  change _ = if v = dst then _ else _
  by_cases same : v = dst
  · subst v
    unfold Quic.HeapAlloc.Write.apply
    dsimp only
    rw [if_pos (by omega),if_pos rfl,Nat.sub_self,toLE_shift 1 8 _ 0 (by decide)]
    simp
  · have ne : v.toNat ≠ dst.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    simp only [Quic.HeapAlloc.Write.apply,if_neg same,if_neg (show ¬ (dst.toNat ≤ v.toNat ∧ v.toNat < dst.toNat + 1) by omega)]

end Quic.TPRead.RISCV64
