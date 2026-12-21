import Proofs.QuicFrameAckRISCV64ByteSites
import Proofs.QuicFrameAckRounds

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

def byteLog (k : ReadKind) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),fetchWidth (address b.entry (byteOffset k + 0)) (byteOffset k + 0),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),fetchWidth (address b.entry (byteOffset k + 4)) (byteOffset k + 4),[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 8),fetchWidth (address b.entry (byteOffset k + 8)) (byteOffset k + 8),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),fetchWidth (address b.entry (byteOffset k + 12)) (byteOffset k + 12),[(.write,relativeAddress (b.slot .linuxRV) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 16),fetchWidth (address b.entry (byteOffset k + 16)) (byteOffset k + 16),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 18),fetchWidth (address b.entry (byteOffset k + 18)) (byteOffset k + 18),[]⟩]

theorem byteScope (k : ReadKind) (e : Loaded l a)
    (seg : Segment a.b m cur last wire) (hi : i < (window k wire).length) :
    Scoped .linuxRV a.b (byteLog k a.b cur i) := by
  have g := e.geometry
  have top : byteOffset k ≤ 340 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (byteOffset k + 0))
    (by change byteOffset k + 0 + _ ≤ 536;have := (fw (byteOffset k + 0)).2;omega) (fw (byteOffset k + 0)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 4))
    (by change byteOffset k + 4 + _ ≤ 536;have := (fw (byteOffset k + 4)).2;omega) (fw (byteOffset k + 4)).1 (singleAccess
      (x := (.read,relativeAddress cur i,1))
      (show reads .linuxRV a.b (relativeAddress cur i) 1 from seg.byteAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 8))
    (by change byteOffset k + 8 + _ ≤ 536;have := (fw (byteOffset k + 8)).2;omega) (fw (byteOffset k + 8)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 12))
    (by change byteOffset k + 12 + _ ≤ 536;have := (fw (byteOffset k + 12)).2;omega) (fw (byteOffset k + 12)).1 (singleAccess
      (x := (.write,relativeAddress (a.b.slot .linuxRV) i,1))
      (show writes .linuxRV a.b (relativeAddress (a.b.slot .linuxRV) i) 1 from g.byteAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 16))
    (by change byteOffset k + 16 + _ ≤ 536;have := (fw (byteOffset k + 16)).2;omega) (fw (byteOffset k + 16)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 18))
    (by change byteOffset k + 18 + _ ≤ 536;have := (fw (byteOffset k + 18)).2;omega) (fw (byteOffset k + 18)).1 noAccess) ?_
  exact Scoped.empty

def bytePC (k : ReadKind) (wire : Wire) (i : Nat) :=
  if i < (window k wire).length then byteOffset k else byteOffset k + 22

structure ByteAt (l : Load .linuxRV) (a : Invocation) (k : ReadKind)
    (m : Bytes) (xs ys : Slots) (origin s : RAMMachine) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  pc : At (a := a) l s (bytePC k wire i)
  src : HasWord s 10 cur
  slot : HasWord s 14 (a.b.slot .linuxRV)
  len : HasWord s 13 (BitVec.ofNat 64 (window k wire).length)
  index : HasWord s 15 (BitVec.ofNat 64 i)
  kept : ∀ j ∉ [Register.PC,.nextPC,.x15,.x16,.x17], s.regs.get? j = origin.regs.get? j
  filled : Filled .linuxRV a.b m (bytes a s) xs ys k wire i

def Kept (s t : RAMMachine) := ∀ j ∉ [Register.PC,.nextPC,.x15,.x16,.x17], t.regs.get? j = s.regs.get? j

theorem Kept.move {pos dst : Nat} {d b : Address} (h : Kept s t)
    (yes : xreg dst ∈ [Register.x15,.x16,.x17]) : Kept s (regStep b pos t dst d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  have ne : j ≠ xreg dst := by rintro rfl;exact hj (by simp [yes])
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Kept.skip {pos : Nat} {b : Address} (h : Kept s t) : Kept s (skipStep b pos t) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold skipStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Kept.jump {pos : Nat} {d b : Address} (h : Kept s t) : Kept s (jumpStep b pos t d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold jumpStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Kept.store {pos n : Nat} {ptr b : Address} {d : BitVec (8*n)}
    (h : Kept s t) : Kept s (storeStep b pos t ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
  exact h j hj

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem fillByte (e : Loaded l a) (h : Filled .linuxRV a.b m (bytes a s) xs ys k wire i)
    (hi : i < (window k wire).length) (off : Nat) :
    let dst := relativeAddress (a.b.slot .linuxRV) i
    Filled .linuxRV a.b m
      (bytes a (storeStep l.actualEntry off s (a.physical dst) 1 (window k wire)[i].toBitVec)) xs ys k wire (i+1) := by
  intro dst
  have acc := (e.geometry.slot_part (i := i) (n := 1) (by have := window_le k wire;omega)
    (by have := window_le k wire;omega)).1
  have fit : dst.toNat + 1 ≤ 2^64 := subvalid e.geometry.scratch acc
  have ok : canWrite a.b dst 1 := ⟨by decide,by omega,.inr (.inr (.inr acc))⟩
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 (window k wire)[i].toBitVec) =
      bytes a (patch s (a.physical dst) 1 (window k wire)[i].toBitVec) := bytes_mem_congr rfl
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

end Quic.FrameAck.RISCV64
