import Proofs.QuicOnClientHelloPrepared
import Proofs.QuicOnClientHelloRISCV64WordSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPWrite.Registered (ByteWrite)
open Quic.TPRead (Wire)

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem storeOctet (e : Loaded l a) {dst : Address} (off : Nat)
    (ok : canWrite a.b dst 1) (fit : dst.toNat + 1 ≤ 2^64) (x : UInt8) :
    ByteWrite (bytes a s) (bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec)) dst x := by
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec) =
      bytes a (patch s (a.physical dst) 1 x.toBitVec) := bytes_mem_congr rfl
  rw [eq,store_bytes e fit ok]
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

def prepareLog (k : Field) (b : Buffers) (cur : Address) : List Event :=
  [⟨address b.entry (wordOffset k + 0),fetchWidth (address b.entry (wordOffset k + 0)) (wordOffset k + 0),[(.write,slot .linuxRV b 24,8)]⟩,
   ⟨address b.entry (wordOffset k + 2),fetchWidth (address b.entry (wordOffset k + 2)) (wordOffset k + 2),[(.read,cur,1)]⟩,
   ⟨address b.entry (wordOffset k + 6),fetchWidth (address b.entry (wordOffset k + 6)) (wordOffset k + 6),[(.write,slot .linuxRV b 0,1)]⟩,
   ⟨address b.entry (wordOffset k + 10),fetchWidth (address b.entry (wordOffset k + 10)) (wordOffset k + 10),[(.read,cur+1,1)]⟩,
   ⟨address b.entry (wordOffset k + 14),fetchWidth (address b.entry (wordOffset k + 14)) (wordOffset k + 14),[(.write,slot .linuxRV b 1,1)]⟩,
   ⟨address b.entry (wordOffset k + 18),fetchWidth (address b.entry (wordOffset k + 18)) (wordOffset k + 18),[(.write,slot .linuxRV b 8,8)]⟩,
   ⟨address b.entry (wordOffset k + 20),fetchWidth (address b.entry (wordOffset k + 20)) (wordOffset k + 20),[]⟩,
   ⟨address b.entry (wordOffset k + 22),fetchWidth (address b.entry (wordOffset k + 22)) (wordOffset k + 22),[]⟩,
   ⟨address b.entry (wordOffset k + 24),fetchWidth (address b.entry (wordOffset k + 24)) (wordOffset k + 24),[]⟩]

theorem prepareScope (k : Field) (e : Loaded l a) {cur : Address}
    (first : inside a.b.input cur 1) (second : inside a.b.input (cur+1) 1) :
    Scoped .linuxRV a.b (prepareLog k a.b cur) := by
  have g := e.geometry
  have max : wordOffset k ≤ 1050 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (wordOffset k + 0))
    (by change (wordOffset k + 0) + _ ≤ 1482;have := (fw (wordOffset k + 0)).2;omega) (fw (wordOffset k + 0)).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 24,8))
      (show writes .linuxRV a.b (slot .linuxRV a.b 24) 8 from
        .inr (.inl (g.slotInside (i := 24) (n := 8) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 2))
    (by change (wordOffset k + 2) + _ ≤ 1482;have := (fw (wordOffset k + 2)).2;omega) (fw (wordOffset k + 2)).1 (singleAccess
      (x := (.read,cur,1))
      (show reads .linuxRV a.b cur 1 from
        .inr (.inl first)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 6))
    (by change (wordOffset k + 6) + _ ≤ 1482;have := (fw (wordOffset k + 6)).2;omega) (fw (wordOffset k + 6)).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 0,1))
      (show writes .linuxRV a.b (slot .linuxRV a.b 0) 1 from
        .inr (.inl (g.slotInside (i := 0) (n := 1) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 10))
    (by change (wordOffset k + 10) + _ ≤ 1482;have := (fw (wordOffset k + 10)).2;omega) (fw (wordOffset k + 10)).1 (singleAccess
      (x := (.read,cur+1,1))
      (show reads .linuxRV a.b (cur+1) 1 from
        .inr (.inl second)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 14))
    (by change (wordOffset k + 14) + _ ≤ 1482;have := (fw (wordOffset k + 14)).2;omega) (fw (wordOffset k + 14)).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 1,1))
      (show writes .linuxRV a.b (slot .linuxRV a.b 1) 1 from
        .inr (.inl (g.slotInside (i := 1) (n := 1) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 18))
    (by change (wordOffset k + 18) + _ ≤ 1482;have := (fw (wordOffset k + 18)).2;omega) (fw (wordOffset k + 18)).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 8,8))
      (show writes .linuxRV a.b (slot .linuxRV a.b 8) 8 from
        .inr (.inl (g.slotInside (i := 8) (n := 8) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 20))
    (by change (wordOffset k + 20) + _ ≤ 1482;have := (fw (wordOffset k + 20)).2;omega) (fw (wordOffset k + 20)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 22))
    (by change (wordOffset k + 22) + _ ≤ 1482;have := (fw (wordOffset k + 22)).2;omega) (fw (wordOffset k + 22)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 24))
    (by change (wordOffset k + 24) + _ ≤ 1482;have := (fw (wordOffset k + 24)).2;omega) (fw (wordOffset k + 24)).1 noAccess) ?_
  exact .empty

end Quic.OnClientHello.RISCV64
