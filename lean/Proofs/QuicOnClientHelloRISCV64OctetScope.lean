import Proofs.QuicOnClientHelloRISCV64OctetSites
noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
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



def prepareLog (k : ByteField) (b : Buffers) (cur : Address) : List Event :=
  [⟨address b.entry (wordOffset k + 0),fetchWidth (address b.entry (wordOffset k + 0)) (wordOffset k + 0),[(.write,slot .linuxRV b 24,8)]⟩,
   ⟨address b.entry (wordOffset k + 2),fetchWidth (address b.entry (wordOffset k + 2)) (wordOffset k + 2),[(.read,cur,1)]⟩,
   ⟨address b.entry (wordOffset k + 6),fetchWidth (address b.entry (wordOffset k + 6)) (wordOffset k + 6),[(.write,slot .linuxRV b 0,1)]⟩,
   ⟨address b.entry (wordOffset k + 10),fetchWidth (address b.entry (wordOffset k + 10)) (wordOffset k + 10),[]⟩,
   ⟨address b.entry (wordOffset k + 12),fetchWidth (address b.entry (wordOffset k + 12)) (wordOffset k + 12),[(.write,slot .linuxRV b 8,8)]⟩,
   ⟨address b.entry (wordOffset k + 14),fetchWidth (address b.entry (wordOffset k + 14)) (wordOffset k + 14),[]⟩,
   ⟨address b.entry (wordOffset k + 16),fetchWidth (address b.entry (wordOffset k + 16)) (wordOffset k + 16),[]⟩,
   ⟨address b.entry (wordOffset k + 18),fetchWidth (address b.entry (wordOffset k + 18)) (wordOffset k + 18),[]⟩]

theorem prepareScope (k : ByteField) (e : Loaded l a) {cur : Address}
    (first : inside a.b.input cur 1) :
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
    (by change (wordOffset k + 10) + _ ≤ 1482;have := (fw (wordOffset k + 10)).2;omega) (fw (wordOffset k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 12))
    (by change (wordOffset k + 12) + _ ≤ 1482;have := (fw (wordOffset k + 12)).2;omega) (fw (wordOffset k + 12)).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 8,8))
      (show writes .linuxRV a.b (slot .linuxRV a.b 8) 8 from
        .inr (.inl (g.slotInside (i := 8) (n := 8) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 14))
    (by change (wordOffset k + 14) + _ ≤ 1482;have := (fw (wordOffset k + 14)).2;omega) (fw (wordOffset k + 14)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 16))
    (by change (wordOffset k + 16) + _ ≤ 1482;have := (fw (wordOffset k + 16)).2;omega) (fw (wordOffset k + 16)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 18))
    (by change (wordOffset k + 18) + _ ≤ 1482;have := (fw (wordOffset k + 18)).2;omega) (fw (wordOffset k + 18)).1 noAccess) ?_
  exact .empty

end Quic.OnClientHello.RISCV64.Octet
