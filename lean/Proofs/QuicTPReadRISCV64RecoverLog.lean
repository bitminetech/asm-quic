import Proofs.QuicTPReadRISCV64RecoverSites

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

def recoverLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k + 60),fetchWidth (address b.entry (readOffset k + 60)) (readOffset k + 60),[]⟩,
   ⟨address b.entry (readOffset k + 62),fetchWidth (address b.entry (readOffset k + 62)) (readOffset k + 62),[(.read,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry (readOffset k + 64),fetchWidth (address b.entry (readOffset k + 64)) (readOffset k + 64),[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry (readOffset k + 66),fetchWidth (address b.entry (readOffset k + 66)) (readOffset k + 66),[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry (readOffset k + 68),fetchWidth (address b.entry (readOffset k + 68)) (readOffset k + 68),[]⟩,
   ⟨address b.entry (readOffset k + 70),fetchWidth (address b.entry (readOffset k + 70)) (readOffset k + 70),[]⟩]

theorem recoverScope (k : ReadKind) (e : Loaded l a) :
    Scoped .linuxRV a.b (recoverLog k a.b) := by
  have g := e.geometry
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (readOffset k + 60))
    (by change readOffset k + 60 + _ ≤ 1088;have := (fw (readOffset k + 60)).2;omega) (fw (readOffset k + 60)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 62))
    (by change readOffset k + 62 + _ ≤ 1088;have := (fw (readOffset k + 62)).2;omega) (fw (readOffset k + 62)).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 128,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 128) 8 from
        .inr (.inr (g.frameRead (d := 128) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 64))
    (by change readOffset k + 64 + _ ≤ 1088;have := (fw (readOffset k + 64)).2;omega) (fw (readOffset k + 64)).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 136,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 136) 8 from
        .inr (.inr (g.frameRead (d := 136) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 66))
    (by change readOffset k + 66 + _ ≤ 1088;have := (fw (readOffset k + 66)).2;omega) (fw (readOffset k + 66)).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 144) 8 from
        .inr (.inr (g.frameRead (d := 144) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 68))
    (by change readOffset k + 68 + _ ≤ 1088;have := (fw (readOffset k + 68)).2;omega) (fw (readOffset k + 68)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 70))
    (by change readOffset k + 70 + _ ≤ 1088;have := (fw (readOffset k + 70)).2;omega) (fw (readOffset k + 70)).1 noAccess) ?_
  exact .empty

end Quic.TPRead.RISCV64
