import Proofs.QuicStreamFrameReport
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReportSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

theorem savedBounds (a : Invocation) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame .linuxRV := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

structure ExitAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : At (a := a) l s off s
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

theorem Active.exitAt {off : Nat} (h : Active l a s off) : ExitAt l a s off :=
  ⟨h.pc,h.sp,⟨h.bank.value⟩⟩

def deferLog (b : Buffers) : List Event :=
  [⟨address b.entry 374,fetchWidth (address b.entry 374) 374,[(.write,b.report,8)]⟩,
   ⟨address b.entry 378,fetchWidth (address b.entry 378) 378,[(.write,b.report+8,8)]⟩,
   ⟨address b.entry 382,fetchWidth (address b.entry 382) 382,[]⟩,
   ⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[]⟩]

theorem deferScope (e : Loaded l a) : Scoped .linuxRV a.b (deferLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 374)
    (by change 374 + _ ≤ 424;have := (fw 374).2;omega) (fw 374).1 (singleAccess
      (x := (.write,a.b.report,8)) (show writes .linuxRV a.b (a.b.report) 8 from
        .inr (.inr (.inl g.firstCount))))) ?_
  refine Scoped.cons (g.observed (d := 378)
    (by change 378 + _ ≤ 424;have := (fw 378).2;omega) (fw 378).1 (singleAccess
      (x := (.write,a.b.report+8,8)) (show writes .linuxRV a.b (a.b.report+8) 8 from
        .inr (.inr (.inl g.lastCount))))) ?_
  refine Scoped.cons (g.observed (d := 382)
    (by change 382 + _ ≤ 424;have := (fw 382).2;omega) (fw 382).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 424;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  exact .empty

def reportLog (b : Buffers) : List Event :=
  [⟨address b.entry 364,fetchWidth (address b.entry 364) 364,[(.write,b.report,8)]⟩,
   ⟨address b.entry 368,fetchWidth (address b.entry 368) 368,[(.write,b.report+8,8)]⟩,
   ⟨address b.entry 372,fetchWidth (address b.entry 372) 372,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped .linuxRV a.b (reportLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 364)
    (by change 364 + _ ≤ 424;have := (fw 364).2;omega) (fw 364).1 (singleAccess
      (x := (.write,a.b.report,8)) (show writes .linuxRV a.b (a.b.report) 8 from
        .inr (.inr (.inl g.firstCount))))) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by change 368 + _ ≤ 424;have := (fw 368).2;omega) (fw 368).1 (singleAccess
      (x := (.write,a.b.report+8,8)) (show writes .linuxRV a.b (a.b.report+8) 8 from
        .inr (.inr (.inl g.lastCount))))) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by change 372 + _ ≤ 424;have := (fw 372).2;omega) (fw 372).1 noAccess) ?_
  exact .empty

def smallLog (b : Buffers) : List Event :=
  [⟨address b.entry 386,fetchWidth (address b.entry 386) 386,[]⟩,
   ⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[]⟩]

theorem smallScope (e : Loaded l a) : Scoped .linuxRV a.b (smallLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 386)
    (by change 386 + _ ≤ 424;have := (fw 386).2;omega) (fw 386).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 424;have := (fw 388).2;omega) (fw 388).1 noAccess) ?_
  exact .empty

def invalidLog (b : Buffers) : List Event :=
  [⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩]

theorem invalidScope (e : Loaded l a) : Scoped .linuxRV a.b (invalidLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 424;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  exact .empty

end Quic.StreamFrame.RISCV64
