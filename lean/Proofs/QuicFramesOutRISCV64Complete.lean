import Expected.QuicFramesOutRISCV64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutRISCV64FullOrdinary

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


variable {ring : Load .linuxRV}


structure Complete {a : Invocation} {d : AppMap .linuxRV} {ring : Load .linuxRV}
    (img : Images a d ring) (xs : List (Observation FullLog)) (t : RAMMachine) : Prop where
  done : Returned a (children img) xs t
  bound : cost (fullCharge .linuxRV) xs ≤ budget a.b
  seen : ∀ g : Geometry .linuxRV a.b, if a.b.phase = 3 then xs = closeEvents a else
    ∃ es, AppSeen a d (beforeApp a.b (bytes a a.initial)) es ∧ xs = ordinaryEvents a g ring es

theorem singleRun (e : Loaded l a) (img : Images a d ring) :
    ∃ xs t, Complete img xs t := by
  by_cases phase : a.b.phase = 3
  · obtain ⟨t,done⟩ := closeEventsReturn e img phase
    exact ⟨_,t,done,closeEventsBound a,fun _ => by rw [if_pos phase]⟩
  · obtain ⟨es,t,done,seen,bound⟩ := ordinaryReturn e img phase
    refine ⟨_,t,done,bound,?_⟩
    intro g
    rw [if_neg phase]
    exact ⟨es,seen,rfl⟩

end Quic.FramesOut.RISCV64
