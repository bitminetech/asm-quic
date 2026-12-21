import Expected.QuicFramesOutRISCV64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutRISCV64FullClose
import Proofs.QuicFramesOutRISCV64AckBound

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


abbrev TailLog := Sum SpaceLog Empty
abbrev BodyLog := DataLog TailLog

def ordinaryLabel (x : BodyLog) : FullLog := .inr (.inr x)

noncomputable def ordinaryEvents (a : Invocation) (g : Geometry .linuxRV a.b) (ring : Load .linuxRV)
    (es : AppLog) : List (Observation FullLog) :=
  (ackTrace BodyLog a g ++
    (dataTrace TailLog a ring es).map (relabel ordinaryLabel)) ++ (exitLog a).map Observation.step

theorem ordinaryReturn (e : Loaded l a) (img : Images a d ring) (phase : a.b.phase ≠ 3) :
    ∃ es t, Returned a (children img) (ordinaryEvents a e.geometry ring es) t ∧
      AppSeen a d (beforeApp a.b (bytes a a.initial)) es ∧
      cost (fullCharge .linuxRV) (ordinaryEvents a e.geometry ring es) ≤ budget a.b := by
  let tail := spaceChildren a noChildren
  let body := dataChildren a img.put ring d tail
  obtain ⟨s,first,h⟩ := throughAck e img.pending img.ack body phase
  obtain ⟨es,u,run,seen,last,bound⟩ := throughData e img.put img.length img.copy img.record
    img.mark img.gate img.app tail h phase
  have mid : Route engine .linuxRV a.b (children img)
      ((dataTrace TailLog a ring es).map (relabel ordinaryLabel)) s u := by
    refine run.inject (d := children img) ordinaryLabel ?_ ?_
    · intro k x y ok
      cases k <;> first | exact fun _ => Iff.rfl | exact False.elim ok
    · intro k x y log ok granted
      cases k <;> first | exact granted | exact False.elim ok
  have beginRun : Route engine .linuxRV a.b (children img) (ackTrace BodyLog a e.geometry) a.initial s := first
  obtain ⟨t,ret⟩ := completePath e (beginRun.append mid) last
  refine ⟨es,t,ret,seen,?_⟩
  let count : TailLog → Nat := spaceCharge Empty.elim
  have outer := outsideCost a
  have start : cost (fullCharge .linuxRV) (ackTrace BodyLog a e.geometry) ≤
      32*a.b.slots.length + 4216 :=
    ackTraceBound (dataCharge count) e.geometry
  have work : cost (dataCharge count) (dataTrace TailLog a ring es) ≤
      10000 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := bound count
  rw [ordinaryEvents,costAppend,costSteps,costAppend,
    costRelabel (fullCharge .linuxRV) (dataCharge count) ordinaryLabel (fun _ => rfl),budget]
  omega

end Quic.FramesOut.RISCV64
