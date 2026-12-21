import Expected.QuicFramesOutARM64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutARM64FullClose
import Proofs.QuicFramesOutARM64AckBound

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


variable {ring : Load os.profile}


abbrev TailLog := Sum SpaceLog Empty
abbrev BodyLog := DataLog TailLog

def ordinaryLabel (x : BodyLog) : FullLog := .inr (.inr x)

noncomputable def ordinaryEvents (a : Invocation os) (g : Geometry os.profile a.b) (ring : Load os.profile)
    (es : AppLog) : List (Observation FullLog) :=
  (ackTrace BodyLog a g ++
    (dataTrace TailLog a ring es).map (relabel ordinaryLabel)) ++ (exitLog a).map Observation.step

theorem ordinaryReturn (e : Loaded l a) (img : Images a d ring) (phase : a.b.phase ≠ 3) :
    ∃ es t, Returned a (children img) (ordinaryEvents a e.geometry ring es) t ∧
      AppSeen a d (beforeApp a.b (bytes a.initial.mem)) es ∧
      cost (fullCharge os.profile) (ordinaryEvents a e.geometry ring es) ≤ budget a.b := by
  let tail := spaceChildren a noChildren
  let body := dataChildren a ring d tail
  obtain ⟨s,first,h⟩ := throughAck e img.pending img.ack body phase
  obtain ⟨es,u,run,seen,last,bound⟩ := throughData e img.put img.length img.copy img.record
    img.mark img.gate img.app tail h phase
  have mid : Route engine os.profile a.b (children img)
      ((dataTrace TailLog a ring es).map (relabel ordinaryLabel)) s u := by
    refine run.inject (d := children img) ordinaryLabel ?_ ?_
    · intro k x y ok
      cases k <;> first | exact fun _ => Iff.rfl | exact False.elim ok
    · intro k x y log ok granted
      cases k <;> first | exact granted | exact False.elim ok
  have beginRun : Route engine os.profile a.b (children img) (ackTrace BodyLog a e.geometry) a.initial s := first
  obtain ⟨t,ret⟩ := completePath e (beginRun.append mid) last
  refine ⟨es,t,ret,seen,?_⟩
  let count : TailLog → Nat := spaceCharge Empty.elim
  have outer := outsideCost a
  have start : cost (fullCharge os.profile) (ackTrace BodyLog a e.geometry) ≤
      32*a.b.slots.length + 4216 :=
    ackTraceBound (dataCharge os.profile count) e.geometry
  have work : cost (dataCharge os.profile count) (dataTrace TailLog a ring es) ≤
      10000 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := bound count
  rw [ordinaryEvents,costAppend,costSteps,costAppend,
    costRelabel (fullCharge os.profile) (dataCharge os.profile count) ordinaryLabel (fun _ => rfl),budget]
  omega

end Quic.FramesOut.ARM64
