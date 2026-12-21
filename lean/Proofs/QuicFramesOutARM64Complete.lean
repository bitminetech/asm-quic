import Expected.QuicFramesOutARM64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutARM64FullOrdinary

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


structure Complete {a : Invocation os} {d : AppMap os.profile} {ring : Load os.profile}
    (img : Images a d ring) (xs : List (Observation FullLog)) (t : Arm64.State) : Prop where
  done : Returned a (children img) xs t
  bound : cost (fullCharge os.profile) xs ≤ budget a.b
  seen : ∀ g : Geometry os.profile a.b, if a.b.phase = 3 then xs = closeEvents a else
    ∃ es, AppSeen a d (beforeApp a.b (bytes a.initial.mem)) es ∧ xs = ordinaryEvents a g ring es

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

end Quic.FramesOut.ARM64
