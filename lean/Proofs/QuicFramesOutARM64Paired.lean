import Expected.QuicFramesOutARM64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutARM64Complete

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


open Quic.StreamFree.Registered (wordAt)
variable {other : Invocation os} {r : Load os.profile} {xs ys : List (Observation FullLog)} {t u : Arm64.State}

theorem pairedRuns (e : Loaded l a) (e' : Loaded r other)
    {img : Images a d ring} {img' : Images other d ring}
    (buf : a.b = other.b) (calls : a.calls = other.calls)
    (pub : a.publicHeader = other.publicHeader) (metadata : streamSchedule a = streamSchedule other)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a.initial.mem)) i =
      packetAt a.b (byteView (bytes other.initial.mem)) i)
    (headers : Headers a.b (bytes a.initial.mem) (bytes other.initial.mem) a.publicHeader)
    (left : Complete img xs t) (right : Complete img' ys u) : xs = ys := by
  have one := left.seen e.geometry
  have two := right.seen e'.geometry
  by_cases phase : a.b.phase = 3
  · rw [if_pos phase] at one
    rw [if_pos (show other.b.phase = 3 by rw [← buf];exact phase)] at two
    rw [one,two,closeEvents,closeEvents,closingEqual Empty buf]
  rw [if_neg phase] at one
  rw [if_neg (show other.b.phase ≠ 3 by rw [← buf];exact phase)] at two
  obtain ⟨es,seen,rfl⟩ := one
  obtain ⟨fs,seen',rfl⟩ := two
  have initial := sameInitial packet
  have after : Same (afterAck a.b (bytes a.initial.mem)) (afterAck other.b (bytes other.initial.mem)) := by
    rw [← buf]
    exact initial.ack a.b _ _ _ _
  have before : Same (beforeApp a.b (bytes a.initial.mem)) (beforeApp other.b (bytes other.initial.mem)) := by
    unfold beforeApp
    rw [← buf] at after ⊢
    exact after.crypto a.b _ _ _ _
  have live : Same (beforePing a) (beforePing other) := by
    unfold beforePing
    rw [← buf] at before ⊢
    exact pairedSchedule (e.ownership.original e.geometry (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)) headers before
      ⟨os.profile,a.b.entry,d.targets⟩
  have app := appTraceEqual e e' img.app buf pub headers before seen seen' TailLog
  have tail : exitLog a = exitLog other := by unfold exitLog;rw [buf]
  unfold ordinaryEvents dataTrace
  rw [ackTraceEqual _ buf metadata,cryptoTraceEqual after buf calls,app,pingEqual live buf calls,tail]

end Quic.FramesOut.ARM64
