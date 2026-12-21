import Expected.QuicFramesOutRISCV64Log
import Expected.QuicFramesOutBudget
import Proofs.QuicFramesOutInject
import Proofs.QuicFramesOutRISCV64Complete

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


open Quic.StreamFree.Registered (wordAt)
variable {other : Invocation} {r : Load .linuxRV} {xs ys : List (Observation FullLog)} {t u : RAMMachine}

theorem pairedRuns (e : Loaded l a) (e' : Loaded r other)
    {img : Images a d ring} {img' : Images other d ring}
    (buf : a.b = other.b) (calls : a.calls = other.calls)
    (pub : a.publicHeader = other.publicHeader) (metadata : streamSchedule a = streamSchedule other)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a a.initial)) i =
      packetAt a.b (byteView (bytes other other.initial)) i)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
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
  have after : Same (afterAck a.b (bytes a a.initial)) (afterAck other.b (bytes other other.initial)) := by
    rw [← buf]
    exact initial.ack a.b _ _ _ _
  have before : Same (beforeApp a.b (bytes a a.initial)) (beforeApp other.b (bytes other other.initial)) := by
    unfold beforeApp
    rw [← buf] at after ⊢
    exact after.crypto a.b _ _ _ _
  have live : Same (beforePing a) (beforePing other) := by
    unfold beforePing
    rw [← buf] at before ⊢
    exact pairedSchedule (e.ownership.original e.geometry (fun _ fit => mappedWord fit rfl)) headers before
      ⟨.linuxRV,a.b.entry,d.targets⟩
  have app := appTraceEqual e e' img.app buf pub headers before seen seen' TailLog
  have tail : exitLog a = exitLog other := by unfold exitLog;rw [buf]
  unfold ordinaryEvents dataTrace
  rw [ackTraceEqual _ buf metadata,cryptoTraceEqual after buf calls,app,pingEqual live buf calls,tail]

end Quic.FramesOut.RISCV64
