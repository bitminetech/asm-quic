import Proofs.QuicAppFramesRISCV64Complete
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV} {d : Invocation}

theorem pairedRuns (e : Loaded l a) {img : Images a layout ring} {img' : Images d layout ring}
    {xs ys : List (Observation StreamLog)} {t u : RAMMachine}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a a.initial)) i =
      packetAt a.b (byteView (bytes d d.initial)) i)
    (agree : Headers a.b (bytes a a.initial) (bytes d d.initial) a.publicHeader)
    (left : Complete a img xs t) (right : Complete d img' ys u) :
    fullLog a ring xs = fullLog d ring ys := by
  have prior : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := fun _ ok => mappedWord ok rfl
  have loans := e.ownership.original e.geometry prior
  have base : Same (startState a.b (bytes a a.initial)) (startState a.b (bytes d d.initial)) :=
    ⟨rfl,rfl,rfl,rfl,packet,rfl,rfl⟩
  let r := readRequest a.b (bytes a a.initial)
  let secret := (readRequest a.b (bytes d d.initial)).challenge
  have req : readRequest a.b (bytes d d.initial) = {r with challenge := secret} := by
    simp only [r,secret,readRequest,request]
  have states : Same (controlled a.b (bytes a a.initial)) (controlled a.b (bytes d d.initial)) := by
    unfold controlled
    rw [req]
    exact base.controls r secret
  have seen := right.seen
  rw [← buffers] at seen
  have visits := Walk.paired buffers calls pub loans agree (fun _ h => h) states left.seen seen
  have first : startLog a = startLog d := by
    unfold startLog
    rw [buffers];rfl
  have controls := controlsPublic StreamLog a.b a.calls ring r secret base
  unfold fullLog prefixLog exitLog
  rw [visits,first,← buffers,← calls,req,← controls]

end Quic.AppFrames.RISCV64
