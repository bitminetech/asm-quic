import Proofs.QuicAppFramesX86Complete
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile} {d : Invocation os}

theorem pairedRuns (e : Loaded l a) {img : Images a layout ring} {img' : Images d layout ring}
    {xs ys : List (Observation StreamLog)} {t u : Cpu}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (packet : ∀ i < 160, packetAt a.b (byteView (bytes a.initial.mem)) i =
      packetAt a.b (byteView (bytes d.initial.mem)) i)
    (agree : Headers a.b (bytes a.initial.mem) (bytes d.initial.mem) a.publicHeader)
    (left : Complete a img xs t) (right : Complete d img' ys u) :
    fullLog a ring xs = fullLog d ring ys := by
  have prior : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  have loans := e.ownership.original e.geometry prior
  have base : Same (startState a.b (bytes a.initial.mem)) (startState a.b (bytes d.initial.mem)) :=
    ⟨rfl,rfl,rfl,rfl,packet,rfl,rfl⟩
  let r := readRequest a.b (bytes a.initial.mem)
  let secret := (readRequest a.b (bytes d.initial.mem)).challenge
  have req : readRequest a.b (bytes d.initial.mem) = {r with challenge := secret} := by
    simp only [r,secret,readRequest,request]
  have states : Same (controlled a.b (bytes a.initial.mem)) (controlled a.b (bytes d.initial.mem)) := by
    unfold controlled
    rw [req]
    exact base.controls r secret
  have seen := right.seen
  rw [← buffers] at seen
  have visits := Walk.paired buffers calls pub loans agree (fun _ h => h) states left.seen seen
  have first : startLog a = startLog d := by
    unfold startLog
    rw [buffers]
  have controls := controlsPublic StreamLog os.profile a.b a.calls ring r secret base
  unfold fullLog prefixLog exitLog
  rw [visits,first,← buffers,← calls,req,← controls]

end Quic.AppFrames.X86_64
