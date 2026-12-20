import Proofs.QuicFramesOutApplication

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.AppFrames.Registered (Slot entry byteView)

variable {p : Profile} {b : Buffers} {m t : Bytes}
  {header payload : Nat → Prop} {s z : State}

open Quic.AppFrames.Registered (originalView readRequest pairedVisit)

private theorem pairedSlots {a : AppFrames.Registered.Buffers}
    (loans : AppFrames.Registered.Loans a (wordAt m) header payload)
    (headers : AppFrames.Registered.Headers a m t header)
    {x y : AppFrames.State} (same : AppFrames.Same x y)
    (xs : List Slot) (sub : xs ⊆ a.slots) :
    AppFrames.Same ((xs.map (entry (originalView a m))).foldl (AppFrames.visit (readRequest a m)) x)
      ((xs.map (entry (originalView a t))).foldl (AppFrames.visit (readRequest a t)) y) := by
  induction xs generalizing x y with
  | nil => exact same
  | cons u us ih =>
    have h := sub List.mem_cons_self
    have rest : us ⊆ a.slots := fun _ hit => sub (List.mem_cons_of_mem _ hit)
    cases u with
    | unassigned => exact ih same rest
    | assigned => exact ih (pairedVisit loans headers h same) rest

def appResult (b : Buffers) (m : Bytes) (s : State) :=
  let q := request b (wordAt m) (byteView m)
  AppFrames.reference (appInput q s) q.entries s.app.flags s.app.pending s.app.connSent
    s.app.gate s.app.packet

theorem pairedApplication (loans : Loans b (wordAt m) header payload)
    (headers : Headers b m t header) (same : Same s z) (d : ApplicationLink) :
    AppFrames.Same (appResult b m s) (appResult b t z) := by
  let a := applicationBuffers b s d
  have start : AppFrames.Same
      (AppFrames.initial s.app.flags s.app.pending s.app.connSent s.app.gate s.app.packet)
      (AppFrames.initial z.app.flags z.app.pending z.app.connSent z.app.gate z.app.packet) :=
    ⟨same.app.flags,same.app.pending,same.app.conn,same.app.gate,same.app.packet,rfl,rfl⟩
  have steps := start.controls (readRequest a m) (readRequest a t).challenge
  have finish := pairedSlots (loans.application s d) (t := t) headers steps a.slots (fun _ h => h)
  simp only [appResult,applicationRequest _ _ _ d,← sameBuffers same b d]
  exact finish

theorem pairedSchedule (loans : Loans b (wordAt m) header payload)
    (headers : Headers b m t header) (same : Same s z) (d : ApplicationLink) :
    Same (application (request b (wordAt m) (byteView m)) s)
      (application (request b (wordAt t) (byteView t)) z) := by
  have eq := pairedApplication loans headers same d
  unfold application
  simp only [show (request b (wordAt m) (byteView m)).space = b.space from rfl,
    show (request b (wordAt t) (byteView t)).space = b.space from rfl,
    show (request b (wordAt m) (byteView m)).phase = b.phase from rfl,
    show (request b (wordAt t) (byteView t)).phase = b.phase from rfl]
  split
  · refine ⟨⟨eq.flags,eq.pending,eq.conn,eq.gate,eq.packet,?_,eq.changed⟩,
      same.count,same.deadline,same.sent⟩
    exact List.length_append.trans ((congr (congrArg Nat.add same.app.length) eq.length).trans
      List.length_append.symm)
  · exact same

theorem pairedOutcome (loans : Loans b (wordAt m) header payload)
    (headers : Headers b m t header)
    (packet : ∀ i < 160, packetAt b (byteView m) i = packetAt b (byteView t) i)
    (d : ApplicationLink) :
    Same (outcome b (wordAt m) (byteView m)) (outcome b (wordAt t) (byteView t)) := by
  have h := sameInitial packet
  simp only [outcome,reference,show (request b (wordAt m) (byteView m)).phase = b.phase from rfl,
    show (request b (wordAt t) (byteView t)).phase = b.phase from rfl]
  split
  · exact h.closing b _ _ _ _
  · have acked := h.ack b (wordAt m) (wordAt t) (byteView m) (byteView t)
    have sent := acked.crypto b (wordAt m) (wordAt t) (byteView m) (byteView t)
    exact (pairedSchedule loans headers sent d).ping b _ _ _ _

end Quic.FramesOut.Registered
