import Expected.QuicAppFramesRISCV64WriterCall
import Expected.QuicStreamOutRISCV64Machine

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)



abbrev WriterLog := List (StreamOut.Registered.Observation
  (StreamOut.Registered.NestedLog StreamOut.RISCV64.PutLog StreamRef.RISCV64.Event
    RangesRemove.RISCV64.Event AddRef.RISCV64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamOut.Registered.cost (StreamOut.Registered.charge p) es

/-- The transition relation only needs the raw nested execution engines. -/
def writerSteps (u : StreamOut.RISCV64.Invocation) (lower : StreamOut.Registered.WriterMap .linuxRV) (ring : Load .linuxRV) :=
  -- The range remover's trace uses the stream offset supplied in the live request.
  let off := (mappedBytes (StreamOut.RISCV64.mapping u u.initial) u.b.request 8).toNat
  let actual := {u with b := {u.b with streamOffset := off}}
  let data := StreamOut.RISCV64.removeChildren actual (StreamOut.RISCV64.writerChild u lower ring)
  let indexed := StreamOut.RISCV64.indexChild u data
  let rest := StreamOut.RISCV64.recordChildren u (StreamOut.RISCV64.markChildren u indexed)
  StreamOut.RISCV64.gateChildren u ring
    (StreamOut.Registered.withVarint (α := StreamOut.RISCV64.PutLog) rest (StreamOut.RISCV64.putRun u) (fun _ _ _ => False))

def writerRun (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) (s t : RAMMachine) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.Registered.First StreamOut.RISCV64.engine .linuxRV u.b (writerSteps u layout.lower ring) s t

def writerChecked (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (s t : RAMMachine) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) u ∧
           ∃ img : StreamOut.RISCV64.Images u layout.lower ring,
             StreamOut.Registered.Route StreamOut.RISCV64.engine .linuxRV u.b (StreamOut.RISCV64.children img) es s t

def writerChild (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) : Children RAMMachine where
  Log := WriterLog
  run k s t := k = .stream ∧ writerRun a layout ring s t
  witness k s t es := k = .stream ∧ writerChecked a layout ring s t es

end Quic.AppFrames.RISCV64
