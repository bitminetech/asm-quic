import Expected.QuicAppFramesX86WriterCall
import Expected.QuicStreamOutX86Machine

noncomputable section
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}


abbrev WriterLog := List (StreamOut.Registered.Observation
  (StreamOut.Registered.NestedLog StreamOut.X86_64.PutLog StreamRef.X86_64.Event
    RangesRemove.X86_64.Event AddRef.X86_64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamOut.Registered.cost (StreamOut.Registered.charge p) es

/-- The transition relation only needs the raw nested execution engines. -/
def writerSteps (u : StreamOut.X86_64.Invocation os) (lower : StreamOut.Registered.WriterMap os.profile) (ring : Load os.profile) :=
  let data := StreamOut.X86_64.removeChildren u (StreamOut.X86_64.writerChild u lower ring)
  let indexed := StreamOut.X86_64.indexChild u data
  let rest := StreamOut.X86_64.recordChildren u (StreamOut.X86_64.markChildren u indexed)
  StreamOut.X86_64.gateChildren u ring
    (StreamOut.X86_64.varintChildren u rest)

def writerRun (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) (s t : Cpu) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.Registered.First StreamOut.X86_64.engine os.profile u.b (writerSteps u layout.lower ring) s t

def writerChecked (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (s t : Cpu) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.X86_64.Loaded (a.calls (writerSite os.profile)) u ∧
           ∃ img : StreamOut.X86_64.Images u layout.lower ring,
             StreamOut.Registered.Route StreamOut.X86_64.engine os.profile u.b (StreamOut.X86_64.children img) es s t

def writerChild (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Children Cpu where
  Log := WriterLog
  run k s t := k = .stream ∧ writerRun a layout ring s t
  witness k s t es := k = .stream ∧ writerChecked a layout ring s t es

end Quic.AppFrames.X86_64
