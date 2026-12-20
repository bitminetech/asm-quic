import Expected.QuicAppFramesARM64WriterCall
import Expected.QuicStreamOutARM64Machine

noncomputable section
namespace Quic.AppFrames.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}


abbrev WriterLog := List (StreamOut.Registered.Observation
  (StreamOut.Registered.NestedLog StreamOut.ARM64.PutLog StreamRef.ARM64.Event
    RangesRemove.ARM64.Event AddRef.ARM64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamOut.Registered.cost (StreamOut.Registered.charge p) es

/-- The transition relation only needs the raw nested execution engines. -/
def writerSteps (u : StreamOut.ARM64.Invocation os) (lower : StreamOut.Registered.WriterMap os.profile) (ring : Load os.profile) :=
  let data := StreamOut.ARM64.removeChildren u (StreamOut.ARM64.writerChild u lower ring)
  let indexed := StreamOut.ARM64.indexChild u data
  let rest := StreamOut.ARM64.recordChildren u (StreamOut.ARM64.markChildren u indexed)
  StreamOut.ARM64.gateChildren u ring
    (StreamOut.ARM64.varintChildren u rest)

def writerRun (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) (s t : Arm64.State) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.Registered.First StreamOut.ARM64.engine os.profile u.b (writerSteps u layout.lower ring) s t

def writerChecked (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (s t : Arm64.State) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamOut.ARM64.Loaded (a.calls (writerSite os.profile)) u ∧
           ∃ img : StreamOut.ARM64.Images u layout.lower ring,
             StreamOut.Registered.Route StreamOut.ARM64.engine os.profile u.b (StreamOut.ARM64.children img) es s t

def writerChild (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Children Arm64.State where
  Log := WriterLog
  run k s t := k = .stream ∧ writerRun a layout ring s t
  witness k s t es := k = .stream ∧ writerChecked a layout ring s t es

end Quic.AppFrames.ARM64
