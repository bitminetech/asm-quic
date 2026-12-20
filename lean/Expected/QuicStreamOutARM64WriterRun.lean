import Expected.QuicStreamOutARM64WriterCall
import Expected.QuicStreamFrameARM64Machine

noncomputable section
namespace Quic.StreamOut.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}


abbrev WriterLog := List (StreamFrame.Registered.Observation
  (StreamFrame.Registered.NestedLog StreamFrame.ARM64.PutLog AddRef.ARM64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamFrame.Registered.cost (StreamFrame.Registered.charge p) es

/-- Use the nested engines without any image or admission hypothesis. -/
def writerSteps (u : StreamFrame.ARM64.Invocation os) (ring : Load os.profile) :=
  let rest := StreamFrame.ARM64.lengthChildren u
    (StreamFrame.ARM64.readerChildren u (StreamFrame.ARM64.addChildren u (StreamFrame.ARM64.markChildren u)))
  StreamFrame.ARM64.gateChildren u ring
    (StreamFrame.ARM64.varintChildren u rest)

def writerRun (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) (s t : Arm64.State) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.Registered.First StreamFrame.ARM64.engine os.profile u.b (writerSteps u ring) s t

def writerChecked (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (s t : Arm64.State) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.ARM64.Loaded (a.calls (writerSite os.profile)) u ∧
           ∃ img : StreamFrame.ARM64.Images u ring,
             StreamFrame.Registered.Route StreamFrame.ARM64.engine os.profile u.b (StreamFrame.ARM64.children img) es s t

def writerChild (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Children Arm64.State where
  Log := WriterLog
  run k s t := k = .frame ∧ writerRun a layout ring s t
  witness k s t es := k = .frame ∧ writerChecked a layout ring s t es

end Quic.StreamOut.ARM64
