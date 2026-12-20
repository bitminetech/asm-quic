import Expected.QuicStreamOutX86WriterCall
import Expected.QuicStreamFrameX86Machine

noncomputable section
namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline (Region)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}


abbrev WriterLog := List (StreamFrame.Registered.Observation
  (StreamFrame.Registered.NestedLog StreamFrame.X86_64.PutLog AddRef.X86_64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamFrame.Registered.cost (StreamFrame.Registered.charge p) es

/-- Use the nested engines without any image or admission hypothesis. -/
def writerSteps (u : StreamFrame.X86_64.Invocation os) (ring : Load os.profile) :=
  let rest := StreamFrame.X86_64.lengthChildren u
    (StreamFrame.X86_64.readerChildren u (StreamFrame.X86_64.addChildren u (StreamFrame.X86_64.markChildren u)))
  StreamFrame.X86_64.gateChildren u ring
    (StreamFrame.X86_64.varintChildren u rest)

def writerRun (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) (s t : Cpu) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.Registered.First StreamFrame.X86_64.engine os.profile u.b (writerSteps u ring) s t

def writerChecked (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile)
    (s t : Cpu) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.X86_64.Loaded (a.calls (writerSite os.profile)) u ∧
           ∃ img : StreamFrame.X86_64.Images u ring,
             StreamFrame.Registered.Route StreamFrame.X86_64.engine os.profile u.b (StreamFrame.X86_64.children img) es s t

def writerChild (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Children Cpu where
  Log := WriterLog
  run k s t := k = .frame ∧ writerRun a layout ring s t
  witness k s t es := k = .frame ∧ writerChecked a layout ring s t es

end Quic.StreamOut.X86_64
