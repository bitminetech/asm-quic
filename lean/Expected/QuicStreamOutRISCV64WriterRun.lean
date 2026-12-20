import Expected.QuicStreamOutRISCV64WriterCall
import Expected.QuicStreamFrameRISCV64Machine

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Baseline (Region)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)



abbrev WriterLog := List (StreamFrame.Registered.Observation
  (StreamFrame.Registered.NestedLog StreamFrame.RISCV64.PutLog AddRef.RISCV64.Event))

def writerCost (p : Profile) (es : WriterLog) :=
  StreamFrame.Registered.cost (StreamFrame.Registered.charge p) es

/-- Use the nested engines without any image or admission hypothesis. -/
def writerSteps (u : StreamFrame.RISCV64.Invocation) (ring : Load .linuxRV) :=
  let rest := StreamFrame.RISCV64.lengthChildren u
    (StreamFrame.RISCV64.readerChildren u (StreamFrame.RISCV64.addChildren u (StreamFrame.RISCV64.markChildren u)))
  StreamFrame.RISCV64.gateChildren u ring
    (StreamFrame.Registered.withVarint (α := StreamFrame.RISCV64.PutLog) rest (StreamFrame.RISCV64.putRun u) (fun _ _ _ => False))

def writerRun (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) (s t : RAMMachine) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.Registered.First StreamFrame.RISCV64.engine .linuxRV u.b (writerSteps u ring) s t

def writerChecked (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (s t : RAMMachine) (es : WriterLog) :=
  ∃ q job, let u := writerGuest a layout q job s
           StreamFrame.RISCV64.Loaded (a.calls (writerSite .linuxRV)) u ∧
           ∃ img : StreamFrame.RISCV64.Images u ring,
             StreamFrame.Registered.Route StreamFrame.RISCV64.engine .linuxRV u.b (StreamFrame.RISCV64.children img) es s t

def writerChild (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) : Children RAMMachine where
  Log := WriterLog
  run k s t := k = .frame ∧ writerRun a layout ring s t
  witness k s t es := k = .frame ∧ writerChecked a layout ring s t es

end Quic.StreamOut.RISCV64
