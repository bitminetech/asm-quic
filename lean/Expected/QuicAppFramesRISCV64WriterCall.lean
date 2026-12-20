import Expected.QuicAppFramesWriter
import Expected.QuicAppFramesRISCV64Platform
import Expected.QuicStreamOutRISCV64Images

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)


def writerFoot (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (a.physical v).toNat = i ∧
    ((writerText .linuxRV a.b).Contains v ∨
      (Region.mk (localPtr .linuxRV a.b 0) 40).Contains v)


def writerGuest (a : Invocation) (layout : WriterMap .linuxRV) (q : AppFrames.State)
    (job : Stream) (s : RAMMachine) : StreamOut.RISCV64.Invocation :=
  ⟨s,a.calls (writerSite .linuxRV),layout.calls,writer a.b a.calls layout q job,
    a.publicHeader,a.payloadLoan,a.physical,a.executable,a.readable,writerFoot a⟩

/-- Permissions, code and translation facts for the writer and its callees.
    The live invocation, including all request values, is established by the caller. -/
structure WriterImage (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) where
  text : WriterText a.b a.calls layout
  aligned : (a.b.child .stream).toNat % 4 = 0
  image : readsImage (mappedRead a.physical a.initial) (a.b.child .stream)
    (StreamOut.Registered.fetchImage .linuxRV)
  executable : ∀ v, (writerText .linuxRV a.b).Contains v → a.executable v
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ StreamOut.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.child .stream + BitVec.ofNat 64 off)
      (StreamOut.RISCV64.halfword off) (StreamOut.RISCV64.halfword (off + 2))
  nested : ∀ q job s,
    (∀ v : Quic.Baseline.Address, untouched .linuxRV a.b v →
      (Quic.HeapFree.RISCV64.mappedBytesView a.physical s) v.toNat = (Quic.HeapFree.RISCV64.mappedBytesView a.physical a.initial) v.toNat) →
    StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s) →
    StreamOut.RISCV64.Images (writerGuest a layout q job s) layout.lower ring

end Quic.AppFrames.RISCV64
