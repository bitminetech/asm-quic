import Expected.QuicStreamReadRISCV64
import Expected.QuicStreamFrameReaderCall
import Expected.QuicStreamFrameRISCV64Platform

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered

def readerFoot (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (a.b.stack .linuxRV).Contains v ∧ (a.physical v).toNat = i

structure ReaderImage (a : Invocation) : Prop where
  text : ReaderText .linuxRV a.b
  aligned : (a.b.child .payload).toNat % 4 = 0
  image : ∀ i < StreamRead.RISCV64.fetchBytes.length,
    let v := StreamRead.address (a.b.child .payload) i
    mappedRead a.physical a.initial v = StreamRead.RISCV64.fetchBytes[i]! ∧
      a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ m, ProtectedFrame (readerFoot a) s m →
    ∀ i ∈ StreamRead.RISCV64.offsets,
      InitialFetchGranules (mapping a m) m (StreamRead.address (a.b.child .payload) i)
        (StreamRead.RISCV64.halfword i) (StreamRead.RISCV64.halfword (i+2))
  read : ∀ s, PlatformFrame a s → ∀ m, ProtectedFrame (readerFoot a) s m →
    ∀ v w, canRead a.b v w →
      OrdinaryRead (mapping a m) m v w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr v) (.Load .Data)).run m = .ok (.Virtaddr v) m
  write : ∀ s, PlatformFrame a s → ∀ m, ProtectedFrame (readerFoot a) s m →
    ∀ v, a.b.wire.Contains v → OrdinaryByteWrite m v (a.physical v)

def readerState (a : Invocation) (s : RAMMachine) : StreamRead.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,readerFoot a,a.b.q.arena,a.b.q.start+a.b.q.room,
    visibleHeader a.b a.publicHeader,a.payloadLoan,[]⟩

def readerRun (a : Invocation) (s t : RAMMachine) (es : ReaderLog) :=
  let d := a.calls (readerSite .linuxRV)
  StreamRead.RISCV64.Steps (StreamRead.continuation d) s es t

def readerChildren (a : Invocation) (rest : Children RAMMachine) :=
  withReader rest (readerRun a) fun s t es =>
    StreamRead.RISCV64.Loaded (a.calls (readerSite .linuxRV)) (readerState a s) ∧
    readerRun a s t es ∧ readerCert .linuxRV a.b es

end Quic.StreamFrame.RISCV64
