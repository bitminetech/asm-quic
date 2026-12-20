import Expected.QuicStreamRefRISCV64
import Expected.QuicStreamOutRecordCall
import Expected.QuicStreamOutRISCV64Platform

noncomputable section
namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region Address)
open Quic.StreamOut.Registered

abbrev RecordLog := List StreamRef.RISCV64.Event

def recordArgs (a : Invocation) (s : RAMMachine) : StreamRef.RISCV64.Call :=
  let used := mappedBytes (mapping a s) (a.b.packet+48) 8
  let slot := refAddress a.b (UInt64.ofBitVec used)
  ⟨s,a.b.child .record,a.b.packet,refKind .linuxRV a.b,a.b.stream,refSlot .linuxRV a.b,
    childSP .linuxRV a.b,(s.regs.get? .x1).getD 0,
    a.physical (a.b.packet+48),a.physical slot,a.physical (slot+8),
    a.physical (refKind .linuxRV a.b),a.physical a.b.stream,a.physical (refSlot .linuxRV a.b),
    mapping a s⟩

structure RecordImage (a : Invocation) : Prop where
  text : RefText .linuxRV a.b
  aligned : (a.b.child .record).toNat % 4 = 0
  linear : ∀ i < 160, a.physical (a.b.packet + BitVec.ofNat 64 i) =
    a.physical a.b.packet + BitVec.ofNat 64 i
  backing : (Region.mk (a.physical a.b.packet) 160).Valid
  fetch : ∀ s, PlatformFrame a s → ∀ m, ProtectedFrame a.footprint s m →
    ∀ i ∈ StreamRef.RISCV64.offsets, InitialFetchGranules (mapping a s) m
      (a.b.child .record + BitVec.ofNat 64 i)
      (StreamRef.RISCV64.half i) (StreamRef.RISCV64.half (i+2))
  read : ∀ s, PlatformFrame a s → ∀ v width, canRead a.b v width →
    StreamRef.RISCV64.LoadLease (mapping a s) s a.footprint v (a.physical v) width
  write : ∀ s, PlatformFrame a s → ∀ m, ProtectedFrame a.footprint s m →
    ∀ v, canWrite a.b v 8 → OrdinaryWordWrite m v (a.physical v)

def recordChildren (a : Invocation) (rest : Children RAMMachine) :=
  withRecord rest (fun s t => StreamRef.RISCV64.run (recordArgs a s) t) fun s t (es : RecordLog) =>
    let c := recordArgs a s
    Nonempty (StreamRef.RISCV64.Entry c) ∧ StreamRef.RISCV64.run c t ∧
      StreamRef.RISCV64.Observed StreamRef.RISCV64.offsets s es t ∧
      ∀ event ∈ es, StreamRef.RISCV64.Fits c event

end Quic.StreamOut.RISCV64
