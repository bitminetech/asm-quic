import Expected.QuicRecordGoneKids
import Expected.QuicRefAckedRISCV64Entry
import Expected.QuicRefLostRISCV64Entry
import Expected.QuicRecordGoneRISCV64Entry

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

variable {l : Load .linuxRV}

structure AckContext (a : Invocation) (d : Children l) (s : RAMMachine) (b : RefAcked.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .ack
  storage : RefAcked.RISCV64.buffers b = ackBuffers (buffers a) d
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

structure LossContext (a : Invocation) (d : Children l) (s : RAMMachine) (b : RefLost.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .loss
  storage : RefLost.RISCV64.buffers b = lossBuffers (buffers a) d
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

end Quic.RecordGone.RISCV64