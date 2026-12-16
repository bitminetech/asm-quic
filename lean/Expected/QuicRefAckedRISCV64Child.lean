import Expected.QuicRefAckedRISCV64Entry
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedRISCV64Entry

noncomputable section
namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

variable {l : Load .linuxRV}

def streamArgs (a : Invocation) (d : Children l) (s : RAMMachine) : StreamAcked.Registered.Buffers :=
  ⟨(d.load .stream).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.extent⟩

def streamInvoke (a : Invocation) (d : Children l) (s : RAMMachine)
    (i : StreamAcked.Registered.Input (mappedBytesView a.physical s) (streamArgs a d s)) :
    StreamAcked.RISCV64.Invocation :=
  ⟨s,d.load .stream,a.extent,a.physical,a.footprint,i⟩

end Quic.RefAcked.RISCV64
