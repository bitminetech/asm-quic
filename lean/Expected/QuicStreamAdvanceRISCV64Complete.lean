import Models.RISCV64Resident
import Expected.QuicStreamAdvanceRISCV64Checked
import Expected.QuicStreamAdvanceModel

noncomputable section

namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

structure Ready (l : Load .linuxRV) (a : Invocation) : Prop where
  loaded : Loaded l a
  services : ∃ d, Services a d
  setup : Setup l (buffers a) (mappedRead a.physical a.initial)

def run (l : Load .linuxRV) (a : Invocation) (events : List Event)
    (r : Invocation × RAMMachine) : Prop :=
  r.1 = a ∧ FullSteps (buffers a).entry ((buffers a).rangesPC .linuxRV) (buffers a).heapEntry events a.initial r.2 ∧
    r.2.regs.get? .PC = some (continuation l)

def allCalls (_l : Load .linuxRV) (a : Invocation)
    (es : List Event) (r : RAMMachine) : Prop :=
  ∃ d, Services a d ∧ Checked a d es a.initial r

def registered : Model .linuxRV where
  Initial := Invocation
  Final := Invocation × RAMMachine
  entry := Ready
  run := run
  buffers := buffers
  before := fun a => mappedBytesView a.physical a.initial
  after := fun (a, s) => mappedBytesView a.physical s
  input := fun a => a.input
  status := fun (_, s) => reg s .x10
  abi := fun l a (_, s) => s.regs.get? .PC = some (continuation l) ∧
    ResidentFrame a.footprint a.initial s
  callsValid := fun l a es r => allCalls l a es r.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.StreamAdvance.RISCV64
