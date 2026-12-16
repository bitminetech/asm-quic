import Models.RISCV64Resident
import Expected.QuicStreamDropRISCV64Path
import Expected.QuicStreamDropRISCV64Access
import Expected.QuicStreamDropModel

noncomputable section

namespace Quic.StreamDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

structure Ready (l : Load .linuxRV) (a : Invocation) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access l a d
  setup : Setup l (buffers a) (mappedRead a.physical a.initial)

def run (l : Load .linuxRV) (a : Invocation) (events : List Event)
    (r : Invocation × RAMMachine) : Prop :=
  r.1 = a ∧ FullSteps (buffers a).entry (receiveBuffers .linuxRV (buffers a)).entry (buffers a).heapEntry events a.initial r.2 ∧
    r.2.regs.get? .PC = some (continuation l)

def releasePrefix (l : Load .linuxRV) (a : Invocation) (events : List Event)
    (r : RAMMachine) : Prop :=
  ∀ before after s,
    events = before ++ after →
    Steps l.actualEntry a.callee.actualEntry before a.initial s →
    Steps l.actualEntry a.callee.actualEntry after s r →
    s.regs.get? .PC = some a.callee.actualEntry →
    ∃ invocation : Quic.HeapFree.RISCV64.Invocation,
      invocation.initial = s ∧ invocation.extent = a.extent ∧
      invocation.physical = a.physical ∧ invocation.footprint = a.footprint ∧
      reg s .x10 = (buffers a).state ∧ reg s .x11 = reg a.initial .x2 - 16 ∧
      Quic.HeapFree.RISCV64.LoadedEntry a.callee invocation

def straight (a : Invocation) (events : List Event) (s t : RAMMachine) :=
  Steps (buffers a).entry (buffers a).heapEntry events s t ∧
  ∀ event ∈ events, event.pc ≠ (buffers a).heapEntry

/-- The release loop permits only checked calls to heap_free. The remainder
    consists of caller instructions and at most one fully loaded receive
    invocation with its own nested calls and exact continuation. -/
def allCalls (l : Load .linuxRV) (a : Invocation) (es : List Event) (r : RAMMachine) : Prop :=
  ∃ first s, Steps (buffers a).entry (buffers a).heapEntry first a.initial s ∧
    releasePrefix l a first s ∧
    ((∃ rest, es = first ++ rest ∧ straight a rest s r) ∨
     ∃ pre inner post d, ∃ c : StreamDropRx.RISCV64.Invocation, ∃ t,
       es = first ++ pre ++ inner ++ post ∧ Access l a d ∧
       straight a pre s c.initial ∧ StreamDropRx.RISCV64.buffers c = receiveBuffers .linuxRV (buffers a) ∧
       c.callee = d.release ∧ c.physical = a.physical ∧ c.footprint = a.footprint ∧
       StreamDropRx.RISCV64.Loaded d.receiver c ∧
       StreamDropRx.RISCV64.run d.receiver c inner (c,t) ∧
       StreamDropRx.RISCV64.releaseCalls d.receiver c inner (c,t) ∧ straight a post t r)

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

end Quic.StreamDrop.RISCV64
