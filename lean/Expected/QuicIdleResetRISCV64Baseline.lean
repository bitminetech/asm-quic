import Expected.QuicIdleResetBaseline
import Expected.QuicIdleResetRISCV64Core

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (apart connectionSize)
open Registered (Load LoadedCall)

structure BaselineState where
  call : Invocation
  machine : RAMMachine

def publicView (s : BaselineState) : Registered.Public :=
  ⟨s.call.base,s.call.conn,s.call.clock,s.call.keep,s.call.stack,s.call.returnPC,inputs s.call⟩

def byteImage : List UInt8 := words.flatMap (bytes ∘ Prod.fst)

def LinkBytes (c : Invocation) (base : Word) (image : List UInt8) : Prop :=
  ∀ i (hi : i < image.length),
    (liveMap c c.initial).byteAt (address base i) = image[i].toBitVec

def EntryAt (l : Load .linuxRV) (s : BaselineState) : Prop :=
  s.machine = s.call.initial ∧ Entry s.call ∧ Nonempty (LeafRAM s.call) ∧
    apart s.call.conn connectionSize (frameBase s.call) 64 ∧
    s.call.base = l.base ∧ s.call.returnPC = l.returnPC ∧
    LoadedCall l (liveMap s.call s.machine).byteAt ∧
    LinkBytes s.call l.base (Linked.byteImage .linuxRV) ∧
    LinkBytes s.call l.pto (Quic.PTOPeriodUncapped.RISCV64.bytes ++ [0x13,0])

def Calls (l : Load .linuxRV) (s : BaselineState) (trace : List Registered.Event) (t : BaselineState) : Prop :=
  ptoBase s.call = l.pto ∧ continuation s.call = l.continuation ∧
  if waitWord s.call = 0 then trace = (disabledTrace s.call).map Registered.embed
  else ∃ events, nested s.call events t.machine ∧ trace = events.map Registered.embed

def Ambient (c : Invocation) (t : RAMMachine) : Prop :=
  Frame c t ∧ ControlsAgree t c.initial

def model : Registered.Target .linuxRV where
  State := BaselineState
  Memory := RAMMachine → Prop
  image := byteImage
  publicView := publicView
  entry := EntryAt
  schedule := fun s tr => ∃ events, schedule s.call events ∧ tr = events.map Registered.embed
  fetched := fun s tr t => s.machine = s.call.initial ∧
    ∃ events, invocationFetched s.call events t.machine ∧ tr = events.map Registered.embed
  memory := fun s m => s.machine.mem = m.mem
  referenceMemory := fun s m => (referenceMemory s.call).mem = m.mem
  status := fun s => (s.machine.regs.get? .x10).getD 0
  pc := fun s => (s.machine.regs.get? .PC).getD 0
  abi := fun s t => ABI s.call t.machine
  calls := Calls
  noExternalEffect := fun s t => Ambient s.call t.machine

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxRV model)

end Quic.IdleReset.RISCV64
