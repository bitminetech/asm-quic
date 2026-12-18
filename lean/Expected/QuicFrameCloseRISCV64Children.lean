import Expected.QuicFrameCloseRISCV64DecoderLease

noncomputable section
namespace Quic.FrameClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

def drainState (a : Invocation) (s : RAMMachine) : Quic.ConnDrain.RISCV64.State :=
  ⟨⟨a.physical,Executable .linuxRV a.b,Readable .linuxRV a.b⟩,
    ⟨⟨s,a.b.timer,a.b.state,a.b.now,a.b.childSP .linuxRV,a.b.drainRet .linuxRV⟩,
      a.b.peer .linuxRV⟩,s⟩

def coverage : Prop :=
  Equal (V3.requirements (Quic.V3.RVBody.model)) ∧
  Equal (ConnDrain.Registered.requirements (timerProfile .linuxRV) (Quic.ConnDrain.RISCV64.model))

def decoderRun (a : Invocation) (s t : RAMMachine) : Prop :=
  SetLossTimer.RFC9002.First Quic.V3.RVBody.advance (fun s => s.regs.get? .PC = some (a.b.decoderRet .linuxRV)) s t

def drainHistory (a : Invocation) (s t : RAMMachine) (es : List ConnDrain.Registered.Event) : Prop :=
  (Quic.ConnDrain.RISCV64.model).fetched a.calls.drain (drainState a s) es (drainState a t)

def decoderWitness (a : Invocation) (s t : RAMMachine) (es : List Slot.Registered.Obs) : Prop :=
  ∃ k : Quic.V3.RVBody.Call,
    k.g.s = s ∧ k.g.d.a = a.b.args .linuxRV ∧ k.g.d.l = a.calls.decoder ∧
    V3.Witness (Quic.V3.RVBody.model) k t es

def drainWitness (a : Invocation) (s t : RAMMachine) (es : List ConnDrain.Registered.Event) : Prop :=
  (Quic.ConnDrain.RISCV64.model).entry a.calls.drain (drainState a s) ∧
  ConnDrain.Registered.Run (Quic.ConnDrain.RISCV64.model) a.calls.drain (drainState a s) (drainState a t) es ∧
  (Quic.ConnDrain.RISCV64.model).calls a.calls.drain (drainState a s) es (drainState a t)

def children (a : Invocation) : Children RAMMachine where
  run k s t := match k with
    | .decoder => decoderRun a s t
    | .drain => ∃ es, drainHistory a s t es
  witness k s t e := coverage ∧ match k,e with
    | .decoder,.decode es => decoderWitness a s t es
    | .drain,.drain es => drainWitness a s t es
    | _,_ => False

end Quic.FrameClose.RISCV64
