import Expected.QuicFrameCloseX86DecoderLease

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

def drainState {os : OS} (a : Invocation os) (s : Cpu) : Quic.ConnDrain.X86_64.State :=
  ⟨s,a.readable,a.writable,a.executable⟩

def coverage (os : OS) : Prop :=
  Equal (V3.requirements (Quic.V3.X86_64.model os)) ∧
  Equal (ConnDrain.Registered.requirements (timerProfile os.profile) (Quic.ConnDrain.X86_64.model (timerProfile os.profile)))

def decoderRun {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  SetLossTimer.RFC9002.First (Quic.V3.X86_64.advance a.b.decoder) (fun s => s.rip = a.b.decoderRet os.profile) s t

def drainHistory {os : OS} (a : Invocation os) (s t : Cpu) (es : List ConnDrain.Registered.Event) : Prop :=
  (Quic.ConnDrain.X86_64.model (timerProfile os.profile)).fetched a.calls.drain (drainState a s) es (drainState a t)

def decoderWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : List Slot.Registered.Obs) : Prop :=
  ∃ k : Quic.V3.X86_64.Call os,
    k.s = s ∧ k.d.a = a.b.args os.profile ∧ k.d.l = a.calls.decoder ∧
    V3.Witness (Quic.V3.X86_64.model os) k t es

def drainWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : List ConnDrain.Registered.Event) : Prop :=
  (Quic.ConnDrain.X86_64.model (timerProfile os.profile)).entry a.calls.drain (drainState a s) ∧
  ConnDrain.Registered.Run (Quic.ConnDrain.X86_64.model (timerProfile os.profile)) a.calls.drain (drainState a s) (drainState a t) es ∧
  (Quic.ConnDrain.X86_64.model (timerProfile os.profile)).calls a.calls.drain (drainState a s) es (drainState a t)

def children {os : OS} (a : Invocation os) : Children Cpu where
  run k s t := match k with
    | .decoder => decoderRun a s t
    | .drain => ∃ es, drainHistory a s t es
  witness k s t e := coverage os ∧ match k,e with
    | .decoder,.decode es => decoderWitness a s t es
    | .drain,.drain es => drainWitness a s t es
    | _,_ => False

end Quic.FrameClose.X86_64
