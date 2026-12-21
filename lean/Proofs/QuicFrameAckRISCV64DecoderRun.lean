import Proofs.QuicFrameAckRISCV64DecoderGrant
import Proofs.QuicV3RISCV64Equal

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {j : TripleSite} {i : Nat}

def decoderRun (s t : RAMMachine) :=
  SetLossTimer.RFC9002.First V3.RVBody.advance (fun t => t.regs.get? .PC = s.regs.get? .x1) s t

def decoderWitness (a : Invocation) (s t : RAMMachine) (es : List Obs) :=
  ∃ (j : TripleSite) (i : Nat) (k : V3.RVBody.Call),
    k.g.s = s ∧ k.g.d.a = j.args .linuxRV a.b i ∧
    k.g.d.l = a.calls (j.call.index .linuxRV) ∧
    k.g.physical = a.physical ∧ V3.Witness (V3.RVBody.model) k t es

def decoderChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum (List Obs) rest.Log
  run c s t := match c with
    | .triple => decoderRun s t
    | _ => rest.run c s t
  witness c s t e := match c,e with
    | .triple,.inl es => decoderWitness a s t es
    | .triple,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness c s t es

def decoderTrace (a : Invocation) (j : TripleSite) (i : Nat) (wire : Wire) :=
  V3.trace V3.RVBody.blocks (j.args .linuxRV a.b i) (tags 3 wire)

theorem decoderInput (e : Loaded l a) (h : DecoderReady a s j i)
    (v : Address) (hit : a.b.input.Contains v) :
    mappedRead a.physical s v = byte (bytes a a.initial) v := by
  have eq := h.frame.protectedBytes e v (.inr hit)
  unfold byte
  rw [← eq]
  simp [bytes,mappedBytesView,v.isLt]

theorem actualDecoder (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    (first : V3.Returned (V3.RVBody.model) (decoderInvocation e d h) t) :
    decoderRun s t := by
  unfold decoderRun
  have ret : s.regs.get? .x1 = some (j.args .linuxRV a.b i).ret := h.link
  rw [ret]
  exact first

theorem runDecoder (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    {wire : Wire} (input : bytesAt a.b (bytes a a.initial) i = wire) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest)
      [.nested .triple (.inl (decoderTrace a j i wire))] s t ∧
      V3.RVBody.ABI (decoderInvocation e d h) t ∧
      V3.RVBody.Frame (decoderInvocation e d h) t ∧
      RetainsRegs s t ∧
      j.Decoded .linuxRV a.b i wire (bytes a t) (t.regs.get? .x10) ∧
      (decoderTrace a j i wire).length ≤ 320 := by
  let k := decoderInvocation e d h
  obtain ⟨t,w⟩ := V3.realize (V3.RVBody.model) V3.RVBody.blocks V3.RVBody.simulation k
  have sel := j.selectors (i := i) e.geometry (decoderInput e h) 3 i
  rw [input] at sel
  have trace : V3.log (V3.RVBody.model) V3.RVBody.blocks k = decoderTrace a j i wire :=
    congrArg (V3.trace V3.RVBody.blocks (j.args .linuxRV a.b i)) sel
  have exp : V3.expected (V3.RVBody.model) k = V3.reference i wire :=
    congrArg (V3.reference i) ((j.wireEq e.geometry (decoderInput e h) i).trans input)
  have out := w.result
  rw [V3.Gives,exp] at out
  have actual := actualDecoder e d h (t := t) w.first
  refine ⟨t,.call .triple (Call.header.present .linuxRV) ?_ actual ?_ ?_,
    w.abi,w.frame,V3.RVBody.returnedRegisters k w.first,j.decoded (word := (V3.RVBody.model).word k t) ?_ out,
    trace ▸ w.bound⟩
  · exact h.pc
  · exact ⟨j,i,k,rfl,rfl,rfl,rfl,trace ▸ w⟩
  · intro u other
    exact SetLossTimer.RFC9002.First.unique actual (show decoderRun s u from other)
  · intro n hn
    have fit := subvalid (j.resultValid e.geometry i).1
      (j.store (i := i) e.geometry (n := 8) (v := (j.args .linuxRV a.b i).slot n) ⟨rfl,n,hn,rfl⟩).2.2.2
    exact mappedWord (a := a) (s := t) fit rfl

end Quic.FrameAck.RISCV64
