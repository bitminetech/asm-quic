import Proofs.QuicFrameCloseRISCV64DecoderFrame

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open Quic.SetLossTimer.RFC9002 (First)

def decoderTrace (b : Buffers) (orig : Bytes) :=
  V3.trace Quic.V3.RVBody.blocks (b.args .linuxRV) (widths b .linuxRV orig)

theorem decoderInput (h : DecoderReady a s)
    (v : Address) (safe : untouched .linuxRV a.b v) :
    (mappedRead a.physical s) v = sourceRead (original a) v := by

  have eq := h.held.frame.2 v safe
  unfold sourceRead
  change _ = (bytes a a.initial v.toNat).toBitVec
  rw [← eq]
  simp [bytes,mappedBytesView,v.isLt]

theorem runDecoder (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (cov : coverage) :
    ∃ t, Route engine .linuxRV a.b (children a)
      [.decode (decoderTrace a.b (original a))] s t ∧
      Control a (original a) t ∧ t.regs.get? .PC = some (a.b.decoderRet .linuxRV) ∧
      Decoded .linuxRV a.b (original a) (bytes a t) (t.regs.get? .x10) ∧
      (decoderTrace a.b (original a)).length ≤ 320 := by
  let k := decoderInvocation e d h
  obtain ⟨t,w⟩ := V3.realize (Quic.V3.RVBody.model) Quic.V3.RVBody.blocks Quic.V3.RVBody.simulation k
  have tags := widthsEq e.geometry (decoderInput h) 3 a.b.first
  have trace : V3.log (Quic.V3.RVBody.model) Quic.V3.RVBody.blocks k = decoderTrace a.b (original a) :=
    congrArg (V3.trace Quic.V3.RVBody.blocks (a.b.args .linuxRV)) tags
  have exp : V3.expected (Quic.V3.RVBody.model) k = parse a.b (original a) :=
    congrArg (V3.reference a.b.first) (wireEq e.geometry (decoderInput h))
  have out := w.result
  rw [V3.Gives,exp] at out
  have actual : decoderRun a s t := w.first
  refine ⟨t, .call .decoder ?_ actual ?_ ?_, decoderFrame e d h w.abi w.frame,
    w.first.2,decoded (read := (Quic.V3.RVBody.model).word k t) ?_ out,trace ▸ w.bound⟩
  · exact h.pc
  · exact ⟨cov,k,rfl,rfl,rfl,trace ▸ w⟩
  · intro u other
    exact First.unique actual (show decoderRun a s u from other)
  · intro j hj
    have fit := (resultWord e.geometry hj).fit
    exact mappedWord (a := a) (s := t) fit rfl

end Quic.FrameClose.RISCV64
