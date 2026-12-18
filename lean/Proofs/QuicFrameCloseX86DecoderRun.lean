import Proofs.QuicFrameCloseX86DecoderFrame

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.SetLossTimer.RFC9002 (First)

def decoderTrace (b : Buffers) (os : OS) (orig : Bytes) :=
  V3.trace Quic.V3.X86_64.blocks (b.args os.profile) (widths b os.profile orig)

theorem decoderInput (h : DecoderReady a s)
    (v : Address) (safe : untouched os.profile a.b v) :
    s.mem.read v = sourceRead (original a) v := by

  have eq := Framed.outside h.held.frame v safe
  unfold sourceRead original
  rw [← eq]
  exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.X86_64.bytes_address s.mem v)).symm

theorem runDecoder (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a)
      [.decode (decoderTrace a.b os (original a))] s t ∧
      Control a (original a) t ∧ t.rip = (a.b.decoderRet os.profile) ∧
      Decoded os.profile a.b (original a) (bytes t.mem) (some t.regs.rax) ∧
      (decoderTrace a.b os (original a)).length ≤ 320 := by
  let k := decoderInvocation e d h
  obtain ⟨t,w⟩ := V3.realize (Quic.V3.X86_64.model os) Quic.V3.X86_64.blocks Quic.V3.X86_64.simulation k
  have tags := widthsEq e.geometry (decoderInput h) 3 a.b.first
  have trace : V3.log (Quic.V3.X86_64.model os) Quic.V3.X86_64.blocks k = decoderTrace a.b os (original a) :=
    congrArg (V3.trace Quic.V3.X86_64.blocks (a.b.args os.profile)) tags
  have exp : V3.expected (Quic.V3.X86_64.model os) k = parse a.b (original a) :=
    congrArg (V3.reference a.b.first) (wireEq e.geometry (decoderInput h))
  have out := w.result
  rw [V3.Gives,exp] at out
  have actual : decoderRun a s t := w.first
  refine ⟨t, .call .decoder ?_ actual ?_ ?_, decoderFrame e d h w.abi w.frame,
    w.first.2,decoded (read := (Quic.V3.X86_64.model os).word k t) ?_ out,trace ▸ w.bound⟩
  · exact congrArg some h.pc
  · exact ⟨cov,k,rfl,rfl,rfl,trace ▸ w⟩
  · intro u other
    exact First.unique actual (show decoderRun a s u from other)
  · intro j hj
    have fit := (resultWord e.geometry hj).fit
    exact read_word t.mem _ fit

end Quic.FrameClose.X86_64
