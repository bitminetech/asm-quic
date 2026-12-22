import Expected.QuicFrameAckARM64DecoderRun
import Proofs.QuicFrameAckARM64DecoderGrant
import Proofs.QuicV3ARM64Equal

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {j : TripleSite} {i : Nat}

theorem decoderInput (e : Loaded l a) (h : DecoderReady a s j i)
    (v : Address) (hit : a.b.input.Contains v) :
    s.mem.read8 v = byte (bytes a.initial.mem) v := by
  have eq := Framed.outside h.frame v (e.geometry.protectedRead (by simp) hit)
  unfold byte
  rw [← eq]
  exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address s.mem v)).symm

theorem actualDecoder (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    (first : V3.Returned (V3.ARM64.model (decoderOS os)) (decoderInvocation e d h) t) :
    decoderRun a s t := by
  unfold decoderRun
  rw [h.link]
  exact first

theorem runDecoder (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    {wire : Wire} (input : bytesAt a.b (bytes a.initial.mem) i = wire) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest)
      [.nested .triple (.inl (decoderTrace a j i wire))] s t ∧
      V3.ARM64.ABI (decoderInvocation e d h) t ∧
      V3.ARM64.Frame (decoderInvocation e d h) t ∧
      j.Decoded os.profile a.b i wire (bytes t.mem) (some (reg t 0)) ∧
      (decoderTrace a j i wire).length ≤ 320 := by
  let k := decoderInvocation e d h
  obtain ⟨t,w⟩ := V3.realize (V3.ARM64.model (decoderOS os)) V3.ARM64.blocks V3.ARM64.simulation k
  have sel := j.selectors (i := i) e.geometry (decoderInput e h) 3 i
  rw [input] at sel
  have trace : V3.log (V3.ARM64.model (decoderOS os)) V3.ARM64.blocks k = decoderTrace a j i wire :=
    congrArg (V3.trace V3.ARM64.blocks (j.args os.profile a.b i)) sel
  have exp : V3.expected (V3.ARM64.model (decoderOS os)) k = V3.reference i wire :=
    congrArg (V3.reference i) ((j.wireEq e.geometry (decoderInput e h) i).trans input)
  have out := w.result
  rw [V3.Gives,exp] at out
  have actual := actualDecoder e d h (t := t) w.first
  refine ⟨t,.call .triple (Call.header.present os.profile) ?_ actual ?_ ?_,
    w.abi,w.frame,j.decoded (word := (V3.ARM64.model (decoderOS os)).word k t) ?_ out,
    trace ▸ w.bound⟩
  · exact congrArg some h.pc
  · exact ⟨j,i,k,rfl,rfl,rfl,trace ▸ w⟩
  · intro u other
    exact SetLossTimer.RFC9002.First.unique actual (show decoderRun a s u from other)
  · intro n hn
    have fit := subvalid (j.resultValid e.geometry i).1
      (j.store (i := i) e.geometry (n := 8) (v := (j.args os.profile a.b i).slot n) ⟨rfl,n,hn,rfl⟩).2.2.2
    exact read_word t.mem _ fit

end Quic.FrameAck.ARM64
