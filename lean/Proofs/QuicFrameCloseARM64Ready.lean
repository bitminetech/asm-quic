import Proofs.QuicFrameCloseARM64Call

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Held := fun {os : OS} (a : Invocation os) => Control a

structure DecoderReady (a : Invocation os) (s : State) : Prop where
  held : Held a (original a) s
  pc : s.pc = a.b.decoder
  link : reg s 30 = a.b.entry + 40
  packet : reg s 0 = a.b.packet
  bounds : reg s 1 = a.b.request
  output : reg s 2 = frameBase a.b + 64

def decoderLog (p : Buffers) : List Event :=
  [⟨p.entry + 36, 4, []⟩]

theorem enter_decoder (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 36)
    (state : reg s 0 = a.b.packet) (handle : reg s 1 = a.b.request)
    (output : reg s 2 = frameBase a.b + 64) :
    ∃ t, Runs a (decoderLog a.b) s t ∧ DecoderReady a t := by
  let t := op97fffe8b s
  refine ⟨t,site9 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.now,c.request⟩,?_,?_,state,handle,output⟩
  · change s.pc + (-1492) = _
    rw [pc]
    exact decoder_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ connectLog b ++ decoderLog b

theorem to_decoder (e : Loaded load a) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ DecoderReady a t := by
  obtain ⟨s,push,f⟩ := push_all e
  obtain ⟨u,setup,c,pc,state,handle,output⟩ := connect e f
  obtain ⟨t,call,ready⟩ := enter_decoder e c pc state handle output
  exact ⟨t,(push.append setup).append call,ready⟩

end Quic.FrameClose.ARM64
