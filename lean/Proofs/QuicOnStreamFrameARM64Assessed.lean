import Proofs.QuicOnStreamFrameARM64LimitFrame
import Proofs.QuicOnStreamFrameARM64Prepare


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Assessed (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input
  slot : reg s 25 = selected a.input
  ptr : reg s 26 = pointer a.input

theorem assessed {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (slot : wordAt m (a.b.output+8) = selected a.input)
    (d : Limited a s t) :
    Assessed a t 128 ∧ CheckedLimits a.input (bytes t.mem) := by
  obtain ⟨frame,spill,checked⟩ := d.effects e k nz same slot
  have keep := d.keep.1
  have rest := d.keep.2
  have sp := (congrArg State.sp rest).trans (k.sp.trans (child_stack a).symm)
  have pc : t.pc = a.b.entry + BitVec.ofNat 64 128 := by rw [d.pc]; cases os <;> rfl
  refine ⟨⟨⟨frame,fun _ _ => rfl,spill,d.live,
    (congrArg State.vregs rest).trans k.vector,
    (congrArg State.tpidrEl0 rest).trans k.thread,
    (congrArg State.fpsr rest).trans k.fpsr,
    ⟨(keep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.reserved.1,rfl⟩,sp⟩,pc,d.status,
    (keep 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.state,
    (keep 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.output,
    (keep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.inputAddr,
    (keep 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.payload,
    (keep 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.offset,
    (keep 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.stop,
    (keep 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.stream,
    (keep 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans k.ptr⟩,checked⟩

end Quic.OnStreamFrame.ARM64
