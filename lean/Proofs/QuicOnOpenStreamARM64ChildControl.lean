import Proofs.QuicOnOpenStreamARM64Created
import Proofs.QuicOnOpenStreamARM64Precise

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {es : List Event} {m : Bytes}

theorem child_control (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k active) es t)
    (view : View a.b (bytes t.mem) m) : Control a m t := by
  have h := child_frame e k active w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.ARM64.precise_return (create_loaded e k active) w
  have abi := d.abi
  have frame : Framed a t := by
    apply k.held.frame.extend
    have f := d.frame
    unfold Quic.StreamNew.ARM64.Framed at f
    rw [child_buffers] at f
    refine ⟨?_,f.perm,f.readable⟩
    intro v away
    apply f.outside v
    intro bad
    exact away (bad.elim Or.inl (fun hit => .inr (.inr (submem e.geometry.createWrite hit))))
  exact ⟨frame,view,spill,abi.2.2.1,abi.2.2.2.1.trans k.held.vector,
    abi.2.2.2.2.1.trans k.held.thread,abi.2.2.2.2.2.1.trans k.held.fpsr,
    ⟨(abi.2.2.2.2.2.2.1 18 (by decide)).trans k.held.reserved.1,
      (abi.2.2.2.2.2.2.1 25 (by decide)).trans k.held.reserved.2.1,
      (abi.2.2.2.2.2.2.1 26 (by decide)).trans k.held.reserved.2.2.1,
      (abi.2.2.2.2.2.2.1 27 (by decide)).trans k.held.reserved.2.2.2.1,
      (abi.2.2.2.2.2.2.1 28 (by decide)).trans k.held.reserved.2.2.2.2.1,
      (abi.2.2.2.2.2.2.1 31 (by decide)).trans k.held.reserved.2.2.2.2.2⟩,
    abi.2.1.trans k.held.sp,(abi.2.2.2.2.2.2.1 20 (by decide)).trans k.held.state,
    (abi.2.2.2.2.2.2.1 21 (by decide)).trans k.held.actions,(abi.2.2.2.2.2.2.1 23 (by decide)).trans k.held.event⟩

end Quic.OnOpenStream.ARM64
