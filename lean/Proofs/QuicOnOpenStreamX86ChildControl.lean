import Proofs.QuicOnOpenStreamX86Created
import Proofs.QuicOnOpenStreamX86Precise

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {es : List Event} {m : Bytes}

theorem child_control (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k active) es t)
    (view : View a.b (bytes t.mem) m) : Control a m t := by
  have h := child_frame e k active w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.X86_64.precise_return (create_loaded e k active) w
  have abi := d.abi
  have frame : Framed a t := by
    apply k.held.frame.extend
    have f := d.frame
    unfold Quic.StreamNew.X86_64.Framed at f
    rw [child_buffers] at f

    intro v away
    apply f v
    intro bad
    exact away (bad.elim Or.inl (fun hit => .inr (.inr (submem e.geometry.createWrite hit))))

  have event : wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
    have first : Cell os.profile a.b (frameBase a.b) := by
      have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
      rw [zero]
      exact (temp_position e (by decide) (by decide)).1
    exact (h.word e.geometry first (by rw [frame_eq _ os];exact Nat.le_refl _)).trans k.held.event
  have stack : s.regs.rsp + 8 = frameBase a.b := by rw [k.sp];bv_omega
  exact ⟨frame,view,spill,abi.2.2.1,abi.2.2.2.2.trans k.held.ambient,
    ⟨(abi.2.2.2.1 .r12 (by simp [HeapFree.X86_64.preserved])).trans k.held.reserved.1,
      (abi.2.2.2.1 .r13 (by simp [HeapFree.X86_64.preserved])).trans k.held.reserved.2.1,
      (abi.2.2.2.1 .r14 (by simp [HeapFree.X86_64.preserved])).trans k.held.reserved.2.2.1,
      (abi.2.2.2.1 .r15 (by simp [HeapFree.X86_64.preserved])).trans k.held.reserved.2.2.2⟩,
    abi.2.1.trans stack,(abi.2.2.2.1 .rbx (by simp [HeapFree.X86_64.preserved])).trans k.held.state,
    (abi.2.2.2.1 .rbp (by simp [HeapFree.X86_64.preserved])).trans k.held.actions,
    event⟩

end Quic.OnOpenStream.X86_64
