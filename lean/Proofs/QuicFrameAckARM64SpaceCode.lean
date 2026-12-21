import Proofs.QuicFrameAckARM64AtSpace

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots temps : Slots} {k : SpaceID}
open Quic.StreamFree.Registered (readsImage)

theorem AtSpace.linked (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.Registered.LinkedCall os.profile (a.calls (k.call.index os.profile)) s.mem.read8
      (fun v n => s.mem.canExec v n = true) (spaceOut os.profile a.b) := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  apply k.linked e.geometry e.incoming.1 e.located e.link im
  intro v n hit
  exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ hit)

theorem AtSpace.pcEq (h : AtSpace a m slots temps k s) : s.pc = a.b.child .space := by
  rw [h.pc]
  cases k <;> rfl

theorem space_entry (d : Load os.profile) : (spaceLoad d).actualEntry = d.actualEntry := by
  cases os <;> rfl

theorem space_link (d : Load os.profile) :
    (spaceLoad d).actualCall + 4 = continuation d := by
  cases os <;> rfl

theorem AtSpace.site (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.Registered.LinkedCall (spaceOS os).profile (spaceLoad (a.calls (k.call.index os.profile))) s.mem.read8
      (fun v n => s.mem.canExec v n = true) (Space.ARM64.outputPtr s) := by
  rw [h.out]
  have link := h.linked e
  cases os <;> exact link

theorem AtSpace.child (h : AtSpace a m slots temps k s) (z : SpaceImage a) :
    Space.ARM64.HasImage (a.b.child .space) s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 7 := i.isLt
  exact (z.fixed _ (offset_in z.valid
    (show inside (spaceText a.b) (a.b.child .space) 28 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (show 4*i.val+j < 28 by omega))).notWritable

end Quic.FrameAck.ARM64
