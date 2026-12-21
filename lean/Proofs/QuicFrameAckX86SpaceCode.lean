import Proofs.QuicFrameAckX86AtSpace

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots temps : Slots} {k : SpaceID}
open Quic.StreamFree.Registered (readsImage)

theorem AtSpace.linked (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.Registered.LinkedCall os.profile (a.calls (k.call.index os.profile)) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) (spaceOut os.profile a.b) := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  apply k.linked e.geometry e.incoming.1 e.located e.link im
  intro v n hit i hi
  exact (e.executable _ (offset_in e.geometry.code hit hi)).1

theorem AtSpace.pcEq (h : AtSpace a m slots temps k s) : s.rip = a.b.child .space := by
  rw [h.pc]
  cases k <;> rfl

theorem space_entry (d : Load os.profile) : (spaceLoad d).actualEntry = d.actualEntry := by
  cases os <;> rfl

theorem space_link (d : Load os.profile) :
    (spaceLoad d).actualCall + 5 = continuation d := by
  cases os <;> rfl

theorem AtSpace.site (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.Registered.LinkedCall (spaceOS os).profile (spaceLoad (a.calls (k.call.index os.profile))) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) s.regs.rsi := by
  rw [h.out]
  have link := h.linked e
  cases os <;> exact link

theorem AtSpace.child (h : AtSpace a m slots temps k s) (z : SpaceImage a) :
    Space.X86_64.memoryImage (a.b.child .space) s.mem = Space.Registered.image os.profile := by
  have len : (Space.Registered.image os.profile).length = 22 := by cases os <;> rfl
  apply List.ext_getElem
  · simp [Space.X86_64.memoryImage,len]
  intro i hi hj
  have hit : (spaceText a.b).Contains (a.b.child .space + BitVec.ofNat 64 i) :=
    offset_in z.valid (show inside (spaceText a.b) (a.b.child .space) 22 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (len ▸ hj)
  simp only [Space.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  rw [h.frame _ (z.fixed _ hit).notWritable,z.child i hj]

end Quic.FrameAck.X86_64
