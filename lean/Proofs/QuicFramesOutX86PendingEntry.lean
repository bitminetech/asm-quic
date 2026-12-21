import Proofs.QuicFramesOutX86AtPending

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

theorem pendingHit (z : PendingImage a) {i : Nat} (hi : i < 286) :
    (pendingText os.profile a.b).Contains (a.b.child .pending + BitVec.ofNat 64 i) := by
  have extent : Quic.Expected.AppPending.Baseline.imageExtent os.profile = 286 := by
    cases os <;> rfl
  exact offset_in z.text.valid (show inside (pendingText os.profile a.b) (a.b.child .pending) 286 from
    ⟨Nat.le_refl _,by rw [pendingText,extent];exact Nat.le_refl _⟩) hi

theorem AtPending.image (h : AtPending a s) (z : PendingImage a) :
    Quic.AppPending.X86_64.Loaded (a.b.child .pending) s.mem := by
  intro i hi
  exact (h.frame _ (z.text.fixed _ (pendingHit z hi)).notWritable).trans (z.child i hi)

theorem AtPending.entry (h : AtPending a s) (e : Loaded l a) (z : PendingImage a) :
    Quic.Expected.AppPending.X86_64.Entry (pendingOS os) (queryLoad a)
      (pendingArgs os.profile a.b) (a.b.slots.map pendingIndex) s := by
  have g := e.geometry
  have ret := g.pendingReturn (queryLocation a)
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have pf : (pendingOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨?_,?_,h.live,⟨h.state,h.offset,h.selector,h.out⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · have link := pendingLink e.link
    cases os <;> exact link
  · rw [queryEntry e];exact h.pc
  · rw [h.sp];exact align.trans (by cases os <;> rfl)
  · rw [queryReturn e];exact h.link
  · rw [queryReturn e]
    exact (e.executable _ (offset_in g.code ret
      (show 0 < Quic.Expected.AppPending.Baseline.returnWidth os.profile by cases os <;> decide)
      |> (by simpa using ·))).2
  · rw [queryEntry e,pf]
    intro i hi
    exact (z.executable _ (pendingHit z (by cases os <;> exact hi))).2
  · rw [queryEntry e];exact h.image z
  · rw [h.key e,pf]
    exact g.pendingGeometry z.text (queryLocation a) _
  · rw [h.key e]
    exact (h.reads e).owned g e.fields z.owner _

end Quic.FramesOut.X86_64
