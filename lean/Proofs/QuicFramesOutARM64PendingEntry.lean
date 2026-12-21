import Proofs.QuicFramesOutARM64AtPending

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

theorem AtPending.image (h : AtPending a s) (z : PendingImage a) :
    Quic.Expected.AppPending.ARM64.HasImage (a.b.child .pending) s.mem := by
  intro i
  obtain ⟨aligned,exec,seen⟩ := z.child i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,?_⟩
  rw [← seen,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  unfold Quic.Expected.AppPending.ARM64.site
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 72 := i.isLt
  have extent : Quic.Expected.AppPending.Baseline.imageExtent os.profile = 288 := by
    cases os <;> rfl
  exact (z.text.fixed _ (offset_in z.text.valid
    (show inside (pendingText os.profile a.b) (a.b.child .pending) 288 from
      ⟨Nat.le_refl _,by rw [pendingText,extent];exact Nat.le_refl _⟩)
    (show 4*i.val+j < 288 by omega))).notWritable

theorem AtPending.entry (h : AtPending a s) (e : Loaded l a) (z : PendingImage a) :
    Quic.Expected.AppPending.ARM64.Entry (pendingOS os) (queryLoad a)
      (pendingArgs os.profile a.b) (a.b.slots.map pendingIndex) s := by
  have g := e.geometry
  have ret := g.pendingReturn (queryLocation a)
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have pf : (pendingOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨?_,?_,h.live,⟨h.state,h.offset,h.selector,h.out⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have link := pendingLink e.link
    cases os <;> exact link
  · rw [queryEntry e];exact h.pc
  · rw [h.sp];exact align.trans (by cases os <;> rfl)
  · rw [queryReturn e];exact h.link
  · rw [queryReturn e]
    have size : Quic.Expected.AppPending.Baseline.returnWidth os.profile = 4 := by cases os <;> rfl
    rw [size] at ret
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ ret)
  · rw [queryEntry e];exact h.image z
  · rw [h.key e,pf]
    exact g.pendingGeometry z.text (queryLocation a) _
  · rw [h.key e]
    exact (h.reads e).owned g e.fields z.owner _
  · rw [h.key e,pf]
    exact fun v hit => h.frame.read e _ _ (g.pendingRead v hit)
  · exact h.frame.write e _ _ (.inr (.inr (.inr (.inr (g.sharedWord (i := 16) (by decide))))))

end Quic.FramesOut.ARM64
