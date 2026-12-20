import Proofs.QuicFramesOutARM64Frame
import Proofs.QuicFramesOutARM64Start
import Proofs.QuicFramesOutRoute

namespace Quic.FramesOut.ARM64

open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (written)

variable {os : OS} {l : Load os.profile} {a : Invocation os}

theorem beginFrame (e : Loaded l a) (c : Children Arm64.State) :
    let s := a.initial
    let t := opa9b87bfd s
    let fp := a.b.fp os.profile + 96
    Route engine os.profile a.b c [.step (firstEvent a.b)] s t ∧
    Framed a t ∧ t.sp = fp ∧ t.pc = a.b.entry + 4 ∧
    bytes t.mem = written (written (bytes s.mem) fp (reg s 29)) (fp+8) (reg s 30) := by
  have f := Framed.start a
  have fs : frame os.profile = 224 := by cases os <;> rfl
  have al : a.initial.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [e.stack,e.geometry.stackAlign]; cases os <;> rfl
  let fp := a.b.fp os.profile + 96
  have add : a.initial.sp - 128 = fp := by rw [e.stack]; unfold fp; rw [Buffers.fp,fs]; bv_omega
  have lo : writes os.profile a.b fp 8 := by
    have h := e.geometry.frameWord (off := 96) (w := 8) (by rw [fs]; decide) (by decide)
    exact .inr (.inr (.inr (.inr (by simpa [fp] using h))))
  have hi : writes os.profile a.b (fp + 8) 8 :=
    by
      have offset : fp + 8 = a.b.fp os.profile + BitVec.ofNat 64 104 := by unfold fp; bv_omega
      rw [offset]
      exact .inr (.inr (.inr (.inr (e.geometry.frameWord (off := 104) (by rw [fs]; decide) (by decide)))))
  obtain ⟨path,ok,sp,pc⟩ := first e.geometry (size os _) fs (Framed.text e f).wrapper
    e.live e.pc e.stack al (f.write e _ _ (by rw [add]; exact lo))
    (f.write e _ _ (by rw [add]; exact hi))
  let mid := {a.initial with mem := a.initial.mem.write64 fp (reg a.initial 29)}
  obtain ⟨f1,m1⟩ := store_at e f (t := mid) (w := reg a.initial 29) lo rfl
  obtain ⟨f2,m2⟩ := store_at e f1 (t := opa9b87bfd a.initial) (w := reg a.initial 30) hi
    (by simp only [mid,opa9b87bfd,add])
  rw [m1] at m2
  exact ⟨.block path (Scoped.cons ok Scoped.empty),f2,sp,pc,m2⟩

end Quic.FramesOut.ARM64
