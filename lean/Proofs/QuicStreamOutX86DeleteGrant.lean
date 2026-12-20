import Proofs.QuicStreamOutX86DeleteFacts

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


theorem RemoveImage.hit (z : RemoveImage a) (j : Nat) (hj : j < 73) :
    (removeCode os.profile a.b).Contains (a.b.child .remove + BitVec.ofNat 64 j) :=
  offset_in z.text.valid (by rw [removeExtent];exact includes (Nat.le_refl 73)) hj

theorem AtDelete.granted (h : AtDelete a m s) (e : Loaded l a) (z : RemoveImage a) :
    RangesRemove.X86_64.CallEntry (a.b.child .remove) s := by
  have g := e.geometry
  have cap : (RangesRemove.X86_64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have stack (i : Nat) (hi : i < 8) :
      ¬ a.b.state.Contains (s.regs.rsp + BitVec.ofNat 64 i) := by
    rw [h.sp]
    intro hit
    exact (List.pairwise_cons.mp g.apart).1 (a.b.stack os.profile) (by simp) _ hit
      (submem (Geometry.scratchStack _ _) (offset_in g.scratch (refStack e) hi))
  refine ⟨h.text z,h.live,h.pc,(z.executable _ (z.hit 21 (by decide))).2,
    (z.executable _ (z.hit 60 (by decide))).2,(z.executable _ (z.hit 67 (by decide))).2,
    ?_,?_,?_,?_,.inl cap⟩
  · rw [RangesRemove.X86_64.returnAddress,h.link]
    exact (e.executable _ (g.site (d := callOffset .remove+5) (by rw [size os];decide))).2
  · rw [h.list]
    exact fun j hj => (z.text.away (z.hit j hj)).1.symm
  · rw [h.list]
    exact fun i hi eq => stack i hi (eq.symm ▸ g.lossHit (Nat.le_refl _) (by omega))
  · unfold RangesRemove.X86_64.EndpointApart
    rw [h.list,cap]
    intro slot fit half part
    have range := (g.lossEndpoint slot half fit part).1
    refine ⟨?_,?_⟩
    · intro i hi j hj eq
      exact (z.text.away (z.hit j hj)).2 (eq ▸ offset_in g.lossSlotsValid range hi)
    · intro i hi j hj eq
      apply stack i hi
      rw [eq]
      exact submem g.lossBounds (offset_in g.lossSlotsValid range hj)

end Quic.StreamOut.X86_64
