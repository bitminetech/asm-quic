import Proofs.QuicStreamOutARM64DeleteFacts

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


theorem RemoveImage.hit (z : RemoveImage a) (j : Nat) (hj : j < 84) :
    (removeCode os.profile a.b).Contains (a.b.child .remove + BitVec.ofNat 64 j) :=
  offset_in z.text.valid (by rw [removeExtent];exact includes (Nat.le_refl 84)) hj

theorem AtDelete.granted (h : AtDelete a m s) (e : Loaded l a) (z : RemoveImage a) :
    RangesRemove.ARM64.CallEntry (a.b.child .remove) s := by
  have g := e.geometry
  have cap : (RangesRemove.ARM64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have ptr : s.readReg64 (.gpr 0) = listBase a.b := h.list
  have arg : s.readReg64 (.gpr 1) = cell os.profile a.b 0 := h.arg
  have upper : cell os.profile a.b 0+8 = cell os.profile a.b 8 := by unfold cell;rw [BitVec.add_assoc];rfl
  refine ⟨h.text z,h.live,h.pc,h.frame.read e _ _ ?_,h.frame.read e _ _ ?_,
    h.frame.read e _ _ ?_,h.frame.write e _ _ ?_,?_,?_,.inl cap⟩
  · rw [ptr];exact .inl g.countInside
  · rw [arg];exact h.bank.cellRead g (w := 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [arg,upper];exact h.bank.cellRead g (w := 4) List.mem_cons_self
  · rw [ptr];exact Geometry.countWrite _ _
  · rw [ptr]
    exact fun j hj => (z.text.away (z.hit j hj)).1.symm
  · rw [ptr,cap]
    intro slot fit half part
    have range := (g.lossEndpoint slot half fit part).1
    refine ⟨h.frame.read e _ _ (.inl (subinside g.lossBounds range)),
      h.frame.write e _ _ (lossWrite _ range),?_⟩
    intro i hi j hj eq
    exact (z.text.away (z.hit j hj)).2 (eq ▸ offset_in g.lossSlotsValid range hi)

end Quic.StreamOut.ARM64
