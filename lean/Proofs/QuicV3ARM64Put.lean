import Proofs.QuicV3ARM64More

namespace Quic.V3.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

def stored (c : Call os) (s : State) (j : Nat) (v : Address) :=
  (s.setMem (s.mem.write64 (c.d.a.slot j) v)).advancePC

theorem putField (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.pc = atByte c.d.a.entry 84) (out : reg s 2 = c.d.a.slot vs.length)
    {v : Address} (src : reg s 6 = v) :
    let t := stored c s vs.length v
    Route c s [putWord c.d.a 84 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.pc = atByte c.d.a.entry 88 := by
  have ok : CanWrite c.d.a (c.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  have kept := h.kept.trans (MemoryFrame.word s.mem (c.d.a.slot vs.length) v (slotCells c.d lt))
  refine ⟨tick (i := 21) (op := .str .X64 (.gpr 6) (.Offset (.gpr 2) 0))
    (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_,
    ⟨kept,publish (c := c) (s := s) h.written lt v,h.running,h.sp,h.vec,h.saved⟩,?_⟩
  · change (s.pc,none,some (reg s 2+0,8)) = _
    rw [pc,out];simp [putWord]
  · have b : s.readReg64 (.gpr 2)+0 = c.d.a.slot vs.length := by
      simp;exact out
    rw [wordStore _ _ _ _ _ (by rw [b];exact (h.kept.writeable _ _).trans (c.write _ _ ok)),b]
    change (s.setMem (s.mem.write64 _ (reg s 6))).advancePC = _
    rw [src];rfl
  · intro x n eq
    change some (c.d.a.slot vs.length,8) = some (x,n) at eq
    cases eq;exact ok
  · change s.pc+4 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem putCursor (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.pc = atByte c.d.a.entry 100) (out : reg s 2 = c.d.a.slot vs.length)
    {v : Address} (src : reg s 9 = v) :
    let t := stored c s vs.length v
    Route c s [putWord c.d.a 100 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.pc = atByte c.d.a.entry 104 := by
  have ok : CanWrite c.d.a (c.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  have kept := h.kept.trans (MemoryFrame.word s.mem (c.d.a.slot vs.length) v (slotCells c.d lt))
  refine ⟨tick (i := 25) (op := .str .X64 (.gpr 9) (.Offset (.gpr 2) 0))
    (by decide) pc h.running h.kept rfl ?_ ?_ (fun _ _ bad => by cases bad) ?_,
    ⟨kept,publish (c := c) (s := s) h.written lt v,h.running,h.sp,h.vec,h.saved⟩,?_⟩
  · change (s.pc,none,some (reg s 2+0,8)) = _
    rw [pc,out];simp [putWord]
  · have b : s.readReg64 (.gpr 2)+0 = c.d.a.slot vs.length := by
      simp;exact out
    rw [wordStore _ _ _ _ _ (by rw [b];exact (h.kept.writeable _ _).trans (c.write _ _ ok)),b]
    change (s.setMem (s.mem.write64 _ (reg s 9))).advancePC = _
    rw [src];rfl
  · intro x n eq
    change some (c.d.a.slot vs.length,8) = some (x,n) at eq
    cases eq;exact ok
  · change s.pc+4 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem finish (h : Ready c s vs 0 i) :
    ∃ t, Route c s (blocks c.d.a).finish t ∧ ReturnedWith (model os) c t 0 ∧
      Published c.d.a (t.mem.read64) (vs ++ [num i]) := by
  have len : vs.length = 3 := h.len
  obtain ⟨path,l,pc⟩ := putCursor h.toLive (by omega) h.pc h.output h.pos
  obtain ⟨t,last,out,values⟩ := success l pc
  have step := path.append last
  rw [len] at step
  exact ⟨t,step,out,values⟩

end Quic.V3.ARM64
