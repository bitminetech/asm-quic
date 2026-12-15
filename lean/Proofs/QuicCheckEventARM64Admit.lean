import Proofs.QuicCheckEventARM64Passed

namespace Quic.CheckEvent.ARM64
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

variable {i j : Nat}

theorem nestedImage (h : Kept c s) : CheckAddr.ARM64.HasImage (c.d.a.entry-48) s.mem := by
  intro k
  obtain ⟨a,b,y⟩ := c.nestedCode k
  refine ⟨a,(h.executable _ _).trans b,?_⟩
  rw [← y,h.read32]
  intro u hu
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have limit : k.val < 10 := k.isLt
  exact textKept c.d (r := c.d.a.callee os.profile) (by simp) _
    (member (r := c.d.a.callee os.profile) (c.d.text _ (by simp)).1 (i := 4*k.val+u)
      (by rw [calleeWidth];omega))

theorem admitted (w : Window c.d i j 8) (h : Passed c i j s) :
    CheckAddr.ARM64.Entry os w.child.nested s := by
  have al : s.sp.toNat % 16 = 0 := by
    rw [h.sp,frameBase c.d]
    have := c.d.stack.1
    have := alignedSP c
    omega
  refine ⟨?_,h.running,h.pc.trans w.child.callee.symm,?_,?_,?_,al,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [w.child.callee];exact nestedImage h.kept
  · rw [h.link,w.call]
  · rw [h.data];exact w.aligned
  · rw [h.dest];exact c.d.aligned.2.2.1
  · rw [h.data];exact w.extent
  · rw [h.dest];exact c.d.output
  · rw [w.child.callee]
    have good := (c.d.text (c.d.a.callee os.profile) (by simp)).1
    cases os <;> exact good
  · rw [h.data];exact h.kept.readable _ _ (c.read _ _ w.family)
  · rw [h.data];exact h.kept.readable _ _ (c.read _ _ w.port)
  · rw [h.dest,h.kept.writeable];exact c.write _ _ (.inl ⟨rfl,rfl⟩)
  · rw [h.dest,h.data];exact w.dataApart
  · rw [w.child.callee,h.dest]
    intro a b ha hb eq
    have bound : a < 40 := ha
    have inText := member (r := c.d.a.callee os.profile) (c.d.text _ (by simp)).1 (i := a)
      (by rw [calleeWidth];exact bound)
    apply (c.d.text _ (by simp)).2.1 _ inText
    exact Eq.mpr (congrArg c.d.a.result.Contains eq) (member c.d.output (i := b) hb)
  · rw [h.dest];exact w.callerApart

end Quic.CheckEvent.ARM64
