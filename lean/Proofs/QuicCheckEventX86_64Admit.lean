import Proofs.QuicCheckEventX86_64Passed

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem nestedImage (h : Kept c s) :
    CheckAddr.X86_64.memoryImage (c.d.a.entry-48) s.mem = CheckAddr.X86_64.byteImage := by
  have holds : Holds s.mem.read (c.d.a.entry-48) (Linked.addressImage os.profile) := by
    intro a ha
    rw [h (atByte (c.d.a.entry-48) a) (textKept c.d (r := c.d.a.callee os.profile) (by simp) _
      (member (r := c.d.a.callee os.profile) (i := a) (c.d.text _ (by simp)).1 ha))]
    exact c.loaded.callee a ha
  rw [show Linked.addressImage os.profile = CheckAddr.X86_64.byteImage by cases os <;> rfl] at holds
  apply List.ext_getElem
  · simp [CheckAddr.X86_64.memoryImage]
  intro k left right
  simp only [CheckAddr.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  erw [holds k right]

def admitted (w : Window c.d i j 9) (h : Passed c i j s) :
    CheckAddr.X86_64.Entry os w.child.nested s := by
  have z : os.profile.stack = 8 := by cases os <;> rfl
  have al : s.regs.rsp.toNat % 16 = 8 := by
    rw [h.sp,frameBase c.d]
    have := c.d.stack.1
    have := c.d.aligned.2.2.2
    omega
  have ret : s.mem.readSize .q s.regs.rsp = w.child.nested.actualCall+5 := by rw [h.link,w.call]
  have inStack (k : Nat) (hk : k < 8) : (c.d.a.stack os.profile).Contains (atByte s.regs.rsp k) := by
    rw [h.sp]
    exact frameStack os.profile (member (r := c.d.a.frame) (frameValid c.d) (i := k)
      (by change k < 16;omega))
  have inText (k : Nat) (hk : k < CheckAddr.X86_64.byteImage.length) :
      (c.d.a.callee os.profile).Contains (atByte w.child.nested.actualEntry k) := by
    rw [w.child.callee]
    exact member (r := c.d.a.callee os.profile) (c.d.text _ (by simp)).1 (i := k)
      (by rw [calleeWidth];exact hk)
  refine ⟨c.d.loan.readable,c.d.loan.exclusive,c.d.loan.executable,h.running,?_,
    h.pc.trans w.child.callee.symm,ret,?_,?_,?_,al,h.direction,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [w.child.callee];exact nestedImage h.kept
  · rw [h.link,show atByte c.d.a.entry j+5 = atByte c.d.a.entry (j+5) by
      simp [atByte,BitVec.ofNat_add,BitVec.add_assoc]]
    have b := w.room
    rw [codeWidth] at b
    exact canonicalCode c (by omega)
  · rw [h.data];exact w.aligned
  · rw [h.dest];exact c.d.aligned.2.2.1
  · rw [h.data];exact w.extent
  · rw [h.dest];exact c.d.output
  · rw [h.sp]
    change (c.d.a.sp-16).toNat + 8 ≤ 2^64
    have a : (c.d.a.sp-16).toNat + 16 ≤ 2^64 := frameValid c.d
    omega
  · rw [w.child.callee]
    have good := (c.d.text (c.d.a.callee os.profile) (by simp)).1
    cases os <;> exact good
  · rw [h.data];exact w.readable
  · rw [h.dest]
    intro a ha
    exact (c.d.writes _ (by simp) _ (member c.d.output (i := a) ha)).1
  · intro a ha
    exact (c.d.reads _ (by simp) _ (inStack a ha)).1
  · intro a ha
    exact (c.d.text _ (by simp)).2.2.2 _ (inText a ha)
  · rw [h.dest,h.data];exact w.dataApart
  · rw [h.dest]
    intro a b ha hb eq
    apply c.d.disjoint _ (by simp) _ (inStack a ha)
    exact Eq.mpr (congrArg c.d.a.result.Contains eq) (member c.d.output (i := b) hb)
  · rw [h.dest]
    intro a b ha hb eq
    apply (c.d.text _ (by simp)).2.1 _ (inText a ha)
    exact Eq.mpr (congrArg c.d.a.result.Contains eq) (member c.d.output (i := b) hb)
  · rw [h.dest];exact w.callerApart

end Quic.CheckEvent.X86_64
