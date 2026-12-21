import Proofs.QuicFrameAckX86SpaceCode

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

theorem returnHit (e : Loaded l a) :
    inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  simp only [inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
  have := g.below
  have := g.fp_nat
  unfold writable depth at *
  rw [st] at *
  omega

theorem AtSpace.stackSeparate (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j := by
  rw [h.sp,h.out]
  intro i j hi hj eq
  have g := e.geometry
  have bound := g.below
  have fs := g.fp_nat
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have num : (childSP os.profile a.b).toNat + 8 ≤ 2^64 :=
    subvalid g.scratch (returnHit e)
  have out : (spaceOut os.profile a.b).toNat =
      (a.b.fp os.profile).toNat + (spaceInOffset os.profile+8) :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid (w := 8)
      (by change spaceInOffset os.profile + 8 + 8 ≤ frame os.profile;cases os <;> decide) (by decide)
  have small : (spaceOut os.profile a.b).toNat+8 ≤ 2^64 := subvalid g.scratch g.spaceOutHit
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  rw [← BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_add,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq
  omega

theorem AtSpace.entry (h : AtSpace a m slots temps k s) (e : Loaded l a) (z : SpaceImage a) :
    Nonempty (Space.X86_64.Entry (spaceOS os)
      (spaceLoad (a.calls (k.call.index os.profile))) s) := by
  have g := e.geometry
  have inp := g.spaceInHit
  have out := g.spaceOutHit
  have src := subinside (Geometry.scratchStack _ _) inp
  have rd : reads os.profile a.b (spaceIn os.profile a.b) 8 := .inr (.inr (.inr (.inr src)))
  have al : os.profile.stack = 8 := by cases os <;> rfl
  have align := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at align
  have valid : Space.Registered.validIndex k.value := by
    unfold Space.Registered.validIndex
    cases k <;> decide
  refine ⟨⟨a.readable,a.writable,a.executable,h.live,?_,?_,?_,?_,?_,?_,?_,?_,h.direction,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,h.stackSeparate e,?_,h.site e⟩⟩
  · rw [space_entry,spaceTarget k e,show (spaceOS os).profile = os.profile by cases os <;> rfl]
    exact h.child z
  · rw [space_entry,spaceTarget k e]
    exact h.pcEq
  · rw [h.index e];exact valid
  · rw [space_link,← resume_eq e];exact h.link
  · rw [h.link]
    apply (e.executable _ _).2
    apply g.site
    rw [size os]
    cases k <;> decide
  · rw [h.arg]
    exact g.cellAlign (d := spaceInOffset os.profile) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.out]
    exact g.cellAlign (d := spaceInOffset os.profile+8) (by cases os <;> decide) (by cases os <;> decide)
  · rw [h.sp];exact align.trans al
  · rw [h.arg];exact subvalid g.scratch inp
  · rw [h.out];exact subvalid g.scratch out
  · rw [h.sp];exact subvalid g.scratch (returnHit e)
  · rw [space_entry,spaceTarget k e];exact z.valid
  · rw [h.arg]
    exact fun _ hi => (e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack src hi)))))).1
  · rw [h.out]
    exact fun _ hi => (e.writable _ (.inr (.inr (.inr (offset_in g.scratch out hi))))).1
  · rw [h.sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (.inr (.inr
      (offset_in g.stack (subinside (Geometry.scratchStack _ _) (returnHit e)) hi)))))).1
  · rw [space_entry,spaceTarget k e]
    exact fun _ hi => (z.executable _ (offset_in z.valid
      (show inside (spaceText a.b) (a.b.child .space) 22 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)).1
  · rw [h.out,h.arg];exact g.spaceSeparate
  · rw [space_entry,spaceTarget k e,h.out]
    intro i j hi hj eq
    have hit := offset_in z.valid
      (show inside (spaceText a.b) (a.b.child .space) 22 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    rw [eq] at hit
    exact (z.fixed _ hit) _ (by simp) (offset_in g.scratch out hj)

end Quic.FrameAck.X86_64
