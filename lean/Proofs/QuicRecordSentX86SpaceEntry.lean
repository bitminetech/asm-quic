import Proofs.QuicRecordSentX86EnterSpace

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in)
open Quic.Space.Registered (LinkedCall)


theorem spaceWord (e : Loaded load a) (h : SpaceReady a s) :
    Quic.Space.X86_64.input s = BitVec.ofNat 64 a.x.space := by
  have input := e.geometry.requestWord (d := 16) (by decide) (by decide)
  have fit : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  change s.mem.readSize .q s.regs.rdi = _
  rw [h.input, read_word _ _ fit,spaceRead e h]

theorem spaceBase (e : Loaded load a) :
    (spaceLoad os a.calls.space).actualEntry = a.b.space := by
  cases os <;> exact e.located.space.symm

theorem spaceReturn (e : Loaded load a) :
    (spaceLoad os a.calls.space).actualCall + 5 = a.b.entry + 211 := by
  have eq : (spaceLoad os a.calls.space).actualCall = a.calls.space.actualCall := by cases os <;> rfl
  rw [eq,spaceCall e.located e.link e.incoming.1,BitVec.add_assoc]
  cases os <;> rfl

def spaceEntry (e : Loaded load a) (h : SpaceReady a s) :
    Quic.Space.X86_64.Entry (spaceOS os) (spaceLoad os a.calls.space) s := by
  have g := e.geometry
  have f := h.held.frame
  have code := Framed.text e f
  have window := g.spaceWindow (w := 22) (by decide)
  have input := g.requestWord (d := 16) (by decide) (by decide)
  have hit := spaceInside e.located e.link e.incoming.1 g
  have member : a.b.code os.profile ∈ a.b.images os.profile := by simp [Buffers.images]
  have ix := validSpace e.input.valid
  rw [← spaceWord e h] at ix

  have ret : s.mem.readSize .q s.regs.rsp = (spaceLoad os a.calls.space).actualCall + 5 := by
    rw [spaceReturn e,h.sp,h.link]
  have text : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact code.wrapper
  have exec := fun i hi => e.executable _ ⟨_,member,offset_in g.code hit (d := i) hi⟩
  have edge := spaceLinked e.located e.link e.incoming.1 g text
    (exec := fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) (fun i hi => (exec i hi).1)
  have sp : s.regs.rsp = a.b.childSP os.profile := by rw [h.sp]; cases os <;> rfl
  have eight : os.profile.stack = 8 := by cases os <;> rfl
  have stack := Geometry.inStack g.nested
  rw [eight] at stack
  have stk := subvalid g.stack stack
  refine ⟨a.readable,a.writable,a.executable,h.held.live,?_,h.pc.trans (spaceBase e).symm,
    ix,ret,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [spaceBase e]; cases os <;> exact code.space
  · rw [ret,show (spaceLoad os a.calls.space).actualCall = a.calls.space.actualCall by cases os <;> rfl]
    exact (exec 5 (by cases os <;> decide +kernel)).2
  · rw [h.input]; exact input.aligned
  · rw [h.output]; exact g.locator.2.2
  · rw [sp,g.child_aligned,eight]
  · exact (congrArg Prod.fst h.held.ambient).trans e.direction
  · rw [h.input]; exact subvalid g.event input.hit
  · rw [h.output]; exact g.resultValid
  · rw [sp]; exact stk
  · rw [spaceBase e]; exact window.1
  · rw [h.input]
    exact fun _ hi => (e.readable _ (.inl (offset_in g.event input.hit hi))).1
  · rw [h.output]
    exact fun _ hi => (e.writable _ (.inr (offset_in g.scratch g.locator.1 hi))).1
  · rw [sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack stack hi)))).1
  · rw [spaceBase e]
    have mem : a.b.spaceCode ∈ a.b.images os.profile := by simp [Buffers.images]
    exact fun _ hi => (e.executable _ ⟨_,mem,offset_in (g.executable mem) (a := a.b.space)
      (w := 64) ⟨Nat.le_refl _,Nat.le_refl _⟩ (Nat.lt_trans hi (by decide))⟩).1
  · rw [h.input,h.output]; exact g.locatorRequest
  · rw [sp,h.output]
    exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid stk (resultReturn (a := a) g) hj hi)
  · rw [spaceBase e,h.output]
    exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid window.1 window.2 hj hi)
  · rw [h.output]; cases os <;> exact edge

end Quic.RecordSent.X86_64
