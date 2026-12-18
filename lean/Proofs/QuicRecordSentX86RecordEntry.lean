import Proofs.QuicRecordSentX86RecordGrant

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


open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.RecordAt.Registered (callExtent)

theorem recordProtected (e : Loaded load a) :
    (Region.mk (a.b.locator os.profile) 8).Disjoint
      ⟨a.calls.record.actualCall, callExtent os.profile⟩ := by
  have h := recordInside e.located e.link e.incoming.1 e.geometry
  have d := e.geometry.resultText (show a.b.code os.profile ∈ a.b.images os.profile by
    simp [Buffers.images])
  exact fun _ o i => d _ o (submem h i)


theorem resultReturn (g : Geometry os.profile a.b) :
    (Region.mk (a.b.locator os.profile) 8).Disjoint ⟨a.b.childSP os.profile,8⟩ := by
  have l := g.locator.2.1
  have sp := g.child_nat
  have depth := g.fp_nat
  have floor := g.below
  have word : os.profile.stack = 8 := by cases os <;> rfl
  unfold writable at floor
  intro v o i
  unfold Region.Contains at o i
  dsimp only at o i
  omega

def recordEntry (e : Loaded load a) (h : RecordReady a s) :
    Quic.RecordAt.X86_64.LoadedEntry os a.calls.record s := by
  have g := e.geometry
  have f := h.held.frame
  have code := Framed.text e f
  have bound := recordBound (a := a) g
  have input := e.input.header g
  have idx := e.input.usedWord g
  have header := subvalid g.state input
  have index := subvalid g.state idx.hit
  have hit := recordInside e.located e.link e.incoming.1 g
  have fit := subvalid g.code hit
  have call := recordCall e.located e.link e.incoming.1
  have off : recordOff os.profile = 39 := by cases os <;> rfl
  have text : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    have eq : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [eq]
    exact code.wrapper
  have link : s.mem.readSize .q s.regs.rsp = a.calls.record.actualCall + 5 := by
    rw [h.sp,h.link,call,off,BitVec.add_assoc]
    rfl
  have member : a.b.code os.profile ∈ a.b.images os.profile := by simp [Buffers.images]
  have executable := fun i hi => e.executable _ ⟨_,member,offset_in g.code hit (d := i) hi⟩
  have eight : os.profile.stack = 8 := by cases os <;> rfl
  have stack := Geometry.inStack g.nested
  rw [eight] at stack
  have sp := subvalid g.stack stack
  refine ⟨a.readable,a.writable,a.executable,?_,?_,link,
    recordLinked e.located e.link e.incoming.1 text,fit,fun i hi => (executable i hi).1,?_⟩
  · rw [←e.located.record]
    refine ⟨h.held.live,code.record,h.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,bound,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,recordFields e h⟩
    · rw [link]
      exact (executable 5 (by cases os <;> decide)).2
    · rw [h.connection]
      exact e.input.connAligned g
    · rw [h.index]
      exact idx.aligned
    · rw [h.out]
      exact g.locator.2.2
    · rw [h.stack,g.child_aligned,eight]
    · exact (congrArg Prod.fst h.held.ambient).trans e.direction
    · rw [h.connection]
      exact header
    · rw [h.index]
      exact index
    · rw [h.out]
      exact g.resultValid
    · rw [h.stack]
      exact sp
    · rw [h.connection]
      exact fun _ hi => (e.readable _ (.inr (.inl (offset_in g.state input hi)))).1
    · rw [h.index]
      exact fun _ hi => (e.readable _ (.inr (.inl (offset_in g.state idx.hit hi)))).1
    · rw [h.out]
      exact fun _ hi => (e.writable _ (.inr (offset_in g.scratch g.locator.1 hi))).1
    · rw [h.stack]
      exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stack stack hi)))).1
    · have mem : Region.mk a.b.record Quic.RecordAt.X86_64.byteImage.length ∈ a.b.images os.profile := by
        rw [←recordRegion _ os]
        simp [Buffers.images]
      exact fun i hi => (e.executable _ ⟨_,mem,offset_in bound (a := a.b.record)
        (w := Quic.RecordAt.X86_64.byteImage.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi⟩).1
    · rw [h.connection,h.out]
      exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid header (g.resultState input) hj hi)
    · rw [h.index,h.out]
      exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid index (g.resultState idx.hit) hj hi)
    · rw [h.stack,h.out]
      exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid sp (resultReturn (a := a) g) hj hi)
    · rw [h.out]
      exact fun _ _ hi hj => Ne.symm (apartBytes g.resultValid bound (recordSeparation (a := a) g) hj hi)
  · rw [recordWords e h]
    exact appendPosition e.input.valid
  · rw [h.out]
    exact recordProtected e

end Quic.RecordSent.X86_64
