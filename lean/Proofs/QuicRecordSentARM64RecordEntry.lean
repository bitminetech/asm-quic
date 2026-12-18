import Proofs.QuicRecordSentARM64RecordGrant

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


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


theorem recordEntry (e : Loaded load a) (h : RecordReady a s) :
    Quic.RecordAt.ARM64.LoadedEntry os a.calls.record s := by
  have g := e.geometry
  have f := h.held.frame
  have code := Framed.text e f
  have bound := recordBound (a := a) g
  have input := e.input.header g
  have idx := e.input.usedWord g
  have header := subvalid g.state input
  have index := subvalid g.state idx.hit
  have eight : callExtent os.profile = 8 := by cases os <;> rfl
  have hit := recordInside e.located e.link e.incoming.1 g
  have dis := recordProtected e
  rw [eight] at hit dis
  have fit := subvalid g.code hit
  have call := recordCall e.located e.link e.incoming.1
  have off : recordOff os.profile = 48 := by cases os <;> rfl
  have exec (v : Address) (ok : inside ⟨a.calls.record.actualCall,8⟩ v 4) :
      s.mem.canExec v 4 = true :=
    (MemoryFrame.executable f v 4).trans (e.executable _ (by simp [Buffers.images] :
      a.b.code os.profile ∈ a.b.images os.profile) _ _ (subinside hit ok))
  refine ⟨?_,?_,?_,recordLinked e.located e.link e.incoming.1 code.linked,fit,
    exec _ ⟨Nat.le_refl _,by dsimp; omega⟩,exec _ (inside_offset fit (d := 4) (by change 4+4 ≤ 8; decide) (by decide)),?_⟩
  · rw [←e.located.record]
    refine ⟨code.record,h.held.live,h.pc,?_,?_,?_,?_,?_,?_,?_,bound,?_,?_,?_,?_,?_,?_,?_,?_,
      recordFields e h⟩
    · rw [show s.readReg64 (.gpr 0) = _ from h.connection]
      exact e.input.connAligned g
    · rw [show s.readReg64 (.gpr 1) = _ from h.index]
      exact idx.aligned
    · rw [show s.readReg64 (.gpr 2) = _ from h.out]
      exact g.locator.2.2
    · rw [h.stack,g.child_aligned]
      cases os <;> rfl
    · rw [show s.readReg64 (.gpr 0) = _ from h.connection]
      exact header
    · rw [show s.readReg64 (.gpr 1) = _ from h.index]
      exact index
    · rw [show s.readReg64 (.gpr 2) = _ from h.out]
      exact g.resultValid
    · rw [show s.readReg64 (.gpr 0) = _ from h.connection]
      exact Framed.read e f _ _ (.inr (.inl (e.input.connField g (d := 2208) (by decide) (by decide)).hit))
    · rw [show s.readReg64 (.gpr 1) = _ from h.index]
      exact Framed.read e f _ _ (.inr (.inl idx.hit))
    · rw [show s.readReg64 (.gpr 0) = _ from h.connection]
      exact Framed.read e f _ _ (.inr (.inl (e.input.connField g (d := 2192) (by decide) (by decide)).hit))
    · rw [show s.readReg64 (.gpr 0) = _ from h.connection]
      exact Framed.read e f _ _ (.inr (.inl (e.input.connField g (d := 2200) (by decide) (by decide)).hit))
    · rw [show s.readReg64 (.gpr 2) = _ from h.out]
      exact Framed.write e f _ _ (.inr g.locator.1)
    · rw [show s.readReg64 (.gpr 2) = _ from h.out,show s.readReg64 (.gpr 0) = _ from h.connection]
      exact fun _ hi _ hj => apartBytes g.resultValid header (g.resultState input) hi hj
    · rw [show s.readReg64 (.gpr 2) = _ from h.out,show s.readReg64 (.gpr 1) = _ from h.index]
      exact fun _ hi _ hj => apartBytes g.resultValid index (g.resultState idx.hit) hi hj
    · rw [show s.readReg64 (.gpr 2) = _ from h.out]
      exact fun _ hi _ hj => apartBytes g.resultValid bound (recordSeparation (a := a) g) hi hj
  · rw [recordWords e h]
    exact appendPosition e.input.valid
  · rw [call,off,BitVec.add_assoc]
    exact h.link
  · rw [show s.readReg64 (.gpr 2) = _ from h.out]
    exact dis

end Quic.RecordSent.ARM64
