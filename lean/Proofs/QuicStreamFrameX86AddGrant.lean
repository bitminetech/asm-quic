import Expected.QuicStreamFrameX86AddCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86AddLive

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

theorem addExtent (os : OS) (b : Buffers) :
    addCode os.profile b = ⟨b.child .append,41⟩ := by cases os <;> rfl

theorem AddImage.protected (z : AddImage a) {v : Address}
    (code : (addCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  rintro (hit|hit|hit|hit)
  · exact z.text.packet v hit code
  · exact z.text.wire v hit code
  · exact z.text.counts v hit code
  · exact z.text.stack v (submem (Geometry.scratchStack _ _) hit) code

theorem AddImage.target (z : AddImage a) : canonical (a.b.child .append) = true := by
  apply (z.executable _ _).2
  rw [addExtent]
  simp [Region.Contains]

theorem AtAdd.text (h : AtAdd a fit s) (z : AddImage a) :
    AddRef.X86_64.memoryImage (a.b.child .append) s.mem = AddRef.X86_64.byteImage := by
  rw [← z.image]
  apply List.map_congr_left
  intro i hi
  have off : i < 41 := List.mem_range.mp hi
  have hit : (addCode os.profile a.b).Contains (a.b.child .append + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [addExtent];exact includes (Nat.le_refl 41)) off
  exact congrArg UInt8.ofBitVec (h.frame _ (z.protected hit))

theorem addStack (e : Loaded l a) :
    inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  simp only [inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
  have := g.below
  have := g.fp_nat
  unfold writable depth at *
  omega

theorem AtAdd.countWord (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.X86_64.used s = a.b.q.gate.referenceCount.toBitVec := by
  unfold AddRef.X86_64.used
  rw [show AddRef.X86_64.packet s = a.b.packet from h.first]
  exact h.usedWord e

theorem AtAdd.location (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.X86_64.targetSlot s = recordSlot a.b := by
  rw [AddRef.X86_64.targetSlot,h.countWord e,
    show AddRef.X86_64.packet s = a.b.packet from h.first,← recordLocation]

theorem AtAdd.value (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.X86_64.frameRef s = refValue a.b.q fit := by
  have g := e.geometry
  have lo : AddRef.X86_64.lo s = (refValue a.b.q fit).header := by
    rw [AddRef.X86_64.lo,show AddRef.X86_64.input s = localPtr os.profile a.b 64 from h.second,
      Quic.TPWrite.X86_64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact h.pair.header
  have hi : AddRef.X86_64.hi s = (refValue a.b.q fit).offsetLength := by
    rw [AddRef.X86_64.hi,show AddRef.X86_64.input s = localPtr os.profile a.b 64 from h.second,
      show localPtr os.profile a.b 64+8 = localPtr os.profile a.b 72 from localPlus _ _ 64 8,
      Quic.TPWrite.X86_64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact h.pair.packed
  rw [AddRef.X86_64.frameRef,lo,hi]
  exact recoverWords _

theorem AtAdd.granted (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) :
    AddRef.X86_64.Entry (a.b.child .append) s := by
  have g := e.geometry
  have packet : AddRef.X86_64.packet s = a.b.packet := h.first
  have input : AddRef.X86_64.input s = localPtr os.profile a.b 64 := h.second
  have gate := h.stage.ready.wire.reach.1
  have code := z.text.valid
  have apart := z.text.packet
  rw [addExtent] at code apart
  have hit := addStack e
  refine ⟨h.text z,h.pc,h.live,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e];exact admitted_slot gate
  · rw [packet];exact g.record
  · rw [input];exact subvalid g.scratch g.inputArea
  · rw [packet];exact g.aligned _ (by simp)
  · rw [input];exact g.localAlign (by decide) (by decide)
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [h.sp];exact subvalid g.scratch hit
  · rw [packet,h.sp];exact fun v hv hs => g.recordStack v hv (submem hit hs)
  · rw [h.link]
    apply (e.executable _ _).2
    exact offset_in g.code (includes (Nat.le_refl _)) (d := 458) (by change 458 < (a.b.code os.profile).size;rw [size os];decide)
  · rw [packet,input];exact fun v hv hs => g.recordStack v hv (submem g.inputArea hs)
  · rw [packet];exact apart

end Quic.StreamFrame.X86_64
