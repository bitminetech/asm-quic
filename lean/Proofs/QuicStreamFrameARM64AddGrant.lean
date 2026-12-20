import Expected.QuicStreamFrameARM64AddCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64AddLive

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

theorem addExtent (os : OS) (b : Buffers) :
    addCode os.profile b = ⟨b.child .append,44⟩ := by cases os <;> rfl

theorem AddImage.protected (z : AddImage a) {v : Address}
    (code : (addCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  rintro (hit|hit|hit|hit)
  · exact z.text.packet v hit code
  · exact z.text.wire v hit code
  · exact z.text.counts v hit code
  · exact z.text.stack v (submem (Geometry.scratchStack _ _) hit) code

theorem AtAdd.text (h : AtAdd a fit s) (z : AddImage a) :
    AddRef.ARM64.HasImage (a.b.child .append) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.protected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 11 := i.isLt
  exact offset_in z.text.valid (by rw [addExtent];exact includes (Nat.le_refl 44))
    (d := 4*i.val+j) (by omega)

theorem AtAdd.countWord (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.ARM64.used s = a.b.q.gate.referenceCount.toBitVec := by
  unfold AddRef.ARM64.used
  rw [show AddRef.ARM64.packet s = a.b.packet from h.first]
  exact h.usedWord e

theorem AtAdd.location (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.ARM64.targetSlot s = recordSlot a.b := by
  rw [AddRef.ARM64.targetSlot,h.countWord e,
    show AddRef.ARM64.packet s = a.b.packet from h.first,← recordLocation]
  ac_rfl

theorem AtAdd.value (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.ARM64.frameRef s = refValue a.b.q fit := by
  have g := e.geometry
  have lo : AddRef.ARM64.lo s = (refValue a.b.q fit).header := by
    rw [AddRef.ARM64.lo,show AddRef.ARM64.input s = localPtr os.profile a.b 64 from h.second,
      Quic.TPWrite.ARM64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact h.pair.header
  have hi : AddRef.ARM64.hi s = (refValue a.b.q fit).offsetLength := by
    rw [AddRef.ARM64.hi,show AddRef.ARM64.input s = localPtr os.profile a.b 64 from h.second,
      show localPtr os.profile a.b 64+8 = localPtr os.profile a.b 72 from localPlus _ _ 64 8,
      Quic.TPWrite.ARM64.read_word _ _ (g.localValid (by decide) (by decide))]
    exact h.pair.packed
  rw [AddRef.ARM64.frameRef,lo,hi]
  exact recoverWords _

theorem AtAdd.granted (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) :
    AddRef.ARM64.Entry (a.b.child .append) s := by
  have g := e.geometry
  have packet : AddRef.ARM64.packet s = a.b.packet := h.first
  have input : AddRef.ARM64.input s = localPtr os.profile a.b 64 := h.second
  have gate := h.stage.ready.wire.reach.1
  have code := z.text.valid
  have apart := z.text.packet
  rw [addExtent] at code apart
  refine ⟨h.text z,h.pc,h.live,?_,?_, ?_,?_,code,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e];exact admitted_slot gate
  · constructor <;> first | apply h.frame.read e | apply h.frame.write e
    · rw [packet];exact .inr (.inr (.inr (.inl g.usedRange)))
    · rw [input];exact .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))
    · rw [input,show localPtr os.profile a.b 64+8 = localPtr os.profile a.b 72 from localPlus _ _ 64 8]
      exact .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))
    · rw [h.location e];exact .inl (g.slotLow gate)
    · rw [h.location e];exact .inl (g.slotHigh gate)
    · rw [packet];exact .inl g.usedRange
  · rw [packet];exact g.record
  · rw [input];exact subvalid g.scratch g.inputArea
  · rw [packet];exact g.aligned _ (by simp)
  · rw [input];exact g.localAlign (by decide) (by decide)
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [packet,input];exact fun v hv hs => g.recordStack v hv (submem g.inputArea hs)
  · rw [packet];exact apart

end Quic.StreamFrame.ARM64
