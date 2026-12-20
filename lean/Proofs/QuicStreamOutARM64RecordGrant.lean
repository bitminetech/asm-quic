import Proofs.QuicStreamOutRecordData
import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutARM64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64RecordLive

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

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.ARM64.used s = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  rw [StreamRef.ARM64.used,show StreamRef.ARM64.packet s = a.b.packet from h.packet]
  exact (Quic.TPWrite.ARM64.read_word _ _ valid).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.ARM64.targetSlot s = refAddress a.b count := by
  rw [StreamRef.ARM64.targetSlot,h.countWord e data,show StreamRef.ARM64.packet s = a.b.packet from h.packet]
  rw [← recordLocation]
  ac_rfl

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.ARM64.frameRef s =
      StreamRef.reference c.kind a.b.q.generation.toBitVec (a.b.q.slot.toBitVec.setWidth 64) := by
  have g := e.geometry
  have kind : StreamRef.ARM64.kind s = c.kind := by
    rw [StreamRef.ARM64.kind,show StreamRef.ARM64.kindPtr s = refKind os.profile a.b from h.kind]
    exact (Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack g.kindArea)).trans h.inputs.1
  have slot : StreamRef.ARM64.slot s = a.b.q.slot.toBitVec.setWidth 64 := by
    rw [StreamRef.ARM64.slot,show StreamRef.ARM64.slotPtr s = refSlot os.profile a.b from h.slot]
    exact (Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack g.slotArea)).trans h.inputs.2
  have gen : StreamRef.ARM64.generation s = a.b.q.generation.toBitVec := by
    have low := (data.live g h.bank).low
    have valid := subvalid g.state g.generation
    rw [StreamRef.ARM64.generation,show StreamRef.ARM64.generationPtr s = a.b.stream from h.generation]
    apply BitVec.eq_of_toNat_eq
    exact (Quic.HeapAlloc.ARM64.le32 s.mem a.b.stream valid).symm.trans low
  rw [StreamRef.ARM64.frameRef,kind,gen,slot]

theorem refExtent (os : OS) (b : Buffers) :
    refCode os.profile b = ⟨b.child .record,56⟩ := by cases os <;> rfl

theorem RecordImage.protected (z : RecordImage a) {v : Address}
    (code : (refCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem AtRecord.text (h : AtRecord a m c s) (z : RecordImage a) :
    StreamRef.ARM64.HasImage (a.b.child .record) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.protected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 14 := i.isLt
  exact offset_in z.text.valid (by rw [refExtent];exact includes (Nat.le_refl 56))
    (d := 4*i.val+j) (by omega)

theorem AtRecord.granted (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) : StreamRef.ARM64.Entry (a.b.child .record) s := by
  have g := e.geometry
  have packet : StreamRef.ARM64.packet s = a.b.packet := h.packet
  have kind : StreamRef.ARM64.kindPtr s = refKind os.profile a.b := h.kind
  have generation : StreamRef.ARM64.generationPtr s = a.b.stream := h.generation
  have slot : StreamRef.ARM64.slotPtr s = refSlot os.profile a.b := h.slot
  have code := z.text.valid
  have apart := z.text.packet
  rw [refExtent] at code apart
  refine ⟨h.text z,h.pc,h.live,?_,?_,?_,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e data];exact data.space
  · constructor <;> first | apply h.frame.read e | apply h.frame.write e
    · rw [packet];exact .inr (.inr (.inl g.usedRange))
    · rw [kind];exact .inr (.inr (.inr (subinside g.kindArea (includes (by decide)))))
    · rw [generation];exact .inl (subinside g.generation (includes (by decide)))
    · rw [slot];exact .inr (.inr (.inr (subinside g.slotArea (includes (by decide)))))
    · rw [h.location e data];exact .inr (.inl (g.slotLow data.space))
    · rw [h.location e data];exact .inr (.inl (g.slotHigh data.space))
    · rw [packet];exact .inr (.inl g.usedRange)
  · rw [packet];exact g.record
  · rw [kind];exact subvalid g.stack g.kindArea
  · rw [generation];exact subvalid g.state g.generation
  · rw [slot];exact subvalid g.stack g.slotArea
  · rw [packet];exact g.aligned _ (by simp)
  · rw [kind];exact g.kindAlign
  · rw [generation];exact g.aligned _ (by simp)
  · rw [slot];exact g.indexAlign
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [packet,kind];exact g.recordInputs.1
  · rw [packet,generation];exact g.recordInputs.2.1
  · rw [packet,slot];exact g.recordInputs.2.2
  · rw [packet];exact apart

end Quic.StreamOut.ARM64
