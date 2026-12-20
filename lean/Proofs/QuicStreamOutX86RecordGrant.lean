import Proofs.QuicStreamOutRecordData
import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutX86RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86RecordLive

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {m : Bytes} {n : Nat}

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.X86_64.used s = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  rw [StreamRef.X86_64.used,show StreamRef.X86_64.packet s = a.b.packet from h.packet]
  exact (Quic.TPWrite.X86_64.read_word _ _ valid).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.X86_64.targetSlot s = refAddress a.b count := by
  rw [StreamRef.X86_64.targetSlot,h.countWord e data,show StreamRef.X86_64.packet s = a.b.packet from h.packet]
  exact recordLocation _ _

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.X86_64.frameRef s =
      StreamRef.reference c.kind a.b.q.generation.toBitVec (a.b.q.slot.toBitVec.setWidth 64) := by
  have g := e.geometry
  have kind : StreamRef.X86_64.kind s = c.kind := by
    rw [StreamRef.X86_64.kind,show StreamRef.X86_64.kindPtr s = refKind os.profile a.b from h.kind]
    exact (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack g.kindArea)).trans h.inputs.1
  have slot : StreamRef.X86_64.slot s = a.b.q.slot.toBitVec.setWidth 64 := by
    rw [StreamRef.X86_64.slot,show StreamRef.X86_64.slotPtr s = refSlot os.profile a.b from h.slot]
    exact (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack g.slotArea)).trans h.inputs.2
  have gen : StreamRef.X86_64.generation s = a.b.q.generation.toBitVec := by
    have low := (data.live g h.bank).low
    have valid := subvalid g.state g.generation
    rw [StreamRef.X86_64.generation,show StreamRef.X86_64.generationPtr s = a.b.stream from h.generation]
    rw [Quic.HeapFree.X86_64.le32 _ _ valid] at low
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,low,Nat.mod_eq_of_lt (UInt32.toNat_lt _)];rfl
  rw [StreamRef.X86_64.frameRef,kind,gen,slot]

theorem refExtent (os : OS) (b : Buffers) :
    refCode os.profile b = ⟨b.child .record,58⟩ := by cases os <;> rfl

theorem RecordImage.protected (z : RecordImage a) {v : Address}
    (code : (refCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem RecordImage.target (z : RecordImage a) : canonical (a.b.child .record) = true := by
  apply (z.executable _ _).2
  rw [refExtent]
  simp [Region.Contains]

theorem AtRecord.text (h : AtRecord a m c s) (z : RecordImage a) :
    StreamRef.X86_64.memoryImage (a.b.child .record) s.mem = StreamRef.X86_64.byteImage := by
  rw [← z.image]
  apply List.map_congr_left
  intro i hi
  have off : i < 58 := List.mem_range.mp hi
  have hit : (refCode os.profile a.b).Contains (a.b.child .record + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [refExtent];exact includes (Nat.le_refl 58)) off
  exact congrArg UInt8.ofBitVec (h.frame _ (z.protected hit))

theorem refStack (e : Loaded l a) :
    inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  simp only [inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
  have := g.below
  have := g.fp_nat
  unfold writable depth at *
  rw [st] at *
  omega

theorem AtRecord.granted (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) : StreamRef.X86_64.Entry (a.b.child .record) s := by
  have g := e.geometry
  have packet : StreamRef.X86_64.packet s = a.b.packet := h.packet
  have kind : StreamRef.X86_64.kindPtr s = refKind os.profile a.b := h.kind
  have generation : StreamRef.X86_64.generationPtr s = a.b.stream := h.generation
  have slot : StreamRef.X86_64.slotPtr s = refSlot os.profile a.b := h.slot
  have code := z.text.valid
  have apart := z.text.packet
  rw [refExtent] at code apart
  refine ⟨h.text z,h.pc,h.live,?_,?_,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e data];exact data.space
  · rw [packet];exact g.record
  · rw [kind];exact subvalid g.stack g.kindArea
  · rw [generation];exact subvalid g.state g.generation
  · rw [slot];exact subvalid g.stack g.slotArea
  · rw [packet];exact g.aligned _ (by simp)
  · rw [kind];exact g.kindAlign
  · rw [generation];exact g.aligned _ (by simp)
  · rw [slot];exact g.indexAlign
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [h.sp];exact subvalid g.scratch (refStack e)
  · rw [packet,h.sp];exact fun v hv hs => g.recordStack v hv
      (submem (Geometry.scratchStack _ _) (submem (refStack e) hs))
  · rw [h.link]
    apply (e.executable _ _).2
    exact g.site (d := callOffset (recordCall c)+5) (by rw [size os];cases c <;> decide)
  · rw [packet,kind];exact g.recordInputs.1
  · rw [packet,generation];exact g.recordInputs.2.1
  · rw [packet,slot];exact g.recordInputs.2.2
  · rw [packet];exact apart

end Quic.StreamOut.X86_64
