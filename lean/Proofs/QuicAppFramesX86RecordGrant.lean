import Proofs.QuicAppFramesRecordData
import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesX86RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86RecordLive

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {c : Recorded}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.X86_64.used s = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  rw [AddRef.X86_64.used,show AddRef.X86_64.packet s = a.b.packet from h.packet]
  exact (Quic.TPWrite.X86_64.read_word _ _ valid).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.X86_64.targetSlot s = refAddress a.b count := by
  rw [AddRef.X86_64.targetSlot,h.countWord e data,show AddRef.X86_64.packet s = a.b.packet from h.packet]
  exact recordLocation _ _

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (_data : RecordData a.b m count) :
    AddRef.X86_64.frameRef s = c.control.record a.b.q := by
  have g := e.geometry
  have arg : AddRef.X86_64.input s = refKind os.profile a.b := h.kind
  have low : AddRef.X86_64.lo s = c.control.kind := by
    rw [AddRef.X86_64.lo,arg]
    exact (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack g.kindArea)).trans h.inputs.1
  have high : AddRef.X86_64.hi s = c.payload a.b := by
    rw [AddRef.X86_64.hi,arg,valueNext]
    exact (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.stack g.valueArea)).trans h.inputs.2
  rw [AddRef.X86_64.frameRef,low,high]
  exact c.words a.b

theorem refExtent (os : OS) (b : Buffers) :
    refCode os.profile b = ⟨b.child .record,41⟩ := by cases os <;> rfl

theorem RecordImage.protected (z : RecordImage a) {v : Address}
    (code : (refCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem RecordImage.target (z : RecordImage a) : canonical (a.b.child .record) = true := by
  apply (z.executable _ _).2
  rw [refExtent]
  simp [Region.Contains]

theorem AtRecord.text (h : AtRecord a m c s) (z : RecordImage a) :
    AddRef.X86_64.memoryImage (a.b.child .record) s.mem = AddRef.X86_64.byteImage := by
  rw [← z.image]
  apply List.map_congr_left
  intro i hi
  have off : i < 41 := List.mem_range.mp hi
  have hit : (refCode os.profile a.b).Contains (a.b.child .record + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [refExtent];exact includes (Nat.le_refl 41)) off
  exact congrArg UInt8.ofBitVec (h.frame _ (z.protected hit))

theorem AtRecord.granted (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) : AddRef.X86_64.Entry (a.b.child .record) s := by
  have g := e.geometry
  have packet : AddRef.X86_64.packet s = a.b.packet := h.packet
  have kind : AddRef.X86_64.input s = refKind os.profile a.b := h.kind
  have code := z.text.valid
  have apart := z.text.packet
  rw [refExtent] at code apart
  refine ⟨h.text z,h.pc,h.live,?_,?_,?_,code,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e data];exact data.space
  · rw [packet];exact g.record
  · rw [kind];exact subvalid g.stack g.refRange
  · rw [packet];exact g.aligned _ (by simp)
  · rw [kind];exact g.kindAlign
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [h.sp];exact subvalid g.scratch (refStack e)
  · rw [packet,h.sp];exact fun v hv hs => g.recordStack v hv
      (submem (Geometry.scratchStack _ _) (submem (refStack e) hs))
  · rw [h.link]
    apply (e.executable _ _).2
    exact g.site (d := callOffset (recordCall c)+5) (by rw [size os];cases c <;> decide)
  · rw [packet,kind];exact g.refApart
  · rw [packet];exact apart

end Quic.AppFrames.X86_64
