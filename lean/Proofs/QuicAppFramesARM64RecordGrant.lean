import Proofs.QuicAppFramesRecordData
import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesARM64RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64RecordLive

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

variable {c : Recorded}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.ARM64.used s = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  rw [AddRef.ARM64.used,show AddRef.ARM64.packet s = a.b.packet from h.packet]
  exact (Quic.TPWrite.ARM64.read_word _ _ valid).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.ARM64.targetSlot s = refAddress a.b count := by
  rw [AddRef.ARM64.targetSlot,h.countWord e data,show AddRef.ARM64.packet s = a.b.packet from h.packet]
  rw [← recordLocation]
  ac_rfl

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (_data : RecordData a.b m count) :
    AddRef.ARM64.frameRef s = c.control.record a.b.q := by
  have g := e.geometry
  have arg : AddRef.ARM64.input s = refKind os.profile a.b := h.kind
  have low : AddRef.ARM64.lo s = c.control.kind := by
    rw [AddRef.ARM64.lo,arg]
    exact (Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack g.kindArea)).trans h.inputs.1
  have high : AddRef.ARM64.hi s = c.payload a.b := by
    rw [AddRef.ARM64.hi,arg,valueNext]
    exact (Quic.TPWrite.ARM64.read_word _ _ (subvalid g.stack g.valueArea)).trans h.inputs.2
  rw [AddRef.ARM64.frameRef,low,high]
  exact c.words a.b

theorem refExtent (os : OS) (b : Buffers) :
    refCode os.profile b = ⟨b.child .record,44⟩ := by cases os <;> rfl

theorem RecordImage.protected (z : RecordImage a) {v : Address}
    (code : (refCode os.profile a.b).Contains v) : ¬ Writable os.profile a.b v := by
  exact (z.text.protectedData _ code).notWritable

theorem AtRecord.text (h : AtRecord a m c s) (z : RecordImage a) :
    AddRef.ARM64.HasImage (a.b.child .record) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.protected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 11 := i.isLt
  exact offset_in z.text.valid (by rw [refExtent];exact includes (Nat.le_refl 44))
    (d := 4*i.val+j) (by omega)

theorem AtRecord.granted (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) : AddRef.ARM64.Entry (a.b.child .record) s := by
  have g := e.geometry
  have packet : AddRef.ARM64.packet s = a.b.packet := h.packet
  have kind : AddRef.ARM64.input s = refKind os.profile a.b := h.kind
  have code := z.text.valid
  have apart := z.text.packet
  rw [refExtent] at code apart
  refine ⟨h.text z,h.pc,h.live,?_,?_,?_,?_,code,?_,?_,?_,?_,?_⟩
  · rw [h.countWord e data];exact data.space
  · constructor <;> first | apply h.frame.read e | apply h.frame.write e
    · rw [packet];exact .inr (.inr (.inl g.usedRange))
    · rw [kind];exact .inr (.inr (.inr (subinside g.kindArea (includes (by decide)))))
    · rw [kind,valueNext];exact .inr (.inr (.inr g.valueArea))
    · rw [h.location e data];exact .inr (.inl (g.slotLow data.space))
    · rw [h.location e data];exact .inr (.inl (g.slotHigh data.space))
    · rw [packet];exact .inr (.inl g.usedRange)
  · rw [packet];exact g.record
  · rw [kind];exact subvalid g.stack g.refRange
  · rw [packet];exact g.aligned _ (by simp)
  · rw [kind];exact g.kindAlign
  · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
  · rw [packet,kind];exact g.refApart
  · rw [packet];exact apart

end Quic.AppFrames.ARM64
