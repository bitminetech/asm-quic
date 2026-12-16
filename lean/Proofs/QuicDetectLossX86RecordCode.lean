import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Lookup
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.wrapper (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  apply h.writes.image
  · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

theorem RecordStart.linked (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    RecordAt.Registered.LinkedCall os.profile (d.load .record) s.mem.read :=
  (bound_calls e d).record_linked e.geometry (h.wrapper e z)

theorem RecordStart.window (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    let region := Region.mk (d.load .record).actualCall (RecordAt.Registered.callExtent os.profile)
    region.Valid ∧ (Region.mk ((buffers a).lookupOut os.profile) 8).Disjoint region :=
  (bound_calls e d).lookup_call e.geometry (h.wrapper e z)

theorem RecordStart.child (h : RecordStart a s i) (z : RecordEnv a d) :
    RecordAt.X86_64.memoryImage (d.load .record).actualEntry s.mem =
      RecordAt.X86_64.byteImage := by
  have len : (RecordAt.X86_64.byteImage).length = 41 := by rfl
  apply List.ext_getElem
  · simp [RecordAt.X86_64.memoryImage,len]
  intro i hi hj
  have lt : i < 41 := len ▸ hj
  simp only [RecordAt.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  have free : ¬ mutable os.profile (buffers a)
      ((d.load .record).actualEntry + BitVec.ofNat 64 i) :=
    by
      rintro (hit|hit)
      · exact z.state _ hit (address_inside _ z.valid lt)
      exact z.stack _ (stack_in hit) (address_inside _ z.valid lt)
  rw [h.writes _ free,z.child i hj]

theorem record_entry (l : Load os.profile) : (recordLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem record_link (l : Load os.profile) :
    (recordLoad l).actualCall + 5 = continuation l := by
  cases os <;> rfl

theorem RecordStart.stack_align (h : RecordStart a s i) (e : Loaded l a) :
    s.regs.rsp.toNat % 16 = 8 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem RecordStart.input_ptr (h : RecordStart a s i) :
    s.regs.rsi = (buffers a).work os.profile := by
  rw [work_base];exact h.arg

theorem RecordStart.output_ptr (h : RecordStart a s i) :
    s.regs.rdx = (buffers a).lookupOut os.profile := by
  rw [Buffers.lookupOut,work_output];exact h.out

end Quic.DetectLoss.Machine.X86_64
