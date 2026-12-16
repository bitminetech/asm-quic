import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Lookup
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.wrapper (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  intro i hi
  rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
  exact z.wrapper i hi

theorem RecordStart.linked (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    RecordAt.Registered.LinkedCall os.profile (d.load .record) s.mem.read8 :=
  (bound_calls e d).record_linked e.geometry (h.wrapper e z)

theorem RecordStart.window (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d) :
    let region := Region.mk (d.load .record).actualCall (RecordAt.Registered.callExtent os.profile)
    region.Valid ∧ (Region.mk ((buffers a).lookupOut os.profile) 8).Disjoint region :=
  (bound_calls e d).lookup_call e.geometry (h.wrapper e z)

theorem RecordStart.child (h : RecordStart a s i) (z : RecordEnv a d) :
    RecordAt.ARM64.HasImage (d.load .record).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 12 := i.isLt
  have there := address_inside _ z.valid (show 4*i.val+j < 48 by omega)
  rcases hit with hit|hit
  · exact z.state _ hit there
  exact z.stack _ (stack_in hit) there

theorem record_entry (l : Load os.profile) : (recordLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem record_link (l : Load os.profile) :
    (recordLoad l).actualCall + 4 = continuation l := by
  cases os <;> rfl

theorem RecordStart.stack_align (h : RecordStart a s i) (e : Loaded l a) :
    s.sp.toNat % 16 = 0 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 0 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem RecordStart.input_ptr (h : RecordStart a s i) :
    reg s 1 = (buffers a).work os.profile := by
  rw [work_base];exact h.arg

theorem RecordStart.output_ptr (h : RecordStart a s i) :
    reg s 2 = (buffers a).lookupOut os.profile := by
  rw [Buffers.lookupOut,work_output];exact h.out

end Quic.DetectLoss.Machine.ARM64
