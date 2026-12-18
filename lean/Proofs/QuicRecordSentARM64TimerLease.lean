import Proofs.QuicRecordSentTimerFields
import Proofs.QuicRecordSentARM64EnterTimer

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

theorem timer_region (e : Loaded load a) {area : SetLossTimer.ARM64.Area}
    (hit : (area ∈ SetLossTimer.RFC9002.ARM64.frameAreas ((a.b.childSP os.profile) - 80))) (i : Nat) (hi : i < area.2) :
    (timerStack os.profile a.b).Contains (area.1 + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + area.2 ≤ 80 ∧ area.1 = ((a.b.childSP os.profile) - 80) + BitVec.ofNat 64 j := by
    generalize (a.b.childSP os.profile) = sp at hit ⊢
    simp only [SetLossTimer.RFC9002.ARM64.frameAreas,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by simp,by simp⟩
    · exact ⟨16,by simp,by rfl⟩
    · exact ⟨32,by simp,by rfl⟩
    · exact ⟨48,by simp,by rfl⟩
    · exact ⟨56,by simp,by rfl⟩
    · exact ⟨64,by simp,by rfl⟩
  obtain ⟨j,fit,eq⟩ := small
  let st := timerStack os.profile a.b
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = (a.b.childSP os.profile) - 80 := by cases os <;> rfl
  have sz : st.size = 80 := by cases os <;> rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

def timerMemory (e : Loaded load a) :
    SetLossTimer.RFC9002.ARM64.MemoryLease ((a.b.childSP os.profile) - 80) (a.b.conn a.x) (a.b.state + 208) where
  buffers := timerLease e.input e.geometry
  stackRead := (a.b.stack os.profile).Contains
  stackWrite := (a.b.scratch os.profile).Contains
  stackReadable := fun _ hit i hi => submem (Geometry.scratchStack os.profile a.b) (timer_below e.geometry (timer_region e hit i hi)).1
  stackWritable := fun _ hit i hi => (timer_below e.geometry (timer_region e hit i hi)).1

end Quic.RecordSent.ARM64
