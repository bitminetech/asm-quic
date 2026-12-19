import Proofs.QuicOnLossTimerARM64TimerView
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerARM64TimerEnv
import Expected.QuicOnLossTimerARM64TimerRun

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

theorem timer_region (e : Loaded l a) {area : SetLossTimer.ARM64.Area}
    (hit : (area ∈ SetLossTimer.RFC9002.ARM64.frameAreas (((buffers a).childSP os.profile) - 80))) (i : Nat) (hi : i < area.2) :
    (timerStack os.profile (buffers a)).Contains (area.1 + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + area.2 ≤ 80 ∧ area.1 = (((buffers a).childSP os.profile) - 80) + BitVec.ofNat 64 j := by
    generalize ((buffers a).childSP os.profile) = sp at hit ⊢
    simp only [SetLossTimer.RFC9002.ARM64.frameAreas,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by simp,by simp⟩
    · exact ⟨16,by simp,by rfl⟩
    · exact ⟨32,by simp,by rfl⟩
    · exact ⟨48,by simp,by rfl⟩
    · exact ⟨56,by simp,by rfl⟩
    · exact ⟨64,by simp,by rfl⟩
  obtain ⟨j,fit,eq⟩ := small
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = ((buffers a).childSP os.profile) - 80 := by cases os <;> rfl
  have sz : st.size = 80 := by cases os <;> rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

def timerMemory (e : Loaded l a) :
    SetLossTimer.RFC9002.ARM64.MemoryLease (((buffers a).childSP os.profile) - 80) a.b.connection (a.b.clock) where
  buffers := timerLease e.geometry
  stackRead := ((buffers a).stack os.profile).Contains
  stackWrite := ((buffers a).scratch os.profile).Contains
  stackReadable := fun _ hit i hi => submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e hit i hi)).1
  stackWritable := fun _ hit i hi => (timer_below e.geometry (timer_region e hit i hi)).1


end Quic.OnLossTimer.ARM64
