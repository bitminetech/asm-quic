import Proofs.QuicOnAckRISCV64TimerView
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_region (e : Loaded l a) {v : Address}
    (hit : (v ∈ SetLossTimer.RFC9002.RISCV64.stackWords ((childSP .linuxRV (buffers a)) - 64))) (i : Nat) (hi : i < 8) :
    (timerStack .linuxRV (buffers a)).Contains (v + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + 8 ≤ 64 ∧ v = ((childSP .linuxRV (buffers a)) - 64) + BitVec.ofNat 64 j := by
    generalize (childSP .linuxRV (buffers a)) = sp at hit ⊢
    simp only [SetLossTimer.RFC9002.RISCV64.stackWords,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨8,by decide,by rfl⟩
    · exact ⟨16,by decide,by rfl⟩
    · exact ⟨24,by decide,by rfl⟩
    · exact ⟨32,by decide,by rfl⟩
    · exact ⟨40,by decide,by rfl⟩
    · exact ⟨48,by decide,by rfl⟩
    · exact ⟨56,by decide,by rfl⟩
  obtain ⟨j,fit,eq⟩ := small
  let st := timerStack .linuxRV (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = (childSP .linuxRV (buffers a)) - 64 := by rfl
  have sz : st.size = 64 := by rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

def timerMemory (e : Loaded l a) :
    SetLossTimer.RFC9002.RISCV64.MemoryLease ((childSP .linuxRV (buffers a)) - 64) a.b.connection (a.b.clock) where
  buffers := timerLease e.geometry
  stackRead := ((buffers a).stack .linuxRV).Contains
  stackWrite := ((buffers a).scratch .linuxRV).Contains
  stackReadable := fun _ hit i hi => submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e hit i hi)).1
  stackWritable := fun _ hit i hi => (timer_below e.geometry (timer_region e hit i hi)).1


end Quic.OnAck.RISCV64
