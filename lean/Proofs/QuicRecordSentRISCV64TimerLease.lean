import Proofs.QuicRecordSentTimerFields
import Proofs.QuicRecordSentRISCV64EnterTimer

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in inside_offset)

theorem timer_region (e : Loaded load a) {v : Address}
    (hit : (v ∈ SetLossTimer.RFC9002.RISCV64.stackWords ((a.b.childSP .linuxRV) - 64))) (i : Nat) (hi : i < 8) :
    (timerStack .linuxRV a.b).Contains (v + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + 8 ≤ 64 ∧ v = ((a.b.childSP .linuxRV) - 64) + BitVec.ofNat 64 j := by
    generalize (a.b.childSP .linuxRV) = sp at hit ⊢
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
  let st := timerStack .linuxRV a.b
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = (a.b.childSP .linuxRV) - 64 := by rfl
  have sz : st.size = 64 := by rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

def timerMemory (e : Loaded load a) :
    SetLossTimer.RFC9002.RISCV64.MemoryLease ((a.b.childSP .linuxRV) - 64) (a.b.conn a.x) (a.b.state + 208) where
  buffers := timerLease e.input e.geometry
  stackRead := (a.b.stack .linuxRV).Contains
  stackWrite := (a.b.scratch .linuxRV).Contains
  stackReadable := fun _ hit i hi => submem (Geometry.scratchStack .linuxRV a.b) (timer_below e.geometry (timer_region e hit i hi)).1
  stackWritable := fun _ hit i hi => (timer_below e.geometry (timer_region e hit i hi)).1

end Quic.RecordSent.RISCV64
