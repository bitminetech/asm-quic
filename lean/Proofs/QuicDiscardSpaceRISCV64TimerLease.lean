import Expected.QuicSetLossTimerRFCRISCV64Baseline
import Proofs.QuicDiscardSpaceRISCV64TimerView
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem timer_region (e : Loaded l a) {v : Address}
    (hit : (v ∈ SetLossTimer.RFC9002.RISCV64.stackWords (((buffers a).childSP .linuxRV) - 64))) (i : Nat) (hi : i < 8) :
    (timerStack .linuxRV (buffers a)).Contains (v + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + 8 ≤ 64 ∧ v = (((buffers a).childSP .linuxRV) - 64) + BitVec.ofNat 64 j := by
    generalize ((buffers a).childSP .linuxRV) = sp at hit ⊢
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
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.write_valid
  have b : st.base = ((buffers a).childSP .linuxRV) - 64 := by rfl
  have sz : st.size = 64 := by rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

def timerMemory (e : Loaded l a) :
    SetLossTimer.RFC9002.RISCV64.MemoryLease (((buffers a).childSP .linuxRV) - 64) (connection a) ((buffers a).state + 208) where
  buffers := timerLease a.input e.geometry
  stackRead := ((buffers a).stackRead .linuxRV).Contains
  stackWrite := ((buffers a).stackWrite .linuxRV).Contains
  stackReadable := fun _ hit i hi => stack_in (timer_below e.geometry (timer_region e hit i hi)).1
  stackWritable := fun _ hit i hi => (timer_below e.geometry (timer_region e hit i hi)).1

end Quic.DiscardSpace.Machine.RISCV64
