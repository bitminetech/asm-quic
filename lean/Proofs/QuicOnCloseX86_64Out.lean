import Proofs.QuicOnCloseX86_64Writes
import Expected.QuicOnCloseX86_64World

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)


theorem lowStores (r : Passed c s) (x : Store) (hit : x ∈ ConnClose.X86_64.scratch s) :
    Temp c.d x.1 := by
  simp only [ConnClose.X86_64.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
  have same : CloseTimer.X86_64.stackBase s = c.d.closeStack.base := by
    rw [CloseTimer.X86_64.stackBase,r.sp,bottom]
  rw [same] at hit
  rcases hit with rfl|rfl|rfl
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩

theorem highStores (r : Passed c s) (x : Store) (hit : x ∈ ConnClose.X86_64.scratchResult s.rip s) :
    Temp c.d x.1 := by
  unfold ConnClose.X86_64.scratchResult at hit
  have same : CloseTimer.X86_64.stackBase s = c.d.closeStack.base := by
    rw [CloseTimer.X86_64.stackBase,r.sp,bottom]
  dsimp only at hit
  rw [same] at hit
  rw [List.mem_append,List.mem_singleton] at hit
  rcases hit with rfl|hit
  · exact ⟨0,by decide,(BitVec.add_zero _).symm⟩
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨4,by decide,rfl⟩

theorem stores (yes : c.d.active) (r : Passed c s)
    (args : Arguments c.d (s.mem.readSize .q)) :
    ∃ xs, Plan c.d xs ∧ ConnClose.X86_64.expectedMemory s.rip s = xs.foldl (writes c).patch s.mem := by
  have life : ConnClose.X86_64.lifecycle s = c.d.selected.state := by
    unfold ConnClose.X86_64.lifecycle;rw [r.slot];exact args.state
  let count := if ConnClose.X86_64.priorReason s = 0#64 then 4 else 3
  refine ⟨_,planned count (lowStores c r) (highStores c r),?_⟩
  unfold ConnClose.X86_64.expectedMemory
  dsimp only
  rw [life,if_neg (Nat.not_le.mpr yes.2),r.slot,r.clock,r.error,r.reason,args.outcome yes]
  rfl

end Quic.OnClose.X86_64
