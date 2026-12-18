import Proofs.QuicFrameCloseRISCV64TimerWords

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (slot keptInputs owns writes)
open Quic.CloseTimer.RISCV64 renaming writeLocations → timerWords
open Quic.ConnDrain.RISCV64 (writeLocations readLocations)

theorem cancelOffset {p x y : Address} (eq : p + x = p + y) : x = y := by
  bv_omega

theorem timerSeparated (e : Loaded load a) (d : DrainLease a) (s : RAMMachine)
    {v w : Address} (x : v ∈ timerWords (drainState a s).call.timer)
    (y : w ∈ timerWords (drainState a s).call.timer ++ keptInputs (drainState a s).call.timer)
    (ne : v ≠ w) : apart (a.physical v) 8 (a.physical w) 8 := by
  have one := timerWrite e s x
  have other : w = a.b.now ∨ canWrite a.b w 8 :=
    (List.mem_append.mp y).elim (fun u => .inr (timerWrite e s u)) (keptGrant e s)
  rcases other with rfl|two
  · exact clockMapped e d one
  exact physicalApart e one two (alignedWords one.2.1 two.2.1 ne)

theorem slotNotField (e : Loaded load a) (s : RAMMachine) {i : Nat} (hi : i < 5)
    (d : Nat) (hd : d < 2520) :
    slot (drainState a s).call.timer i ≠ a.b.state + BitVec.ofNat 64 d := by
  change relativeAddress (a.b.childSP .linuxRV - 48) (8 * i) ≠ _
  rw [childBase]
  have small : 8 * i < 48 + Quic.Put24.Contract.Profile.linuxRV.stack := by omega
  exact Ne.symm (e.geometry.stateChild d hd _ small)

theorem keptDistinct (e : Loaded load a) (s : RAMMachine)
    {v w : Address} (x : v ∈ keptInputs (drainState a s).call.timer)
    (y : w ∈ timerWords (drainState a s).call.timer) : v ≠ w := by
  simp only [keptInputs,List.mem_cons,List.not_mem_nil,or_false] at x
  rcases x with rfl|x
  · have sep := clockApart e (timerWrite e s y) 0 (by decide) 0 (by decide)
    simpa using sep
  simp only [timerWords,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at y
  rcases y with ⟨i,hi,rfl⟩|y
  · rcases x with rfl|rfl|rfl
    · exact Ne.symm (slotNotField e s hi 2272 (by decide))
    · exact Ne.symm (slotNotField e s hi 2280 (by decide))
    · exact Ne.symm (slotNotField e s hi 2096 (by decide))
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl|rfl <;>
    intro eq <;> exact absurd (cancelOffset eq) (by decide)

theorem writesLocation {j : Nat} (s : RAMMachine)
    (h : writes (drainState a s).placement (drainState a s).call.timer j) :
    ∃ w ∈ timerWords (drainState a s).call.timer, owns (drainState a s).placement w 8 j := by
  rcases h with ⟨i,hi,u⟩|⟨d,hd,u⟩
  · exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)),u⟩
  refine ⟨_,List.mem_append.mpr (.inr ?_),u⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢
  rcases hd with rfl|rfl|rfl|rfl <;> simp

theorem keptSafe (e : Loaded load a) (s : RAMMachine)
    {v : Address} (h : v ∈ keptInputs (drainState a s).call.timer) (i : Nat) (hi : i < 8) :
    ¬ writes (drainState a s).placement (drainState a s).call.timer
      (a.physical (relativeAddress v i)).toNat := by
  intro overlap
  obtain ⟨w,y,own⟩ := writesLocation (a := a) s overlap
  have two := timerWrite e s y
  have one : v.toNat % 8 = 0 :=
    (keptGrant e s h).elim (fun eq => eq.symm ▸ e.geometry.clockAlign) (fun ok => ok.2.1)
  exact physicalAway e s two (alignedWords one two.2.1 (keptDistinct e s h y)) i hi own

theorem timerDistinct (e : Loaded load a) (s : RAMMachine)
    {v w : Address} (x : v ∈ (drainState a s).call.timer.clock ::
      (keptInputs (drainState a s).call.timer ++ timerWords (drainState a s).call.timer))
    (y : w ∈ writeLocations (drainState a s).call) :
    apart v 8 w 8 := by
  have write := drainWrite e s y
  have small : ∃ j : Nat, j ≤ 80 ∧ w = a.b.state + BitVec.ofNat 64 j := by
    simp only [writeLocations,List.mem_cons,List.not_mem_nil,or_false] at y
    rcases y with rfl|rfl|rfl
    · exact ⟨8,by decide,rfl⟩
    · exact ⟨72,by decide,rfl⟩
    · exact ⟨80,by decide,rfl⟩
  obtain ⟨j,hj,rfl⟩ := small
  have high : ∀ k : Nat, k ≤ 2344 → k % 8 = 0 → 2096 ≤ k →
      apart (a.b.state + BitVec.ofNat 64 k) 8 (a.b.state + BitVec.ofNat 64 j) 8 := by
    intro k hk ha hk'
    refine alignedWords (fieldGrant e k (by omega) ha).2.1 write.2.1 ?_
    intro eq
    have ne := congrArg BitVec.toNat (cancelOffset eq)
    simp only [BitVec.toNat_ofNat] at ne
    omega
  simp only [keptInputs,timerWords,List.mem_append,List.mem_map,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false,List.cons_append,List.nil_append] at x
  rcases x with rfl|rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩|rfl|rfl|rfl|rfl
  · exact clockApart e write
  · exact clockApart e write
  · exact high 2272 (by decide) (by decide) (by decide)
  · exact high 2280 (by decide) (by decide) (by decide)
  · exact high 2096 (by decide) (by decide) (by decide)
  · exact alignedWords (timerSlotGrant e (i := i) (by omega)).2.1 write.2.1 (slotNotField e s hi j (by omega))
  · exact high 2296 (by decide) (by decide) (by decide)
  · exact high 2336 (by decide) (by decide) (by decide)
  · exact high 2304 (by decide) (by decide) (by decide)
  · exact high 2344 (by decide) (by decide) (by decide)

end Quic.FrameClose.RISCV64
