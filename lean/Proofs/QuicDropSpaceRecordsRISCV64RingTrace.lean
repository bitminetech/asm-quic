import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RingStore

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.RingTidy.RISCV64 (Call scanEvents mappedLive probeEvents retireEvents event
  prefixEvents suffixEvents Fetched observe scanPC)
open Registered (Remaining activeSlot active nextSlot firstSlot)

def actualLive (g : Guest) (m : RAMMachine) :=
  mappedLive (tidyCall g m).mapping (tidyCall g m).records

theorem Last.surviving (f : Last g m) (h : Grants g) :
    Remaining g.a.r (doneData g) (actualLive g m) := by
  intro i hi
  have valid := slotBound g.a.r i hi h.valid.layout.ringOccupied
  unfold actualLive mappedLive
  dsimp only
  rw [asWord]
  have low (word : Address) : (word &&& 1 != 0) = word.getLsbD 0 := RingTidy.mask_bit word 0 (by decide)
  rw [low,BitVec.getLsbD_ushiftRight]
  exact h.valid.readLive f.state valid

theorem limitedScan (base atSlot : Address) {f g : Nat → Bool} (r : Ring)
    (head : r.head < r.capacity) (agree : ∀ j < r.count, f (r.slot j) = g (r.slot j)) :
    scanEvents base atSlot f r.capacity r.head r.count =
    scanEvents base atSlot g r.capacity r.head r.count := by
  have go (n i : Nat) (hi : i+n ≤ r.count) :
      scanEvents base atSlot f r.capacity (r.slot i) n =
      scanEvents base atSlot g r.capacity (r.slot i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [scanEvents,scanEvents,agree i (by omega),nextSlot r (by omega),ih (i+1) (by omega)]
  simpa only [firstSlot r head] using go r.count 0 (by omega)

theorem Last.trace (f : Last g m) (h : Grants g) :
    let c := tidyCall g m
    project (prefixEvents c ++ c.scanEvents ++ suffixEvents c) = tidyTrace g.key := by
  obtain ⟨cap,hd,num⟩ := f.dimensions h
  have agree (i : Nat) (hi : i < g.a.r.count) :
      mappedLive (tidyCall g m).mapping (tidyCall g m).records (g.a.r.slot i) = active g.a.key (g.a.r.slot i) :=
    (f.surviving h i hi).trans (activeSlot h.valid hi).symm
  dsimp only
  rw [Call.scanEvents,cap,hd,num,limitedScan _ _ _ (h.valid.layout.headLt f.occupied) agree]
  rfl

abbrev REvent := Quic.RingTidy.RISCV64.TraceEvent
def rangeOK (base : Address) (lo hi : Nat) (e : REvent) :=
  lo ≤ (e.1-base).toNat ∧ (e.1-base).toNat < hi

theorem inRange {base : Address} {n lo hi : Nat} {a b : Option (Address × Nat)}
    (hl : lo ≤ n) (hu : n < hi) (bound : hi ≤ 42) :
    rangeOK base lo hi (event base n a b) := by
  change lo ≤ (base+BitVec.ofNat 64 n-base).toNat ∧ (base+BitVec.ofNat 64 n-base).toNat < hi
  rw [BitVec.add_comm base,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨hl,hu⟩

theorem rangeJoin {base : Address} {lo hi : Nat} {xs ys : List REvent}
    (left : ∀ e ∈ xs, rangeOK base lo hi e) (right : ∀ e ∈ ys, rangeOK base lo hi e) :
    ∀ e ∈ xs ++ ys, rangeOK base lo hi e := by
  intro e h
  exact (List.mem_append.mp h).elim (left e) (right e)

theorem scanRange (base ring : Address) (live : Nat → Bool) (cap head count : Nat) :
    ∀ e ∈ scanEvents base ring live cap head count, rangeOK base 6 34 e := by
  induction count generalizing head with
  | zero =>
    simp only [scanEvents,List.mem_singleton]
    rintro _ rfl; exact inRange (by decide) (by decide) (by decide)
  | succ n ih =>
    rw [scanEvents]
    apply rangeJoin
    · simp only [probeEvents,List.forall_mem_cons,List.not_mem_nil,forall_const, and_true]
      repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp
    · split
      · simp
      refine rangeJoin ?_ (ih _)
      unfold retireEvents
      split <;> simp only [List.append_nil,List.cons_append,List.nil_append,List.forall_mem_cons,
        List.not_mem_nil,forall_const,and_true]
      all_goals repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp

end Quic.DropSpaceRecords.RISCV64
