import Proofs.QuicOnLossTimerRISCV64TidyMemory
import Expected.QuicOnLossTimerRISCV64TidyRun
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.RingTidy.RISCV64 (Call event prefixEvents scanEvents suffixEvents probeEvents retireEvents)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}

theorem tidyUnique {u : RAMMachine} (left : tidyRaw a s t) (right : tidyRaw a s u) : t = u := by
  obtain ⟨_,l⟩ := left
  obtain ⟨_,r⟩ := right
  have same := l.symm.trans r
  cases same
  rfl

theorem tidyScanEq (b f : Address) (x y : Nat → Bool) (cap head n : Nat)
    (lt : head < cap) (agree : ∀ j < cap, x j = y j) :
    scanEvents b f x cap head n = scanEvents b f y cap head n := by
  induction n generalizing head with
  | zero => rfl
  | succ n ih =>
    have next : RingTidy.advanceHead cap head < cap := by
      unfold RingTidy.advanceHead
      split <;> omega
    rw [scanEvents,scanEvents,agree _ lt,ih _ next]

theorem TidyStart.trace (h : TidyStart a r n m s) (e : Loaded load a) :
    let c := tidyCall a s
    prefixEvents c ++ c.scanEvents ++ suffixEvents c = tidyTrace a.b r n m .linuxRV := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  dsimp only
  rw [Call.scanEvents,prefixEvents,suffixEvents,cap,hd,num,h.pointers.1,h.pointers.2.1]
  change _ ++ scanEvents _ _ (RingTidy.RISCV64.mappedLive (mapping a s) _) _ _ _ ++ _ = _
  rw [tidyScanEq _ _ _ _ _ _ _ h.shape.first (h.live e)]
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


theorem tidyFirst (e : Loaded load a) (ev : REvent)
    (hit : ev ∈ tidyTrace a.b r n m .linuxRV) : ev.1 ≠ a.b.resume .linuxRV 2 := by
  have bound : ∀ ev ∈ tidyTrace a.b r n m .linuxRV, rangeOK (a.b.child .tidy) 0 42 ev := by
    unfold tidyTrace
    dsimp only
    refine rangeJoin (rangeJoin ?_ ?_) ?_
    · simp only [List.forall_mem_cons,List.not_mem_nil,forall_const,and_true]
      repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp
    · intro v hv
      have hi := (scanRange _ _ _ _ _ _ v hv).2
      exact ⟨Nat.zero_le _,Nat.lt_trans hi (by decide)⟩
    · simp only [List.forall_mem_cons,List.not_mem_nil,forall_const,and_true]
      repeat' first | exact inRange (by decide) (by decide) (by decide) | apply And.intro | simp
  intro eq
  have hi := (bound _ hit).2
  rw [eq,resume2,← target2 e] at hi
  have calcPC : a.b.entry + 110 - (a.b.entry + 106 + sign_extend (m := 64) (-2970 : BitVec 21)) = 2974 := by
    change a.b.entry + 110 - (a.b.entry + 106 + (-2970)) = 2974
    bv_omega
  rw [calcPC] at hi
  exact (by decide : ¬ (2974#64).toNat < 42) hi

theorem tidyScanCost (b f : Address) (live : Nat → Bool) (cap head n : Nat) :
    (scanEvents b f live cap head n).length ≤ 13*n+1 := by
  induction n generalizing head with
  | zero => simp [scanEvents]
  | succ n ih =>
    have recCost := ih (RingTidy.advanceHead cap head)
    rw [scanEvents]
    split
    · simp only [probeEvents,List.length_append,List.length_cons,List.length_nil];omega
    · unfold retireEvents
      split <;> simp only [probeEvents,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem tidyCost (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :
    (tidyTrace b r n m .linuxRV).length ≤ 13*n+15 := by
  have recCost := tidyScanCost (b.child .tidy) (recordBase b r) (recordLive b r m) r.capacity r.head n
  simp only [tidyTrace,List.length_append,List.length_cons,List.length_nil]
  omega

end Quic.OnLossTimer.RISCV64
