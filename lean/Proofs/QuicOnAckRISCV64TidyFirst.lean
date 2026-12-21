import Proofs.QuicOnAckRISCV64TidyEntry
import Expected.QuicRingTidyRVTrace

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.Baseline (Region)
theorem tidyHit {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have addr := Quic.HeapAlloc.Registered.offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [Region.Contains,addr]
  omega

open Quic.RingTidy.RISCV64 (Call Fetched executePrefix executeScan executeSuffix event prefixEvents scanEvents suffixEvents probeEvents retireEvents)
open Quic.DetectLoss.Registered (Ring)

abbrev TidyLog := List RingTidy.RISCV64.TraceEvent

def tidyRaw (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ steps, (tidyCall a s).run.run s = .ok (some steps) t

def tidyTrace (b : Buffers) (r : DetectLoss.Registered.Ring) (n : Nat) (m : Bytes) (_p : Profile) : TidyLog :=
  let base := b.child .tidy
  let ptr := b.connection + 2200
  [event base 0 (some (ptr + 0, 8)) none,
   event base 2 (some (ptr + 8, 8)) none, event base 4 (some (ptr + 16, 8)) none] ++
  scanEvents base (recordBase b r) (recordLive b r m) r.capacity r.head n ++
  [event base 34 none (some (ptr + 8, 8)), event base 36 none (some (ptr + 16, 8)),
   event base 38 none none, event base 40 none none]

def tidyReturn (a : Invocation) (ret : Address) (es : TidyLog) (s t : RAMMachine) : Prop :=
  let c := tidyCall a s
  tidyRaw a s t ∧ t.regs.get? .PC = some ret ∧
  (∀ e ∈ es, e.1 ≠ ret) ∧
  es = prefixEvents c ++ c.scanEvents ++ suffixEvents c ∧
  ∃ u, Fetched c.base executePrefix (prefixEvents c) s c.prefix ∧
    Fetched c.base executeScan c.scanEvents c.prefix u ∧
    Fetched c.base executeSuffix (suffixEvents c) u t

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

theorem TidyStart.trace (h : TidyStart a r n m slots s) (e : Loaded l a) :
    let c := tidyCall a s
    prefixEvents c ++ c.scanEvents ++ suffixEvents c = tidyTrace a.b r n m .linuxRV := by
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  dsimp only
  rw [Call.scanEvents,prefixEvents,suffixEvents,cap,hd,num,h.pointers.1,h.pointers.2.1]
  change _ ++ scanEvents _ _ (RingTidy.RISCV64.mappedLive (mapping a s) _) _ _ _ ++ _ = _
  rw [tidyScanEq _ _ _ _ _ _ _ (h.shape.start h.nonempty) (h.recordBit e)]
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


theorem tidyFirst (e : Loaded l a) (z : TidyEnv a) (ev : REvent)
    (hit : ev ∈ tidyTrace a.b r n m .linuxRV) : ev.1 ≠ resume a.b .tidy := by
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
  have atCode := tidyHit z.valid (i := (ev.1 - a.b.child .tidy).toNat) hi
  change (tidyCode a.b).Contains (a.b.child .tidy + BitVec.ofNat 64 _) at atCode
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel,eq] at atCode
  exact z.separate _ (e.geometry.site (d := 656) (by change 656 < 752;decide)) atCode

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

end Quic.OnAck.RISCV64
