import Proofs.QuicCryptoUnackedARM64Records
import Proofs.QuicCryptoUnackedReference

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def recordAdvanceTrace (base : Address) : List Access :=
  [idle base 31, idle base 32, idle base 33, idle base 34, idle base 35]

theorem advanceRecord {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 31) {b : Layout} {slots : Nat → Record}
    (well : WellFormed b slots) {j : Nat} (hj : j < b.count)
    {best : UInt64} (r : RingRegs s b j best) :
    ∃ t, Walk base stop (recordAdvanceTrace base) s t ∧ Ready base stop t ∧
      t.pc = site base (if j+1 = b.count then 36 else 13) ∧ t.mem = s.mem ∧
      RingRegs t b (j+1) best ∧ preserved s t := by
  let next := address (b.slot j) recordSize
  let s1 := put base 32 s 9 next
  let s2 := flags base 33 s1 (compareFlags next (ringEnd b))
  let s3 := put base 34 s2 9 (b.slot (j+1))
  let oldCount := BitVec.ofNat 64 (b.count-j)
  let counter := put base 35 s3 6 (BitVec.ofNat 64 (b.count-(j+1)))
  let s4 := flags base 35 counter (compareFlags oldCount 1)
  let t := advanceTo base (if j+1 = b.count then 36 else 13) s4
  have p31 : Walk base stop [idle base 31] s s1 := by
    have addr : reg s 9 + (128#12).zeroExtend 64 = next := r.cursor ▸ rfl
    simpa only [addr] using stepAddImm (i := 31) (d := 9) (r := 9)
      (n := 128#12) (by decide) rfl ready pc
  have r1 : Ready base stop s1 := ready.put ..
  have r2 : Ready base stop s2 := r1.flags ..
  have r3 : Ready base stop s3 := r2.put ..
  have p32 : Walk base stop [idle base 32] s1 s2 := by
    have cur : reg s1 9 = next := by simp [s1]
    have last : reg s1 8 = ringEnd b := by simp [s1]; exact r.finish
    simpa only [cur, last] using stepCmp (s := s1) (i := 32) (a := 9) (b := 8)
      (by decide) rfl r1 (pc_put ..)
  have p33 : Walk base stop [idle base 33] s2 s3 := by
    have ptr : reg s2 9 = next := by simp [s2, s1]
    have first : reg s2 7 = b.ring := by simp [s2, s1]; exact r.start
    have cond : ConditionHolds .EQ s2.pstate = decide (next = ringEnd b) :=
      compareZero next (ringEnd b)
    have update : (if ConditionHolds .EQ s2.pstate then reg s2 7 else reg s2 9) =
        b.slot (j+1) := by
      rw [first, ptr, cond]
      simpa [next, ringEnd] using slot_successor well hj
    simpa only [update] using stepSelect (s := s2) (i := 33) (d := 9) (a := 7)
      (b := 9) (cc := .EQ) (by decide) rfl r2 (pc_flags ..)
  have old : reg s3 6 = oldCount := by simp [s3, s2, s1]; exact r.remaining
  have decrement : reg s3 6 - 1 = BitVec.ofNat 64 (b.count-(j+1)) := by
    have succ : b.count-j = (b.count-(j+1)) + 1 := by omega
    rw [old]
    unfold oldCount
    rw [succ, BitVec.ofNat_add]
    bv_omega
  have p34 : Walk base stop [idle base 34] s3 s4 := by
    have raw := stepSubtract (s := s3) (i := 34) (d := 6) (by decide) rfl r3 (pc_put ..)
    rw [decrement, old] at raw
    exact raw
  have r4 : Ready base stop s4 := r3.put .. |>.flags ..
  have p35 : Walk base stop [idle base 35] s4 t := by
    have iffOne : oldCount = 1#64 ↔ j + 1 = b.count := by
      have limit : b.count-j < 2^64 := by
        have count := well.countInRange
        have cap := well.capacityLimit
        omega
      rw [BitVec.toNat_eq]
      simp [oldCount, Nat.mod_eq_of_lt limit]
      omega
    have cond : ConditionHolds .NE s4.pstate = !decide (j + 1 = b.count) := by
      change (!(compareFlags oldCount 1).z) = _
      rw [compareZero]
      simp [iffOne]
    have raw := stepCond (s := s4) (i := 35) (j := 13) (cc := .NE) (delta := -88)
      (by decide) rfl rfl r4 (pc_flags ..)
    rw [cond] at raw
    by_cases finish : j+1 = b.count <;> simpa [finish, t] using raw
  refine ⟨t, p31.append (p32.append (p33.append (p34.append p35))), r4.advanceTo _,
    rfl, rfl, ?_, ?_⟩
  · constructor <;> simp [t, s4, counter, s3, s2, s1] <;>
      first | exact r.result | exact r.space | exact r.best | exact r.start | exact r.finish | rfl
  · apply preserved_trans (preserved_put base 32 s 9 _ (by decide))
    apply preserved_trans (preserved_flags base 33 s1 _)
    apply preserved_trans (preserved_put base 34 s2 9 _ (by decide))
    apply preserved_trans (preserved_put base 35 s3 6 _ (by decide))
    apply preserved_trans (preserved_flags base 35 counter _)
    exact preserved_advanceTo ..

def recordsTrace (base : Address) (b : Layout) : Nat → List RecordShape → List Access
  | _, [] => []
  | j, shape :: rest =>
    recordTrace base b j shape ++ recordAdvanceTrace base ++ recordsTrace base b (j+1) rest

theorem scanRecords {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) (rest : List Record) {j : Nat}
    (atIndex : (occupied call.layout.head call.layout.count call.layout.capacity call.slots).drop j = rest)
    (inRange : j ≤ call.layout.count)
    {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry (if j = call.layout.count then 36 else 13))
    (mem : s.mem = call.machine.mem) {best : UInt64} (r : RingRegs s call.layout j best) :
    let b := call.layout
    ∃ t, Walk l.actualEntry (returnPC l)
        (recordsTrace l.actualEntry b j (rest.map (recordShape b.space))) s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 36 ∧ t.mem = s.mem ∧
      RingRegs t b b.count (rest.foldl (recordMin b.space) best) ∧ preserved s t := by
  let b := call.layout
  let all := occupied b.head b.count b.capacity call.slots
  have allLength : all.length = b.count := occupied_length ..
  change all.drop j = rest at atIndex
  change j ≤ b.count at inRange
  change s.pc = site l.actualEntry (if j = b.count then 36 else 13) at pc
  induction rest generalizing j s best with
  | nil =>
    have length_zero := congrArg List.length atIndex
    rw [List.length_drop, allLength, List.length_nil] at length_zero
    have eq : j = b.count := by omega
    have after : s.pc = site l.actualEntry 36 := by simpa [eq] using pc
    exact ⟨s, .nil _, ready, after, rfl, (eq ▸ r), preserved_refl _⟩
  | cons packet rest ih =>
    have len := congrArg List.length atIndex
    rw [List.length_drop, allLength, List.length_cons] at len
    have more : j < b.count := by omega
    have inside : j < all.length := allLength ▸ more
    have someRecord := atIndex
    rw [List.drop_eq_getElem_cons inside, occupied_get] at someRecord
    obtain ⟨rfl, remaining⟩ := List.cons.inj someRecord
    have at13 : s.pc = site l.actualEntry 13 := by
      simpa [show j ≠ b.count from by omega] using pc
    obtain ⟨m, check, rdy, at31, noStore, rr, ab⟩ := inspectRecord h ready at13 mem r more
    obtain ⟨next, move, rdyNext, pcNext, memNext, rrNext, abiNext⟩ :=
      advanceRecord rdy at31 h.wellFormed more rr
    obtain ⟨t, trace, ok, stop, memEnd, rout, abiTail⟩ :=
      ih (atIndex := remaining) (inRange := by omega) (ready := rdyNext)
        (pc := pcNext) (mem := memNext.trans (noStore.trans mem)) (r := rrNext)
    exact ⟨t, (check.append move).append trace, ok, stop,
      memEnd.trans (memNext.trans noStore), rout, preserved_trans ab (preserved_trans abiNext abiTail)⟩

end Quic.CryptoUnacked.ARM64
