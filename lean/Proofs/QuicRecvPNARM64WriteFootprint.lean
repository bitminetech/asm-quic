import Proofs.QuicRecvPNARM64Refines
import Proofs.QuicRecvPNARM64HelperBounds

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

def WriteFootprint (os : OS) (s : Guest) (count : Nat) (seen countWord : Bool) (e : Access) : Prop :=
  match e.write with
  | none => True
  | some (a, n) => Fits (localStack os.profile s.machine.sp) a n ∨
      (seen = true ∧ Fits s.layout.seenRegion a n) ∨
      (countWord = true ∧ Fits (countRegion s.layout) a n) ∨
      (0 < count ∧ Fits (rangeRegion s.layout count) a n)

def WritesIn (os : OS) (s : Guest) (count : Nat) (seen countWord : Bool) (es : List Access) : Prop :=
  ∀ e ∈ es, WriteFootprint os s count seen countWord e

theorem writesAppend {os : OS} {s : Guest} {n : Nat} {d c : Bool} {es fs : List Access} :
    WritesIn os s n d c (es ++ fs) ↔ WritesIn os s n d c es ∧ WritesIn os s n d c fs := by
  simp only [WritesIn, List.mem_append, or_imp, forall_and]

theorem writesCons {os : OS} {s : Guest} {n : Nat} {d c : Bool} {e : Access} {es : List Access} :
    WritesIn os s n d c (e :: es) ↔ WriteFootprint os s n d c e ∧ WritesIn os s n d c es := by
  simp only [WritesIn, List.mem_cons, or_imp, forall_and]
  exact ⟨fun h => ⟨h.1 e rfl, h.2⟩, fun h => ⟨fun _ eq => eq ▸ h.1, h.2⟩⟩

theorem writesEmpty (os : OS) (s : Guest) (n : Nat) (d c : Bool) : WritesIn os s n d c [] := by
  simp [WritesIn]

theorem writesPlain (os : OS) (s : Guest) (n : Nat) (d c : Bool) (base : Address) (off : Nat) :
    WriteFootprint os s n d c (plain base off) := trivial

private theorem writesLocal {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (offset width : Nat) (positive : 0 < width)
    (fit : offset + width ≤ 112) {n : Nat} {d c : Bool} {e : Access}
    (write : e.write = some (addr (localStack os.profile s.machine.sp).base offset, width)) :
    WriteFootprint os s n d c e := by
  unfold WriteFootprint
  rw [write]
  exact Or.inl (stackPayloadFits loaded.geom positive (by rw [frameBytes]; exact fit))

private theorem writesSeen {os : OS} {s : Guest} {n : Nat} {c : Bool} {e : Access}
    (write : e.write = some (s.layout.seen.base, 8)) : WriteFootprint os s n true c e := by
  unfold WriteFootprint
  rw [write]
  exact Or.inr (Or.inl ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩)

private theorem writesCount {os : OS} {s : Guest} {n : Nat} {d : Bool} {e : Access}
    (write : e.write = some (s.layout.space.base + 72, 8)) : WriteFootprint os s n d true e := by
  unfold WriteFootprint
  rw [write]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩))

private theorem writesSlot {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {n i k : Nat} (lim : n ≤ capacity) (active : i < n) (within : k+8 ≤ 16)
    {d c : Bool} {e : Access} (write : e.write = some (addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i) k, 8)) :
    WriteFootprint os s n d c e := by
  unfold WriteFootprint
  rw [write]
  exact Or.inr (Or.inr (Or.inr ⟨by omega, rangeSpan loaded lim active within (by decide)⟩))

theorem startWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (n : Nat) (d c : Bool) : WritesIn os s n d c (baseEvents l s) := by
  unfold baseEvents entryEvents prologueEvents bodyStartEvents
  simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_true, true_and]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial, trivial⟩, ?_⟩
  · exact writesLocal loaded 0 16 (by decide) (by decide) rfl
  · exact writesLocal loaded 16 16 (by decide) (by decide) rfl
  · exact writesLocal loaded 32 16 (by decide) (by decide) rfl
  · exact writesLocal loaded 48 16 (by decide) (by decide) rfl
  · exact writesLocal loaded 64 16 (by decide) (by decide) rfl
  · exact writesLocal loaded 80 16 (by decide) (by decide) rfl
  · split <;> simp only [writesPlain, writesCons, writesEmpty, and_self]

theorem returnWrites (os : OS) (s : Guest) (base fp : Address) (n : Nat) (d c : Bool) :
    WritesIn os s n d c (epilogueEvents base fp) := by
  simp [epilogueEvents, writesCons, writesEmpty, WriteFootprint, pairRead, plain]

theorem publishWrites (os : OS) (s : Guest) (base : Address) (n : Nat) (duplicate c : Bool) :
    WritesIn os s n true c (publishEvents base s.layout.seen.base duplicate) := by
  cases duplicate <;> simp [publishEvents, writesCons, writesPlain, writesEmpty] <;>
    exact writesSeen rfl

theorem scanWrites {os : OS} {l : Load os.profile} {s : Guest} (n : Nat) (d c : Bool) :
    WritesIn os s n d c (recvWalkEvents l s) := by
  have entire (i : Nat) (rs : List (Word × Word)) :
      WritesIn os s n d c (walkEvents l.actualEntry (s.layout.space.base + 80) (machinePacket s) i rs) := by
    induction rs generalizing i with
    | nil => simp [walkEvents, writesCons, writesPlain, writesEmpty]
    | cons pair rest ih =>
      rcases pair with ⟨lo, hi⟩
      simp only [walkEvents, writesAppend]
      constructor
      · unfold iterationEvents walkTests
        simp only [writesAppend, writesCons, writesEmpty, true_and, WriteFootprint, pairRead, plain, and_true]
        split
        · simp [writesCons, writesEmpty, WriteFootprint]
        · split <;> simp [writesCons, writesEmpty, WriteFootprint]
      · split
        · simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_self, true_and]
          exact ih _
        · exact writesEmpty _ _ _ _ _
  exact entire _ _

private theorem insertLoopWrites {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (base : Address) {n : Nat} (lim : n ≤ capacity)
    (cursor fuel : Nat) (size : fuel ≤ cursor) (fits : cursor < n) :
    WritesIn os s n true true ((Quic.RangeInsert.ARM64.loopTrace base s.layout.space.base cursor fuel).map insertAccess) := by
  induction fuel generalizing cursor with
  | zero => exact writesEmpty _ _ _ _ _
  | succ fuel ih =>
    simp only [Quic.RangeInsert.ARM64.loopTrace, List.map_append, writesAppend]
    refine ⟨?_, ih _ (by omega) (by omega)⟩
    simp only [Quic.RangeInsert.ARM64.iterationTrace, Quic.RangeInsert.ARM64.event, insertAccess,
      List.map_cons, List.map_nil, writesCons, writesEmpty, WriteFootprint, true_and, and_true]
    refine ⟨?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by
        simpa [addr] using rangeSpan loaded lim fits (off := 0) (n := 8) (by decide) (by decide)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, rangeSpan loaded lim fits (off := 8) (n := 8) (by decide) (by decide)⟩))


private theorem removeLoopWrites {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (base : Address) {n : Nat} (lim : n ≤ capacity)
    (cursor fuel : Nat) (fits : cursor + fuel ≤ n) :
    WritesIn os s n true true ((Quic.RangeRemove.ARM64.loopTrace base s.layout.space.base cursor fuel).map removeAccess) := by
  induction fuel generalizing cursor with
  | zero => exact writesEmpty _ _ _ _ _
  | succ fuel ih =>
    change WritesIn os s n true true ((Quic.RangeRemove.ARM64.iterationTrace base
      (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (cursor+1)) ++
        Quic.RangeRemove.ARM64.loopTrace base s.layout.space.base (cursor+1) fuel).map removeAccess)
    simp only [List.map_append, writesAppend]
    refine ⟨?_, ih _ (by omega)⟩
    have location : Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (cursor+1) =
        Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base cursor + 16#64 := by
      unfold Quic.RangeInsert.ARM64.rangeAddr
      rw [Nat.mul_add, BitVec.ofNat_add]
      simp only [BitVec.add_assoc]
    have lo : Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (cursor+1) - (16 : Word) =
        addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base cursor) 0 := by
      rw [location]
      unfold addr
      bv_omega
    have hi : Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (cursor+1) - (8 : Word) =
        addr (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base cursor) 8 := by
      rw [location]; unfold addr; bv_omega
    simp only [Quic.RangeRemove.ARM64.iterationTrace, Quic.RangeRemove.ARM64.event, removeAccess,
      List.map_cons, List.map_nil, writesCons, writesEmpty, WriteFootprint, true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [lo]
      exact Or.inr (Or.inr (Or.inr ⟨by omega,
        rangeSpan loaded lim (i := cursor) (off := 0) (n := 8) (by omega) (by decide) (by decide)⟩))
    · rw [hi]
      exact Or.inr (Or.inr (Or.inr ⟨by omega,
        rangeSpan loaded lim (i := cursor) (off := 8) (n := 8) (by omega) (by decide) (by decide)⟩))

private theorem insertCursorBound (count : Word) (legal : count.toNat ≤ 12) :
    (if count.toNat < 12 then count else count - 1).toNat < min (count.toNat + 1) capacity := by
  split
  · unfold capacity
    omega
  · have one : (1#64).toNat ≤ count.toNat := by change 1 ≤ _; omega
    change (count - 1#64).toNat < min (count.toNat + 1) capacity
    rw [BitVec.toNat_sub_of_le one]
    change count.toNat - 1 < min (count.toNat + 1) capacity
    unfold capacity
    omega

theorem insertWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) (index : Nat) {n : Nat}
    (limit : n ≤ capacity) (size : min ((machineCount s).toNat + 1) capacity ≤ n) :
    WritesIn os s n true true (insertTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
      (machineCount s) index) := by
  unfold insertTrace
  simp only [insertMarshalEvents, writesAppend, writesCons, writesEmpty, writesPlain, true_and, and_true]
  refine ⟨⟨writesLocal loaded 96 8 (by decide) (by decide) rfl,
    writesLocal loaded 104 8 (by decide) (by decide) rfl⟩, ?_⟩
  let fp := (localStack os.profile s.machine.sp).base
  have entry : WritesIn os s n true true
      ((Insert.entryTrace (Linked.insertEntry l) s.layout.space.base (addr fp 96) (addr fp 104)
        (machineCount s) index).map insertAccess) := by
    unfold Insert.entryTrace
    simp only [List.map_append, List.map_cons, List.map_nil, writesAppend, writesCons, writesEmpty,
      Quic.RangeInsert.ARM64.event, insertAccess, WriteFootprint, true_and, and_true]
    split <;> simp only [List.map_append, List.map_cons, List.map_nil, writesAppend, writesCons, writesEmpty,
      insertAccess, WriteFootprint, true_and, and_true]
    split <;> simp only [List.map_append, List.map_cons, List.map_nil, writesAppend, writesCons, writesEmpty,
      insertAccess, WriteFootprint, true_and, and_true]
    split <;> simp only [List.map_append, List.map_cons, List.map_nil, writesAppend, writesCons, writesEmpty,
      insertAccess, WriteFootprint, true_and, and_true]
    split <;> simp [List.map_cons, List.map_nil, insertAccess, WriteFootprint, writesCons, writesEmpty]
  unfold Insert.trace
  dsimp only
  split
  · rename_i active
    simp only [List.map_append, writesAppend]
    have cursor := insertCursorBound (machineCount s) legal
    refine ⟨⟨entry, insertLoopWrites loaded _ limit _ _ (Nat.sub_le _ _) (by omega)⟩, ?_⟩
    have fits : index < n := by
      have bounded := active.2
      change index ≤ (machineCount s).toNat ∧ index < 12 at bounded
      unfold capacity at size
      omega
    simp only [Quic.RangeInsert.ARM64.exitTrace, List.map_cons, List.map_nil,
      Quic.RangeInsert.ARM64.event, insertAccess, writesCons, writesEmpty, WriteFootprint, true_and, and_true]
    refine ⟨Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)), Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)),
      Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))⟩
    · simpa [addr] using rangeSpan loaded limit fits (off := 0) (n := 8) (by decide) (by decide)
    · exact rangeSpan loaded limit fits (off := 8) (n := 8) (by decide) (by decide)
  · exact entry

theorem removeWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (index : Nat) {n : Nat} (limit : n ≤ capacity) (size : (machineCount s).toNat ≤ n) :
    WritesIn os s n true true (removeTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
      (machineCount s).toNat index) := by
  unfold removeTrace
  simp only [removeMarshalEvents, writesAppend, writesCons, writesEmpty, writesPlain, true_and, and_true]
  refine ⟨writesLocal loaded 96 8 (by decide) (by decide) rfl, ?_⟩
  let fp := (localStack os.profile s.machine.sp).base
  have entry : WritesIn os s n true true
      ((Remove.entryTrace (Linked.removeEntry l) s.layout.space.base (addr fp 96)
        (machineCount s).toNat index).map removeAccess) := by
    unfold Remove.entryTrace
    simp only [List.map_append, List.map_cons, List.map_nil, writesAppend, writesCons, writesEmpty,
      Quic.RangeRemove.ARM64.event, removeAccess, WriteFootprint, true_and, and_true]
    split
    · simp [Quic.RangeRemove.ARM64.rejectTrace, Quic.RangeRemove.ARM64.event, removeAccess,
        WriteFootprint, writesCons, writesEmpty]
    · split <;> simp [Quic.RangeRemove.ARM64.rejectTrace, Quic.RangeRemove.ARM64.event, removeAccess,
        WriteFootprint, writesCons, writesEmpty]
  unfold Remove.trace
  dsimp only
  split
  · rename_i active
    simp only [List.map_append, writesAppend]
    refine ⟨⟨entry, removeLoopWrites loaded _ limit _ _ (by have := active.2; omega)⟩, ?_⟩
    simp only [Quic.RangeRemove.ARM64.exitTrace, List.map_cons, List.map_nil,
      Quic.RangeRemove.ARM64.event, removeAccess, writesCons, writesEmpty, WriteFootprint, true_and, and_true]
    exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
  · exact entry

theorem lowerWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {i n : Nat} (inside : i < (machineCount s).toNat) (limit : n ≤ capacity)
    (size : (machineCount s).toNat ≤ n) : WritesIn os s n true true (lowerTrace l s i) := by
  have write (pc : Address) : WriteFootprint os s n true true
      (storedWord pc (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i)) :=
    writesSlot loaded limit (show i < n by omega) (k := 0) (by decide) (by simp [storedWord, addr])
  unfold lowerTrace
  dsimp only
  split
  · simp only [writesCons, writesPlain, writesEmpty, and_true]
    exact write _
  · split
    · simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_true]
      exact ⟨⟨⟨write _, trivial⟩, write _⟩, removeWrites loaded _ limit size⟩
    · simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_true]
      exact ⟨write _, trivial⟩

def writeBudget (s : Guest) : Nat :=
  max (machineCount s).toNat (selectedRanges s).length

theorem routeWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) : WritesIn os s (writeBudget s) true true (routeTrace l s) := by
  have cap : writeBudget s ≤ capacity := by
    unfold writeBudget selectedRanges
    rw [List.length_take]
    unfold capacity
    omega
  have count : (machineCount s).toNat ≤ writeBudget s := Nat.le_max_left _ _
  have bounds := planBounds s
  have insertLen (i : Nat) (inIdx : i ≤ (machineRanges s).length)
      (act : fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) = .insert i) :
      min ((machineCount s).toNat + 1) capacity ≤ writeBudget s := by
    have len : (selectedRanges s).length = min ((machineCount s).toNat + 1) capacity := by
      unfold selectedRanges
      rw [act, ← rangeLength s]
      exact insertRangesLength _ _ _ inIdx
    exact len ▸ Nat.le_max_right _ _
  unfold routeTrace
  split
  · rename_i action
    simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_true, true_and]
    exact insertWrites loaded legal _ cap (insertLen _ (Nat.le_refl _) (selectAtLast action))
  · rename_i action
    simp only [writesAppend, writesCons, writesPlain, writesEmpty, and_true, true_and]
    have active := bounds.2 (by rw [action]; decide)
    have select :
        fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) = .insert (recvPlan s).1 := by
      change fromPlan _ _ ((recvPlan s).1, (recvPlan s).2) = _
      rw [action]
      rfl
    exact insertWrites loaded legal _ cap (insertLen _ (Nat.le_of_lt active) select)
  · rename_i action
    simp only [writesCons, writesEmpty, writesPlain, and_true]
    have active := bounds.2 (by rw [action]; decide)
    rw [rangeLength] at active
    exact writesSlot loaded cap (show (recvPlan s).1 < writeBudget s by omega) (k := 8) (by decide) rfl
  · rename_i action
    have active := bounds.2 (by rw [action]; decide)
    rw [rangeLength] at active
    exact lowerWrites loaded active cap count
  · exact writesEmpty _ _ _ _ _
  · exact writesEmpty _ _ _ _ _

theorem writtenInside {os : OS} {s : Guest} {n : Nat} {d c : Bool} {es : List Access}
    (foot : WritesIn os s n d c es) {a : Address} (write : WrittenBy es a)
    (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    (d = true ∧ s.layout.seenRegion.Contains a) ∨
    (c = true ∧ (countRegion s.layout).Contains a) ∨ (0 < n ∧ (rangeRegion s.layout n).Contains a) := by
  obtain ⟨e, mem, p, size, wrote, loc⟩ := write
  have walk := foot e mem
  rw [WriteFootprint, wrote] at walk
  have inside {r : Region} (fit : Fits r p size) : r.Contains a :=
    ⟨Nat.le_trans fit.1 loc.1, Nat.lt_of_lt_of_le loc.2 fit.2⟩
  rcases walk with stack | ⟨od, out⟩ | ⟨cd, ct⟩ | ⟨pos, slots⟩
  · exact False.elim (outside (inside stack))
  · exact Or.inl ⟨od, inside out⟩
  · exact Or.inr (Or.inl ⟨cd, inside ct⟩)
  · exact Or.inr (Or.inr ⟨pos, inside slots⟩)

theorem invalidWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {es cs t} (run : (model os).run l s es cs t) (bad : 12 < (machineCount s).toNat) :
    WritesIn os s 0 false false es := by
  rw [(invalidTrace loaded run bad).1]
  simp only [returnEvents, writesAppend, writesCons, writesPlain, writesEmpty, and_true]
  exact ⟨startWrites loaded _ _ _, returnWrites _ _ _ _ _ _ _⟩

theorem duplicateWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {es cs t} (run : (model os).run l s es cs t) (legal : (machineCount s).toNat ≤ 12)
    (dup : (recvPlan s).2 = .duplicate) : WritesIn os s 0 true false es := by
  rw [(duplicateTrace loaded run legal dup).1]
  simp only [returnEvents, writesAppend]
  exact ⟨⟨⟨startWrites loaded _ _ _, scanWrites _ _ _⟩,
    publishWrites _ _ _ _ true _⟩, returnWrites _ _ _ _ _ _ _⟩

theorem legalWrites {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {es cs t} (run : (model os).run l s es cs t) (legal : (machineCount s).toNat ≤ 12) :
    WritesIn os s (writeBudget s) true true es := by
  obtain ⟨_, _, _, actual, _, _, _, _, _, _, suffix, _⟩ := legalExecution loaded legal
  rw [(deterministic run.2.2 actual).1, suffix, legalSuffix]
  simp only [writesAppend]
  exact ⟨⟨startWrites loaded _ _ _, scanWrites _ _ _⟩,
    ⟨⟨routeWrites loaded legal, publishWrites _ _ _ _ _ _⟩, returnWrites _ _ _ _ _ _ _⟩⟩

end Quic.RecvPN.ARM64
