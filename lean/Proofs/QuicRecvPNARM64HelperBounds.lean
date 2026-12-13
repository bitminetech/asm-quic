import Proofs.QuicRecvPNARM64DataBounds

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

private theorem rangeAdvance (space : Address) (i : Nat) :
    Quic.RangeInsert.ARM64.rangeAddr space (i+1) =
      Quic.RangeInsert.ARM64.rangeAddr space i + 16#64 := by
  unfold Quic.RangeInsert.ARM64.rangeAddr
  rw [Nat.mul_add, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]

private theorem priorRange (space : Address) {i : Nat} (nonzero : 0 < i) :
    let a := Quic.RangeInsert.ARM64.rangeAddr space i
    let p := Quic.RangeInsert.ARM64.rangeAddr space (i-1)
    a - (16 : Word) = p ∧ a - (8 : Word) = p + (8 : Word) := by
  have e : Quic.RangeInsert.ARM64.rangeAddr space i =
      Quic.RangeInsert.ARM64.rangeAddr space (i-1) + 16#64 := by
    have index : i-1+1 = i := by omega
    have advance := rangeAdvance space (i-1)
    rw [index] at advance
    exact advance
  dsimp only
  rw [e]
  constructor <;> bv_omega

private theorem insertLoopAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (base : Address) (legal : (machineCount s).toNat ≤ 12)
    (cursor fuel : Nat) (size : fuel ≤ cursor)
    (fits : cursor ≤ (machineCount s).toNat ∧ cursor < 12) :
    DataAllowedOn os s ((Quic.RangeInsert.ARM64.loopTrace base s.layout.space.base cursor fuel).map insertAccess) := by
  induction fuel generalizing cursor with
  | zero => exact dataEmpty _ _
  | succ fuel ih =>
    simp only [Quic.RangeInsert.ARM64.loopTrace, List.map_append, dataAppend]
    have before := priorRange s.layout.space.base (show 0 < cursor by omega)
    have lowRead := rangeRead loaded legal (i := cursor-1) (off := 0) (n := 8) (by omega) (by decide) (by decide)
    have highRead := rangeRead loaded legal (i := cursor-1) (off := 8) (n := 8) (by omega) (by decide) (by decide)
    have lowWrite := rangeWrite loaded (i := cursor) (off := 0) (n := 8) fits.2 (by decide) (by decide)
    have highWrite := rangeWrite loaded (i := cursor) (off := 8) (n := 8) fits.2 (by decide) (by decide)
    refine ⟨?_, ih _ (by omega) ⟨by omega, by omega⟩⟩
    simp only [Quic.RangeInsert.ARM64.iterationTrace, Quic.RangeInsert.ARM64.event, insertAccess,
      List.map_cons, List.map_nil, dataCons, dataEmpty, DataAllowed, and_true, true_and, before.1, before.2]
    exact ⟨by simpa [addr] using lowRead, highRead, by simpa [addr] using lowWrite, highWrite⟩

private theorem removeLoopAllowed {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (base : Address) (legal : (machineCount s).toNat ≤ 12)
    (cursor fuel : Nat) (fits : cursor + fuel < (machineCount s).toNat) :
    DataAllowedOn os s ((Quic.RangeRemove.ARM64.loopTrace base s.layout.space.base cursor fuel).map removeAccess) := by
  induction fuel generalizing cursor with
  | zero => exact dataEmpty _ _
  | succ fuel ih =>
    change DataAllowedOn os s ((Quic.RangeRemove.ARM64.iterationTrace base
      (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (cursor+1)) ++
        Quic.RangeRemove.ARM64.loopTrace base s.layout.space.base (cursor+1) fuel).map removeAccess)
    simp only [List.map_append, dataAppend]
    have before := priorRange s.layout.space.base (show 0 < cursor+1 by omega)
    have lowRead := rangeRead loaded legal (i := cursor+1) (off := 0) (n := 8) (by omega) (by decide) (by decide)
    have highRead := rangeRead loaded legal (i := cursor+1) (off := 8) (n := 8) (by omega) (by decide) (by decide)
    have lowWrite := rangeWrite loaded (i := cursor) (off := 0) (n := 8) (by unfold capacity; omega)
      (by decide) (by decide)
    have highWrite := rangeWrite loaded (i := cursor) (off := 8) (n := 8) (by unfold capacity; omega)
      (by decide) (by decide)
    refine ⟨?_, ih _ (by omega)⟩
    simp only [Quic.RangeRemove.ARM64.iterationTrace, Quic.RangeRemove.ARM64.event, removeAccess,
      List.map_cons, List.map_nil, dataCons, dataEmpty, DataAllowed, and_true, true_and, before.1, before.2,
      Nat.add_sub_cancel]
    exact ⟨by simpa [addr] using lowRead, highRead, by simpa [addr] using lowWrite, highWrite⟩

private theorem adjustedBound (count : Word) (legal : count.toNat ≤ 12) :
    let cursor := (if count.toNat < 12 then count else count - 1).toNat
    cursor ≤ count.toNat ∧ cursor < 12 := by
  dsimp only
  split
  · rename_i fits
    exact ⟨Nat.le_refl _, fits⟩
  · rename_i full
    have bound : (1#64).toNat ≤ count.toNat := by change 1 ≤ _; omega
    change ((count - 1#64).toNat ≤ count.toNat) ∧ (count - 1#64).toNat < 12
    rw [BitVec.toNat_sub_of_le bound]
    change count.toNat - 1 ≤ count.toNat ∧ count.toNat - 1 < 12
    omega

theorem insertAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) (index : Nat) :
    DataAllowedOn os s (insertTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
      (machineCount s) index) := by
  unfold insertTrace
  simp only [insertMarshalEvents, dataAppend, dataCons, dataEmpty, dataPlain, true_and, and_true]
  have iWrite := dataWrite8 (os := os) (s := s) (addr l.actualEntry 200)
    (stackWrite loaded 96 8 (by decide) (by decide))
  have pWrite := dataWrite8 (os := os) (s := s) (addr l.actualEntry 204)
    (stackWrite loaded 104 8 (by decide) (by decide))
  refine ⟨⟨iWrite, pWrite⟩, ?_⟩
  let fp := (localStack os.profile s.machine.sp).base
  have entryAllowed : DataAllowedOn os s
      ((Insert.entryTrace (Linked.insertEntry l) s.layout.space.base (addr fp 96) (addr fp 104)
        (machineCount s) index).map insertAccess) := by
    unfold Insert.entryTrace
    have iRead := stackRead loaded 96 8 (by decide) (by decide)
    have pRead := stackRead loaded 104 8 (by decide) (by decide)
    have cRead := countRead os s
    simp only [List.map_append, List.map_cons, List.map_nil, dataAppend, dataCons, dataEmpty,
      Quic.RangeInsert.ARM64.event, insertAccess, DataAllowed, and_true]
    refine ⟨⟨cRead, iRead⟩, ?_⟩
    split <;> simp only [List.map_append, List.map_cons, List.map_nil,
      insertAccess, DataAllowed, dataAppend, dataCons, dataEmpty, and_true, true_and]
    split <;> simp only [List.map_append, List.map_cons, List.map_nil,
      insertAccess, DataAllowed, dataAppend, dataCons, dataEmpty, and_true, true_and]
    split <;> simp only [List.map_append, List.map_cons, List.map_nil,
      insertAccess, DataAllowed, dataAppend, dataCons, dataEmpty, and_true, true_and]
    refine ⟨?_, pRead⟩
    split <;> simp only [List.map_cons, List.map_nil, insertAccess,
      DataAllowed, dataCons, dataEmpty, and_true]
  unfold Insert.trace
  dsimp only
  split
  · rename_i active
    simp only [List.map_append, dataAppend]
    refine ⟨⟨entryAllowed, insertLoopAllowed loaded _ legal _ _ (Nat.sub_le _ _) (adjustedBound _ legal)⟩, ?_⟩
    have low := rangeWrite loaded (i := index) (off := 0) (n := 8) active.2.2 (by decide) (by decide)
    have high := rangeWrite loaded (i := index) (off := 8) (n := 8) active.2.2 (by decide) (by decide)
    simp only [Quic.RangeInsert.ARM64.exitTrace, List.map_cons, List.map_nil,
      Quic.RangeInsert.ARM64.event, insertAccess, dataCons, dataEmpty, DataAllowed, and_true, true_and]
    exact ⟨by simpa [addr] using low, high, countWrite os s⟩
  · exact entryAllowed

theorem removeAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) (index : Nat) :
    DataAllowedOn os s (removeTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
      (machineCount s).toNat index) := by
  unfold removeTrace
  simp only [removeMarshalEvents, dataAppend, dataCons, dataEmpty, dataPlain, true_and, and_true]
  have iWrite := dataWrite8 (os := os) (s := s) (addr l.actualEntry 144)
    (stackWrite loaded 96 8 (by decide) (by decide))
  refine ⟨iWrite, ?_⟩
  let fp := (localStack os.profile s.machine.sp).base
  have entryAllowed : DataAllowedOn os s
      ((Remove.entryTrace (Linked.removeEntry l) s.layout.space.base (addr fp 96)
        (machineCount s).toNat index).map removeAccess) := by
    unfold Remove.entryTrace
    have iRead := stackRead loaded 96 8 (by decide) (by decide)
    have cRead := countRead os s
    simp only [List.map_append, List.map_cons, List.map_nil, dataAppend, dataCons, dataEmpty,
      Quic.RangeRemove.ARM64.event, removeAccess, DataAllowed, and_true]
    refine ⟨⟨cRead, iRead⟩, ?_⟩
    split
    · simp [Quic.RangeRemove.ARM64.rejectTrace, Quic.RangeRemove.ARM64.event, removeAccess,
        DataAllowed, dataCons, dataEmpty]
    · split <;> simp [Quic.RangeRemove.ARM64.rejectTrace, Quic.RangeRemove.ARM64.event, removeAccess,
        DataAllowed, dataCons, dataEmpty]
  unfold Remove.trace
  dsimp only
  split
  · rename_i active
    simp only [List.map_append, dataAppend]
    refine ⟨⟨entryAllowed, removeLoopAllowed loaded _ legal _ _ (by have h := active.2; omega)⟩, ?_⟩
    simp only [Quic.RangeRemove.ARM64.exitTrace, List.map_cons, List.map_nil, Quic.RangeRemove.ARM64.event,
      removeAccess, dataCons, dataEmpty, DataAllowed, and_true, true_and]
    exact countWrite os s
  · exact entryAllowed

theorem lowerAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) {i : Nat} (inside : i < 12) :
    DataAllowedOn os s (lowerTrace l s i) := by
  have low := rangeWrite loaded (i := i) (off := 0) (n := 8) inside (by decide) (by decide)
  have lo : WriteAllowed os s (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i) 8 := by
    simpa [addr] using low
  unfold lowerTrace
  dsimp only
  split
  · simp only [dataCons, dataPlain, dataEmpty, and_true]
    exact dataWrite8 _ lo
  · rename_i active
    have two := rangeRead loaded legal (i := i+1) (off := 0) (n := 16) (by omega) (by decide) (by decide)
    have both : ReadAllowed os s (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1)) 16 := by
      simpa [addr] using two
    split
    · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true]
      exact ⟨⟨⟨dataWrite8 _ lo, dataRead16 _ _ both⟩, dataWrite8 _ lo⟩, removeAllowed loaded legal _⟩
    · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true]
      exact ⟨dataWrite8 _ lo, dataRead16 _ _ both⟩

theorem routeAllowed {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) : DataAllowedOn os s (routeTrace l s) := by
  have bounds := walkPlanBounds (machinePacket s) 0 ((machineRanges s).map rangeWords)
  change (recvPlan s).2 ≠ .advance ∧
    ((recvPlan s).2 ≠ .last → (recvPlan s).1 < 0 + ((machineRanges s).map rangeWords).length) at bounds
  rw [Nat.zero_add, List.length_map, rangeLength] at bounds
  unfold routeTrace
  split
  · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true, true_and]
    exact insertAllowed loaded legal _
  · simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true, true_and]
    exact insertAllowed loaded legal _
  · rename_i action
    have inside := bounds.2 (by rw [action]; decide)
    have high := rangeWrite loaded (i := (recvPlan s).1) (off := 8) (n := 8)
      (by unfold capacity; omega) (by decide) (by decide)
    simp only [dataCons, dataPlain, dataEmpty, and_true]
    exact dataWrite8 _ high
  · rename_i action
    have inside := bounds.2 (by rw [action]; decide)
    exact lowerAllowed loaded legal (by omega)
  · exact dataEmpty _ _
  · exact dataEmpty _ _

theorem executionDataBounds {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    DataAllowedOn os s es := by
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨_, _, _, actual, _, _, _, _, _, _, suffix, _⟩ := legalExecution loaded legal
    rw [(deterministic run.2.2 actual).1, suffix, legalSuffix]
    simp only [dataAppend]
    exact ⟨⟨startAllowed loaded, scanningAllowed loaded legal⟩,
      ⟨⟨routeAllowed loaded legal, publishingAllowed os s _ _⟩, returnAllowed loaded⟩⟩
  · rw [(invalidTrace loaded run (Nat.lt_of_not_ge legal)).1]
    simp only [dataAppend, dataCons, dataPlain, dataEmpty, and_true]
    exact ⟨startAllowed loaded, returnAllowed loaded⟩

theorem executionSafe (os : OS) : Safe (model os) := by
  intro l s es cs t loaded run
  refine ⟨loaded.borrow, ?_, executionStable loaded run⟩
  intro e member
  obtain ⟨allowedRead, allowedWrite⟩ := executionDataBounds loaded run e member
  refine ⟨executionFetchBounds loaded.geom run.2.2 e member, ?_, allowedWrite⟩
  cases read : e.read with
  | none => trivial
  | some pair =>
    rw [read] at allowedRead
    simpa [ReadAllowed, resultCount] using allowedRead

end Quic.RecvPN.ARM64
