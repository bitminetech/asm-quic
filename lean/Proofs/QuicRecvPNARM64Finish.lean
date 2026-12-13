import Proofs.QuicRecvPNARM64CallTrace

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure InBody {os : OS} (l : Load os.profile) (original : Guest) (q : State) : Prop where
  memory : Updates original (frameSavedMemory original.machine) q.mem
  stack : q.sp = (localStack os.profile original.machine.sp).base
  live : q.status = .Running
  output : w q 26 = original.layout.seen.base

private theorem stackBase (os : OS) (s : Guest) :
    (localStack os.profile s.machine.sp).base = s.machine.sp - 112 := by
  simp [localStack, stackRegion, frameBytes]

def insertEvents {os : OS} (l : Load os.profile) (fp : Address) (a : State) : List Access :=
  let linked := branchLink a (Linked.insertEntry l)
  insertMarshalEvents l.actualEntry fp ++
    plain l.actualEntry 220 :: (Quic.RangeInsert.ARM64.callTrace (Linked.insertEntry l) linked).map insertAccess

def removeEvents {os : OS} (l : Load os.profile) (fp : Address) (a : State) : List Access :=
  let linked := branchLink a (Linked.removeEntry l)
  (removeMarshalEvents l.actualEntry fp ++
    plain l.actualEntry 152 :: (Quic.RangeRemove.ARM64.callTrace (Linked.removeEntry l) linked).map removeAccess) ++
      [plain l.actualEntry 156]

private theorem insertEvents_public {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q a : State} (args : InsertArguments l s q a) :
    insertEvents l (localStack os.profile s.machine.sp).base a =
      insertTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
        (q.mem.read64 (s.layout.space.base + 72)) (w q 13).toNat := by
  unfold insertEvents insertTrace
  dsimp only
  rw [Insert.trace_actual]
  change _ ++ _ :: (Insert.trace _ (w a 0) (w a 1) (w a 2) _ _).map insertAccess = _
  obtain ⟨count, index, _⟩ := insertMarshalledWords loaded args.space args.index args.packet args.memory
  rw [count, index, args.space, args.index, args.packet]

private theorem removeEvents_public {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q a : State} (args : RemoveArguments l s q a) :
    removeEvents l (localStack os.profile s.machine.sp).base a =
      removeTrace l (localStack os.profile s.machine.sp).base s.layout.space.base
        (q.mem.read64 (s.layout.space.base + 72)).toNat (w q 13).toNat := by
  unfold removeEvents removeTrace
  dsimp only
  rw [Remove.trace_actual]
  change (_ ++ _ :: (Remove.trace _ (w a 0) (w a 1) _ _).map removeAccess) ++ _ = _
  obtain ⟨count, index⟩ := removeMarshalledWords loaded args.space args.index args.memory
  rw [count, index, args.space, args.index]

theorem bodyInsert {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q : State} (body : InBody l s q) (pc : q.pc = addr l.actualEntry 200)
    (space : w q 21 = s.layout.space.base) :
    ∃ es cs t, Fragment l q es cs t ∧ InBody l s t ∧
      t.pc = addr l.actualEntry 224 ∧ cs.length = 1 ∧ es.length ≤ 129 ∧
      ∃ a, InsertArguments l s q a ∧
        es = insertEvents l (localStack os.profile s.machine.sp).base a ∧
        cs = callsAt l (.bl 68) a (branchLink a (Linked.insertEntry l)) ∧
        t.mem = Quic.RangeInsert.ARM64.callMemory (branchLink a (Linked.insertEntry l)) := by
  let fp := (localStack os.profile s.machine.sp).base
  have ready := body.memory.frameReady loaded body.stack body.live
  obtain ⟨a, marshalled, af, atCall, a0, a1, a2, am, a26⟩ := insertArguments loaded ready pc
  have index : addr fp 96 = addr (s.machine.sp - 112) 96 := congrArg (fun p => addr p 96) (stackBase os s)
  have packet : addr fp 104 = addr (s.machine.sp - 112) 104 := congrArg (fun p => addr p 104) (stackBase os s)
  have updates : Updates s (frameSavedMemory s.machine) a.mem := by
    rw [am]
    exact (body.memory.store _ _ (Or.inr (Or.inr (Or.inl index)))).store _ _ (Or.inr (Or.inr (Or.inr packet)))
  have argSpace : w a 0 = s.layout.space.base := a0.trans space
  have args := updates.helperArgs loaded argSpace (a1.trans index)
  have argPN : a.mem.canRead (a.readReg64 .x2) 8 = true := by
    change a.mem.canRead (w a 2) 8 = true
    rw [a2]
    exact updates.readable _ (frameSavedCanRead _ _ (frameReadable loaded (off := 104) (by decide)))
  have member : (⟨Linked.insertEntry l, (Linked.insertCode os.profile).bytes.length⟩ : Region) ∈
      codeRegions l := by simp [codeRegions]
  have image := updates.keepImage loaded member (frameSavedImage loaded _ _ member loaded.insertText)
  obtain ⟨t, ran, back, tsp, live, tm, seen, bound⟩ := receiverInsertCall loaded.geom loaded.identity af.text atCall args image argPN
  let link := branchLink a (Linked.insertEntry l)
  have linkedUpdates : Updates s (frameSavedMemory s.machine) link.mem := updates
  have linkedSpace : w link 0 = s.layout.space.base := argSpace
  have finalUpd : Updates s (frameSavedMemory s.machine) t.mem :=
    tm.symm ▸ linkedUpdates.insertMemory linkedSpace
  refine ⟨_, _, t, marshalled.append ran, ⟨finalUpd, tsp.trans af.atFrame, live, seen.trans (a26.trans body.output)⟩,
    back, rfl, ?_, ⟨a, ⟨atCall, af.atFrame, argSpace, a1, a2, am⟩, rfl, rfl, tm⟩⟩
  simp only [List.length_map] at bound
  simp [insertMarshalEvents]
  omega

theorem bodyRemove {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q : State} (body : InBody l s q) (pc : q.pc = addr l.actualEntry 140)
    (space : w q 21 = s.layout.space.base) :
    ∃ es cs t, Fragment l q es cs t ∧ InBody l s t ∧
      t.pc = addr l.actualEntry 224 ∧ cs.length = 1 ∧ es.length ≤ 129 ∧
      ∃ a, RemoveArguments l s q a ∧
        es = removeEvents l (localStack os.profile s.machine.sp).base a ∧
        cs = callsAt l (.bl 264) a (branchLink a (Linked.removeEntry l)) ∧
        t.mem = Quic.RangeRemove.ARM64.callMemory (branchLink a (Linked.removeEntry l)) := by
  let fp := (localStack os.profile s.machine.sp).base
  have ready := body.memory.frameReady loaded body.stack body.live
  obtain ⟨a, marshalled, af, atCall, a0, a1, am, a26⟩ := removeArguments loaded ready pc
  have index : addr fp 96 = addr (s.machine.sp - 112) 96 := congrArg (fun p => addr p 96) (stackBase os s)
  have updates : Updates s (frameSavedMemory s.machine) a.mem := by
    rw [am]
    exact body.memory.store _ _ (Or.inr (Or.inr (Or.inl index)))
  have argSpace : w a 0 = s.layout.space.base := a0.trans space
  have args := updates.helperArgs loaded argSpace (a1.trans index)
  have member : (⟨Linked.removeEntry l, (Linked.removeCode os.profile).bytes.length⟩ : Region) ∈
      codeRegions l := by simp [codeRegions]
  have image := updates.keepImage loaded member (frameSavedImage loaded _ _ member loaded.removeText)
  obtain ⟨t, ran, back, tsp, live, tm, seen, bound⟩ := receiverRemoveCall loaded.geom loaded.identity af.text atCall args image
  let link := branchLink a (Linked.removeEntry l)
  have linkedUpdates : Updates s (frameSavedMemory s.machine) link.mem := updates
  have linkedSpace : w link 0 = s.layout.space.base := argSpace
  have finalUpd : Updates s (frameSavedMemory s.machine) t.mem :=
    tm.symm ▸ linkedUpdates.removeMemory linkedSpace
  have atFrame := tsp.trans af.atFrame
  have jump := removeReturnJump (finalUpd.frameReady loaded atFrame live).text back
  refine ⟨_, _, t.setPC (addr l.actualEntry 224), (marshalled.append ran).append jump,
    ⟨finalUpd, atFrame, live, seen.trans (a26.trans body.output)⟩, rfl, rfl, ?_,
    ⟨a, ⟨atCall, af.atFrame, argSpace, a1, am⟩, rfl, rfl, tm⟩⟩
  simp only [List.length_map] at bound
  simp [removeMarshalEvents]
  omega

def publishEvents (base seen : Address) (duplicate : Bool) : List Access :=
  if duplicate then
    [plain base 232, storedWord (addr base 236) seen, plain base 240, plain base 244]
  else
    [storedWord (addr base 224) seen, plain base 228, plain base 240, plain base 244]

theorem bodyPublish {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q : State} (body : InBody l s q) (duplicate : Bool)
    (pc : q.pc = addr l.actualEntry (if duplicate then 232 else 224)) :
    ∃ es t, Fragment l q es [] t ∧ t.pc = addr l.actualEntry 252 ∧
      Updates s (frameSavedMemory s.machine) t.mem ∧
      t.sp = (localStack os.profile s.machine.sp).base ∧ t.status = .Running ∧ w t 0 = 0 ∧ es.length = 4 ∧
      es = publishEvents l.actualEntry s.layout.seen.base duplicate ∧
      t.mem = q.mem.write64 s.layout.seen.base (if duplicate then 1 else 0) := by
  have frame := body.memory.frameReady loaded body.stack body.live
  have canWrite : q.mem.canWrite s.layout.seen.base 8 = true := by
    rw [frame.write]
    apply loaded.write _ _ (Or.inl rfl)
    exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  cases duplicate
  · obtain ⟨t, run, tp, tm, tsp, ts, status⟩ := publishFresh loaded.geom frame.text pc body.output canWrite
    exact ⟨_, t, run, tp, tm.symm ▸ body.memory.store _ _ (Or.inr (Or.inl rfl)),
      tsp.trans body.stack, ts.trans body.live, status, rfl, rfl, tm⟩
  · obtain ⟨t, run, tp, tm, tsp, ts, status⟩ := publishDuplicate loaded.geom frame.text pc body.output canWrite
    exact ⟨_, t, run, tp, tm.symm ▸ body.memory.store _ _ (Or.inr (Or.inl rfl)),
      tsp.trans body.stack, ts.trans body.live, status, rfl, rfl, tm⟩

theorem walkPlanBounds (packet : Word) (i : Nat) (pairs : List (Word × Word)) :
    let goal := walkPlan packet i pairs
    goal.2 ≠ .advance ∧ (goal.2 ≠ .last → goal.1 < i + pairs.length) := by
  induction pairs generalizing i with
  | nil => simp [walkPlan]
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [walkPlan, List.length_cons]
    split
    · have bounds := ih (i+1)
      exact ⟨bounds.1, fun h => by have h' := bounds.2 h; omega⟩
    · exact ⟨‹_›, fun _ => by omega⟩

private theorem rangeLow (space : Address) {i : Nat} (inside : i < 12) :
    HelperWrites space (Quic.RangeInsert.ARM64.rangeAddr space i) :=
  Or.inr ⟨i, inside, 0#64, Or.inl rfl, (BitVec.add_zero _).symm⟩

private theorem rangeHigh (space : Address) {i : Nat} (inside : i < 12) :
    HelperWrites space (Quic.RangeInsert.ARM64.rangeAddr space i + 8#64) :=
  Or.inr ⟨i, inside, 8#64, Or.inr rfl, rfl⟩

private theorem bodyWritable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q : State} (body : InBody l s q)
    {a : Address} (within : HelperWrites s.layout.space.base a) :
    q.mem.canWrite a 8 = true := by
  rw [(body.memory.frameReady loaded body.stack body.live).write]
  exact loaded.write _ _ (Or.inl rfl) (Or.inl (helperWriteFits loaded.geom within))

private theorem bodyReadable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q : State} (body : InBody l s q)
    {a : Address} (within : HelperWrites s.layout.space.base a) :
    q.mem.canRead a 8 = true :=
  body.memory.readable _ (frameSavedCanRead _ _ (loaded.read _ _ (Or.inl rfl)
    (Or.inl (helperWriteFits loaded.geom within))))

private theorem rangeNext (space : Address) (i : Nat) :
    Quic.RangeInsert.ARM64.rangeAddr space i + 16#64 =
      Quic.RangeInsert.ARM64.rangeAddr space (i+1) := by
  rw [← slotAtEq, ← slotAtEq]
  unfold slotAt
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]
  rfl

private theorem rangeAddressAt (space : Address) (i : Nat) :
    Quic.RangeInsert.ARM64.rangeAddr space i = addr space (80 + 16*i) := by
  rw [rangeAddrNat]
  unfold slotAddress rangesOffset
  rw [Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]
  rfl

private theorem followingUpperOutsideLow (m : Memory) (space : Address) (v : Word) (i : Nat) (bound : i < 12) :
    (m.write64 (Quic.RangeInsert.ARM64.rangeAddr space i) v).read64
        (Quic.RangeInsert.ARM64.rangeAddr space (i+1) + 8#64) =
      m.read64 (Quic.RangeInsert.ARM64.rangeAddr space (i+1) + 8#64) := by
  apply wordOutsideWrite64
  intro j hj k hk same
  rw [rangeAddressAt, rangeAddressAt] at same
  change addr (addr (addr space (80 + 16 * (i+1))) 8) j =
    addr (addr space (80 + 16*i)) k at same
  rw [adjacentAdd, adjacentAdd, adjacentAdd] at same
  have relative := congrArg (fun p : Address => (p - space).toNat) same
  dsimp only at relative
  rw [relativeOffset space (show 80+16*(i+1)+(8+j) < 2^64 by omega),
    relativeOffset space (show 80+16*i+k < 2^64 by omega)] at relative
  omega

private theorem countOutsideLow (m : Memory) (space : Address) (v : Word) (i : Nat) (bound : i < 12) :
    (m.write64 (Quic.RangeInsert.ARM64.rangeAddr space i) v).read64 (space + 72) =
      m.read64 (space + 72) := by
  apply wordOutsideWrite64
  intro j hj k hk same
  change addr (addr space 72) j = _ at same
  rw [rangeAddressAt, adjacentAdd, adjacentAdd] at same
  have relative := congrArg (fun p : Address => (p - space).toNat) same
  dsimp only at relative
  rw [relativeOffset space (show 72+j < 2^64 by omega),
    relativeOffset space (show 80+16*i+k < 2^64 by omega)] at relative
  omega

def lowerTrace {os : OS} (l : Load os.profile) (s : Guest) (i : Nat) : List Access :=
  let base := l.actualEntry
  let space := s.layout.space.base
  let slot := Quic.RangeInsert.ARM64.rangeAddr space i
  let next := Quic.RangeInsert.ARM64.rangeAddr space (i+1)
  let start := [storedWord (addr base 104) slot, plain base 108, plain base 112, plain base 116]
  if (machineCount s).toNat ≤ i+1 then start
  else
    let probe := [pairRead base 120 next, plain base 124, plain base 128, plain base 132]
    let extend := start ++ probe
    if s.machine.mem.read64 (next + 8#64) + 1 = machinePacket s then
      (extend ++ [storedWord (addr base 136) slot]) ++
        removeTrace l (localStack os.profile s.machine.sp).base space (machineCount s).toNat (i+1)
    else extend

private theorem followingLowApart (space : Address) (i : Nat) :
    ∀ j < 8, ∀ k < 8, addr (Quic.RangeInsert.ARM64.rangeAddr space (i+1)) j ≠
      addr (Quic.RangeInsert.ARM64.rangeAddr space i) k := by
  intro j hj k hk same
  rw [rangeAddressAt, rangeAddressAt, adjacentAdd, adjacentAdd] at same
  have h := congrArg (fun p : Address => (p - addr space (80+16*i)).toNat) same
  rw [show 80 + 16*(i+1) + j = (80 + 16*i) + (16+j) by omega,
    show addr space (80 + 16*i + (16+j)) = addr (addr space (80+16*i)) (16+j) from (adjacentAdd ..).symm,
    show addr space (80 + 16*i + k) = addr (addr space (80+16*i)) k from (adjacentAdd ..).symm] at h
  dsimp only at h
  rw [relativeOffset _ (show 16+j < 2^64 by omega),
    relativeOffset _ (show k < 2^64 by omega)] at h
  omega

def lowerWordMemory (s : Guest) (i : Nat) : Memory :=
  (frameSavedMemory s.machine).write64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i)
    (machinePacket s)

def bridgeWordMemory (s : Guest) (i : Nat) : Memory :=
  (lowerWordMemory s i).write64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i)
    (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1)))

def BridgeAt (s : Guest) (i : Nat) : Prop :=
  i+1 < (machineCount s).toNat ∧
    s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) + 1 = machinePacket s

def LowerResult {os : OS} (l : Load os.profile) (s : Guest) (i : Nat) (memory : Memory) : Prop :=
  (¬ BridgeAt s i ∧ memory = lowerWordMemory s i) ∨
  (BridgeAt s i ∧ ∃ q a, RemoveArguments l s q a ∧ q.mem = bridgeWordMemory s i ∧
    q.mem.read64 (s.layout.space.base + 72) = machineCount s ∧
    (w q 13).toNat = i+1 ∧ memory = Quic.RangeRemove.ARM64.callMemory (branchLink a (Linked.removeEntry l)))

theorem bodyLower {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q : State} (body : InBody l s q) (ready : Ready l q) (pc : q.pc = addr l.actualEntry 104)
    (space : w q 21 = s.layout.space.base) {i : Nat} (inside : i < 12)
    (cursor : w q 9 = Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i)
    (index : w q 25 = BitVec.ofNat 64 i)
    (count : (w q 24).toNat = (machineCount s).toNat)
    (legal : (machineCount s).toNat ≤ 12)
    (countWord : q.mem.read64 (s.layout.space.base + 72) = machineCount s)
    (originalMemory : q.mem = frameSavedMemory s.machine) (originalPacket : w q 22 = machinePacket s) :
    ∃ es cs t, Fragment l q es cs t ∧ InBody l s t ∧
      t.pc = addr l.actualEntry 224 ∧ cs.length ≤ 1 ∧ es.length ≤ 138 ∧
      (∀ c ∈ cs, CallReady l s.layout s.machine.sp (view (model os) s) c) ∧ es = lowerTrace l s i ∧ LowerResult l s i t.mem := by
  have lo : HelperWrites s.layout.space.base (w q 9) := cursor.symm ▸ rangeLow _ inside
  obtain ⟨ran, qp, qm, qr, nextIndex, keep⟩ := lowerRange loaded.geom ready pc lo (bodyWritable loaded body lo)
  let a := lowerChecked q
  have asp : a.sp = q.sp :=
    (cmpBranchKeeps (moved (loweredWord q) 13 (w q 25 + 1)) 13 24 .atLeast 108).sp
  have f : InBody l s a := ⟨qm.symm ▸ body.memory.helperStore lo _, asp.trans body.stack, qr.2.1,
    (keep 26 (by decide)).trans body.output⟩
  have val : (w q 25 + 1).toNat = i + 1 := by
    rw [index, BitVec.toNat_add]
    have bound : i < 2^64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change (i + 1) % (2^64) = i + 1
    exact Nat.mod_eq_of_lt (by omega)
  by_cases finish : (w q 24).toNat ≤ (w q 25 + 1).toNat
  · rw [if_pos finish] at qp
    refine ⟨_, [], a, ran, f, qp, by decide, (by change 4 ≤ 138; decide), by simp, ?_, ?_⟩
    · unfold lowerTrace
      rw [if_pos (count ▸ val ▸ finish), cursor]
    · exact Or.inl ⟨fun h => Nat.not_lt.mpr (count ▸ val ▸ finish) h.1,
        by rw [qm, cursor, originalMemory, originalPacket, lowerWordMemory]⟩
  rw [if_neg finish] at qp
  have next : i + 1 < 12 := by omega
  have addrNext : w a 9 + 16#64 = Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) := by
    rw [keep 9 (by decide), cursor, rangeNext]
  have lowRead := bodyReadable loaded f (rangeLow s.layout.space.base next)
  have highRead := bodyReadable loaded f (rangeHigh s.layout.space.base next)
  rw [← addrNext] at lowRead highRead
  obtain ⟨tested, bp, bm, br, bword, bkeep⟩ := bridgeTest qr qp lowRead highRead
  let b := bridgeChecked a
  have bsp : b.sp = a.sp :=
    (cmpBranchKeeps (moved (pairLoaded a 14 15 (w a 9 + 16)) 15
      (a.mem.read64 (w a 9 + 16 + 8#64) + 1)) 15 22 .unequal 92).sp
  have bf : InBody l s b := ⟨bm.symm ▸ f.memory, bsp.trans f.stack, br.2.1,
    (bkeep 26 (by decide) (by decide)).trans f.output⟩
  have bridgeWord : a.mem.read64 (w a 9 + 16 + 8#64) =
      s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) := by
    change a.mem.read64 (w a 9 + 16#64 + 8#64) = _
    rw [addrNext, qm, cursor, followingUpperOutsideLow _ _ _ _ inside, originalMemory]
    have fit := helperWriteFits loaded.geom (rangeHigh s.layout.space.base next)
    exact frameSavedReadOutside _ _ (fun i hi j hj => spaceApartFrame loaded _ fit i hi j (by omega))
  have packet := (keep 22 (by decide)).trans originalPacket
  have publicCondition : (a.mem.read64 (w a 9 + 16 + 8#64) + 1 = w a 22) ↔
      (s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) +
        1 = machinePacket s) := by rw [bridgeWord, packet]
  have hasNext : ¬ (machineCount s).toNat ≤ i+1 := by omega
  change w (lowerChecked q) 9 + (16 : Word) = _ at addrNext
  by_cases merge : a.mem.read64 (w a 9 + 16 + 8#64) + 1 = w a 22
  · rw [if_pos merge] at bp
    have writable : HelperWrites s.layout.space.base (w b 9) := by
      rw [bkeep 9 (by decide) (by decide), keep 9 (by decide)]
      exact lo
    obtain ⟨store, cp, cr⟩ := storeBridge loaded.geom br bp writable (bodyWritable loaded bf writable)
    let c := stored b (w b 9) (w b 14)
    have cf : InBody l s c := ⟨bf.memory.helperStore writable _, bf.stack, cr.2.1, bf.output⟩
    have cspace : w c 21 = s.layout.space.base :=
      (bkeep 21 (by decide) (by decide)).trans ((keep 21 (by decide)).trans space)
    obtain ⟨_, _, t, called, tf, tp, one, bound, ⟨a', args, events, calls, callMem⟩⟩ := bodyRemove loaded cf cp cspace
    have baddr := (bkeep 9 (by decide) (by decide)).trans ((keep 9 (by decide)).trans cursor)
    have ccount : c.mem.read64 (s.layout.space.base + 72) = machineCount s := by
      change (b.mem.write64 (w b 9) (w b 14)).read64 _ = _
      rw [baddr, countOutsideLow _ _ _ _ inside, bm, qm, cursor, countOutsideLow _ _ _ _ inside, countWord]
    have cslot : (w c 13).toNat = i+1 := by
      change (w b 13).toNat = _
      rw [bkeep 13 (by decide) (by decide), nextIndex, val]
    have cindex : (w c 13).toNat < (machineCount s).toNat := by omega
    refine ⟨_, _, t, ((ran.append tested).append store).append called, tf, tp,
      by simp [one], (by simp; omega), ?_, ?_, ?_⟩
    · simpa only [List.nil_append, calls] using removeCallReady loaded args ccount legal cindex
    · unfold lowerTrace
      rw [if_neg hasNext, if_pos (publicCondition.mp merge), events, removeEvents_public loaded args,
        ccount, cslot, cursor, addrNext, baddr]
    · refine Or.inr ⟨⟨by omega, publicCondition.mp merge⟩, c, a', args, ?_, ccount, cslot, callMem⟩
      change b.mem.write64 (w b 9) (w b 14) = _
      rw [baddr, bword, addrNext, bm, qm, cursor, originalMemory, originalPacket, bridgeWordMemory, lowerWordMemory]
      apply congrArg ((lowerWordMemory s i).write64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i))
      rw [wordOutsideWrite64 _ _ _ _ (followingLowApart _ _)]
      have fit := helperWriteFits loaded.geom (rangeLow s.layout.space.base next)
      exact frameSavedReadOutside _ _ (fun i hi j hj => spaceApartFrame loaded _ fit i hi j (by omega))
  · rw [if_neg merge] at bp
    refine ⟨_, [], b, ran.append tested, bf, bp, by decide, (by change 8 ≤ 138; decide), by simp, ?_, ?_⟩
    · unfold lowerTrace
      rw [if_neg hasNext, if_neg (fun eq => merge (publicCondition.mpr eq)), cursor, addrNext]
    · exact Or.inl ⟨fun h => merge (publicCondition.mpr h.2),
        by rw [bm, qm, cursor, originalMemory, originalPacket, lowerWordMemory]⟩

theorem walkEventsLength (base slots : Address) (packet : Word) (i : Nat)
    (pairs : List (Word × Word)) :
    (walkEvents base slots packet i pairs).length ≤ 15 * pairs.length + 2 := by
  induction pairs generalizing i with
  | nil => change 2 ≤ 2; decide
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    have localBound : (iterationEvents base (slotAt slots i) packet lo hi).length ≤ 13 := by
      simp only [iterationEvents, walkTests, List.length_append, List.length_cons, List.length_nil]
      split
      · change 9 ≤ 13; decide
      · simp only [List.length_append, List.length_cons, List.length_nil]
        split <;> simp
    simp only [walkEvents, List.length_append, List.length_cons]
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have restBound := ih (i+1)
      omega
    · simp only [List.length_nil]
      omega

def routeTrace {os : OS} (l : Load os.profile) (s : Guest) : List Access :=
  let base := l.actualEntry
  let fp := (localStack os.profile s.machine.sp).base
  let space := s.layout.space.base
  let i := (recvPlan s).1
  match (recvPlan s).2 with
  | .last => [plain base 196] ++ insertTrace l fp space (machineCount s) (machineCount s).toNat
  | .insert => [plain base 188, plain base 192] ++ insertTrace l fp space (machineCount s) i
  | .raise => [storedWord (addr base 180) (Quic.RangeInsert.ARM64.rangeAddr space i + 8), plain base 184]
  | .lower => lowerTrace l s i
  | .duplicate | .advance => []

def legalSuffix {os : OS} (l : Load os.profile) (s : Guest) : List Access :=
  (routeTrace l s ++ publishEvents l.actualEntry s.layout.seen.base (decide ((recvPlan s).2 = .duplicate))) ++
    epilogueEvents l.actualEntry (localStack os.profile s.machine.sp).base

def InsertResult {os : OS} (l : Load os.profile) (s : Guest) (i : Nat) (memory : Memory) : Prop :=
  ∃ q a, InsertArguments l s q a ∧ q.mem = frameSavedMemory s.machine ∧
    (w q 13).toNat = i ∧ w q 22 = machinePacket s ∧
    memory = Quic.RangeInsert.ARM64.callMemory (branchLink a (Linked.insertEntry l))

def RouteResult {os : OS} (l : Load os.profile) (s : Guest) (memory : Memory) : Prop :=
  let i := (recvPlan s).1
  match (recvPlan s).2 with
  | .last => InsertResult l s (machineCount s).toNat memory
  | .insert => InsertResult l s i memory
  | .raise => memory = (frameSavedMemory s.machine).write64
      (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + 8) (machinePacket s)
  | .lower => LowerResult l s i memory
  | .duplicate => memory = frameSavedMemory s.machine
  | .advance => False

theorem legalExecution {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) :
    ∃ es cs actual, Executes l s.machine
      ((entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
        s.layout.space.base s.layout.packet.base (machineCount s).toNat ++ recvWalkEvents l s) ++ es)
      cs actual ∧ cs.length ≤ 1 ∧ w actual 0 = 0 ∧ actual.sp = s.machine.sp ∧
      Updates s (frameSavedMemory s.machine) actual.mem ∧
      ((entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
        s.layout.space.base s.layout.packet.base (machineCount s).toNat ++ recvWalkEvents l s) ++ es).length ≤ 512 ∧
      (∀ c ∈ cs, CallReady l s.layout s.machine.sp (view (model os) s) c) ∧
      es = legalSuffix l s ∧ actual.pc = retPC l ∧ actual.status = .Running ∧ preserved s.machine actual ∧
      ∃ core, RouteResult l s core ∧ actual.mem = core.write64 s.layout.seen.base
        (if (recvPlan s).2 = .duplicate then 1 else 0) := by
  obtain ⟨q, head, ready, pc, mem, stack, inv, space, output, cursor⟩ := legalWalk loaded legal
  have body : InBody l s q := ⟨mem.symm ▸ .nil _, stack, ready.2.1, output⟩
  suffices route : ∃ es cs t, ∃ duplicate : Bool, Fragment l q es cs t ∧ InBody l s t ∧
      t.pc = addr l.actualEntry (if duplicate then 232 else 224) ∧ cs.length ≤ 1 ∧ es.length ≤ 138 ∧
      (∀ c ∈ cs, CallReady l s.layout s.machine.sp (view (model os) s) c) ∧
      es = routeTrace l s ∧ duplicate = decide ((recvPlan s).2 = .duplicate) ∧ RouteResult l s t.mem by
    obtain ⟨es, cs, t, duplicate, ran, body, tp, bound, length, callees, trace, dup, core⟩ := route
    obtain ⟨out, p, written, op, upd, osp, live, ok, outLen, outEvents, outMem⟩ := bodyPublish loaded body duplicate tp
    obtain ⟨actual, returned, asp, am, live', az, atReturn, epDormant, restores⟩ :=
      epilogue (upd.frameReady loaded osp live).text op
        (upd.returnFrame loaded osp).1 (upd.returnFrame loaded osp).2
    have actualSP : actual.sp = s.machine.sp := by
      rw [asp, osp, stackBase]
      bv_omega
    have restored (i : Nat) (hi : i < 12) :
        actual.readReg64 (frameRegister i) = s.machine.readReg64 (frameRegister i) := by
      rw [restores i hi, osp, stackBase]
      exact (upd.preserveSavedWord loaded i hi).trans (savedRegisterWord s.machine i hi)
    have dormant := ((head.append ran).append written).keepsDormant.trans epDormant
    have state := live'.trans live
    have abi := restoredPreserves dormant actualSP (state.trans loaded.running.symm) restored
    refine ⟨es ++ out ++ epilogueEvents l.actualEntry p.sp, cs, actual, ?_, bound, az.trans ok,
      actualSP, am.symm ▸ upd, ?_, callees, (by rw [trace, outEvents, dup, osp, legalSuffix]),
      atReturn, state, abi, t.mem, core, by rw [am, outMem, dup]; simp⟩
    · simpa only [List.append_assoc, List.nil_append, List.append_nil] using
        ((head.append ran).append written).finish returned
    · have walk := walkEventsLength l.actualEntry (s.layout.space.base + 80) (machinePacket s)
          0 ((machineRanges s).map rangeWords)
      rw [List.length_map, rangeLength] at walk
      change (recvWalkEvents l s).length ≤ _ at walk
      have bad : ¬ 12 < (machineCount s).toNat := by omega
      simp [entryEvents, prologueEvents, bodyStartEvents, epilogueEvents, bad, outLen]
      omega
  have bounds := walkPlanBounds (machinePacket s) 0 ((machineRanges s).map rangeWords)
  change (recvPlan s).2 ≠ .advance ∧
    ((recvPlan s).2 ≠ .last → (recvPlan s).1 < 0 + ((machineRanges s).map rangeWords).length) at bounds
  rw [Nat.zero_add, List.length_map, rangeLength] at bounds
  have countAt : q.mem.read64 (s.layout.space.base + 72) = machineCount s := by
    rw [mem]
    exact frameSavedReadOutside _ _ (fun i hi j hj =>
      spaceApartFrame loaded _ (helperWriteFits loaded.geom (Or.inl rfl)) i hi j (by omega))
  have pnAt : w q 22 = machinePacket s := inv.pn
  cases action : (recvPlan s).2 with
  | advance => exact False.elim (bounds.1 action)
  | duplicate =>
    rw [action] at pc
    exact ⟨[], [], q, true, .done _, body, pc, by decide, by decide, by simp, by simp [routeTrace, action], rfl, by simpa [RouteResult, action] using mem⟩
  | last =>
    rw [action] at pc
    have step := insertFromEnd ready pc
    let a := moved q 13 (w q 24)
    have ap : a.pc = addr l.actualEntry 200 := advanceAt pc
    have af : InBody l s a := ⟨body.memory, body.stack, body.live,
      (movedOther q 13 26 (by decide) _).trans body.output⟩
    obtain ⟨_, _, t, called, tf, tp, one, length, ⟨a', args, events, calls, effect⟩⟩ :=
      bodyInsert loaded af ap ((movedOther q 13 21 (by decide) _).trans space)
    refine ⟨_, _, t, false, step.append called, tf, tp, by simp [one], (by simp; omega), ?_, ?_, rfl, ?_⟩
    · have pn : w a 22 = machinePacket s :=
        (movedOther q 13 22 (by decide) _).trans pnAt
      have index : (w a 13).toNat ≤ (machineCount s).toNat := by
        rw [show w a 13 = w q 24 from movedSelf q 13 (by decide) _, inv.count]
        exact Nat.le_refl _
      simpa only [List.nil_append, calls] using insertCallReady loaded args countAt pn legal index
    · unfold routeTrace
      rw [action, events, insertEvents_public loaded args]
      have indexEq : (w a 13).toNat = (machineCount s).toNat := by
        rw [show w a 13 = w q 24 from movedSelf q 13 (by decide) _, inv.count]
      rw [show a.mem = q.mem from rfl, countAt, indexEq]
    · rw [RouteResult, action]
      refine ⟨a, a', args, mem, ?_, (movedOther q 13 22 (by decide) _).trans pnAt, effect⟩
      rw [show w a 13 = w q 24 from movedSelf q 13 (by decide) _, inv.count]
  | insert =>
    rw [action] at pc
    have step := insertFromAbove ready pc
    let a := (moved q 13 (w q 25)).setPC (addr l.actualEntry 200)
    have af : InBody l s a := ⟨body.memory, body.stack, body.live,
      (movedOther q 13 26 (by decide) _).trans body.output⟩
    obtain ⟨_, _, t, called, tf, tp, one, length, ⟨a', args, events, calls, effect⟩⟩ :=
      bodyInsert loaded af rfl ((movedOther q 13 21 (by decide) _).trans space)
    refine ⟨_, _, t, false, step.append called, tf, tp, by simp [one], (by simp; omega), ?_, ?_, rfl, ?_⟩
    · have pn : w a 22 = machinePacket s :=
        (movedOther q 13 22 (by decide) _).trans pnAt
      have active := bounds.2 (by rw [action]; decide)
      have index : (w a 13).toNat ≤ (machineCount s).toNat := by
        change (w (moved q 13 (w q 25)) 13).toNat ≤ _
        rw [movedSelf q 13 (by decide) _, inv.cursor, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (recvPlan s).1 < 2^64 by omega)]
        omega
      simpa only [List.nil_append, calls] using insertCallReady loaded args countAt pn legal index
    · unfold routeTrace
      rw [action, events, insertEvents_public loaded args]
      have indexEq : (w a 13).toNat = (recvPlan s).1 := by
        change (w (moved q 13 (w q 25)) 13).toNat = _
        have active := bounds.2 (by rw [action]; decide)
        rw [movedSelf q 13 (by decide) _, inv.cursor, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (recvPlan s).1 < 2^64 by omega)]
      rw [show a.mem = q.mem from rfl, countAt, indexEq]
    · rw [RouteResult, action]
      refine ⟨a, a', args, mem, ?_, (movedOther q 13 22 (by decide) _).trans pnAt, effect⟩
      change (w (moved q 13 (w q 25)) 13).toNat = _
      have active := bounds.2 (by rw [action]; decide)
      rw [movedSelf q 13 (by decide) _, inv.cursor, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show (recvPlan s).1 < 2^64 by omega)]
  | raise =>
    have liveIndex : (recvPlan s).1 < 12 := by
      have bound := bounds.2 (by rw [action]; decide)
      omega
    have cursor := cursor (by rw [action]; decide)
    rw [slotAtEq] at cursor
    have within : HelperWrites s.layout.space.base (w q 9 + 8) :=
      congrArg (· + 8#64) cursor |>.symm ▸ rangeHigh _ liveIndex
    rw [action] at pc
    obtain ⟨ran, tr⟩ := raiseRange loaded.geom ready pc within (bodyWritable loaded body within)
    refine ⟨_, [], _, false, ran, ⟨body.memory.helperStore within _, body.stack,
      tr.2.1, body.output⟩, rfl, by decide, (by change 2 ≤ 138; decide), by simp,
      (by rw [routeTrace, action, cursor]), rfl, ?_⟩
    rw [RouteResult, action]
    change q.mem.write64 (w q 9 + 8) (w q 22) = _
    rw [mem, cursor, pnAt]
  | lower =>
    have liveIndex : (recvPlan s).1 < 12 := by
      have bound := bounds.2 (by rw [action]; decide)
      omega
    have cursor := cursor (by rw [action]; decide)
    rw [slotAtEq] at cursor
    rw [action] at pc
    obtain ⟨_, _, t, ran, tf, tp, bound, length, callees, trace, effect⟩ :=
      bodyLower loaded body ready pc space liveIndex cursor inv.cursor inv.count legal countAt mem pnAt
    exact ⟨_, _, t, false, ran, tf, tp, bound, length, callees, by simpa [routeTrace, action] using trace, rfl, by simpa [RouteResult, action] using effect⟩

end Quic.RecvPN.ARM64
