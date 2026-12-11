import Proofs.QuicCrxTouchesARM64Blocks
import Expected.QuicCrxTouchesARM64Equal
import Proofs.QuicCrxTouchesScan

namespace Quic.CrxTouches.ARM64
open Arm64
open Registered (Chain Obs)
open Quic.Put24.Contract (Event)
open Quic.Reference.CrxTouches (Interval result)

def execute (base : Word) : List Nat → State → State
  | [], s => s
  | i :: sites, s => execute base sites (run base i s)

theorem stepRun {base : Word} {s : State} (i : Fin words.length)
    (image : HasImage base s.mem) (live : s.status = .Running) (atPC : s.pc = atSite base i.val) :
    Step (program base) s (run base i.val s) := by
  simpa only [run, getElem!_pos instructions i.val i.isLt] using stepAt image live i atPC

def event (base : Word) (site : Nat) (data : List Event := []) : Obs :=
  ⟨⟨.fetch, atSite base site, 4⟩, data, []⟩

abbrev Traced (base : Word) := Chain (transition base)

theorem traceStep {base : Word} {s t u : State} {i : Nat} {data : List Event} {tail : List Obs}
    (pc : s.pc = atSite base i) (live : s.status = .Running) (step : Step (program base) s t)
    (remaining : Traced base t tail u) (valid : i < words.length := by decide)
    (observed : observe s i = event base i data := by unfold observe event; congr 2 <;> first | assumption | simpa [atSite]) :
    Traced base s (event base i data :: tail) u :=
  .next ⟨⟨i,valid⟩, pc, observed.symm, live, step⟩ remaining

theorem appendSteps {base : Word} {s t u : State} {prefixEvents tailEvents : List Obs}
    (first : Traced base s prefixEvents t) (next : Traced base t tailEvents u) :
    Traced base s (prefixEvents ++ tailEvents) u := by
  induction first with
  | nil => exact next
  | next step _ ih => exact .next step (ih next)

def headTrace (base ranges query : Word) : List Obs :=
  [event base 0 [⟨.read, ranges, 8⟩], event base 1 [⟨.read, query, 16⟩], event base 2]

def iterationTrace (base cursor : Word) : List Obs :=
  [event base 3, event base 4 [⟨.read, cursor, 16⟩], event base 5, event base 6]

def tailTrace (base output : Word) : List Obs :=
  [event base 11 [⟨.write, output, 8⟩], event base 12, event base 13]

def Stable (s t : State) : Prop :=
  t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
  reg t 2 = reg s 2 ∧ ∀ r, 8 ≤ r.toNat → reg t r = reg s r

theorem Stable.trans {s t u : State} (one : Stable s t) (two : Stable t u) : Stable s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, fun r hr => (two.2.2.2.2 r hr).trans (one.2.2.2.2 r hr)⟩

theorem stableRefl (s : State) : Stable s s := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

def prologue (s : State) : State :=
  let a := (putReg (putReg s 0 (reg s 0 + 8)) 3 (s.mem.read64 (reg s 0))).advancePC
  let b := (putReg (putReg a 4 (s.mem.read64 (reg s 1))) 5
    (s.mem.read64 (reg s 1 + 8))).advancePC
  (putReg b 1 0).advancePC

set_option linter.unusedSimpArgs false in
theorem prologueRun (base : Word) (s : State)
    (atPC : s.pc = base) (live : s.status = .Running) (image : HasImage base s.mem)
    (allowedCount : s.mem.canRead (reg s 0) 8 = true)
    (allowedStart : s.mem.canRead (reg s 1) 8 = true)
    (allowedEnd : s.mem.canRead (reg s 1 + 8) 8 = true) :
    let t := prologue s
    Traced base s (headTrace base (reg s 0) (reg s 1)) t ∧ Stable s t ∧ t.pc = atSite base 3 ∧
    reg t 0 = reg s 0 + 8 ∧ reg t 1 = 0 ∧ reg t 3 = s.mem.read64 (reg s 0) ∧
    reg t 4 = s.mem.read64 (reg s 1) ∧ reg t 5 = s.mem.read64 (reg s 1 + 8) := by
  let a := (putReg (putReg s 0 (reg s 0 + 8)) 3 (s.mem.read64 (reg s 0))).advancePC
  let b := (putReg (putReg a 4 (s.mem.read64 (reg s 1))) 5
    (s.mem.read64 (reg s 1 + 8))).advancePC
  have first : Step (program base) s a := by
    have first := stepRun ⟨0,by decide⟩ image live (by simpa [atSite] using atPC)
    rwa [loadCount base s allowedCount] at first
  have pcA : a.pc = atSite base 1 := by
    simp [a, putReg, State.advancePC, State.setPC, State.writeReg64, atSite, atPC]
  have pcB : b.pc = atSite base 2 := by
    simp [b, putReg, State.advancePC, State.setPC, State.writeReg64, atSite, pcA, BitVec.add_assoc]
  have start : a.mem.canRead (reg a 1) 8 = true := by
    simpa [a, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using allowedStart
  have stop : a.mem.canRead (reg a 1 + 8) 8 = true := by
    simpa [a, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using allowedEnd
  have second : Step (program base) a b := by
    have h := stepRun ⟨1,by decide⟩ (s := a) image live pcA
    rw [loadQuery base a start stop] at h
    simpa [a, b, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using h
  have third : Step (program base) b (prologue s) := stepRun ⟨2,by decide⟩ image live pcB
  refine ⟨traceStep (i := 0) (by simpa [atSite] using atPC) live first
    (traceStep pcA live second (traceStep pcB live third (.nil _))), ?_, ?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro r hr
    have h0 : r ≠ 0#5 := by intro h; simp [h] at hr
    have h1 : r ≠ 1#5 := by intro h; simp [h] at hr
    have h3 : r ≠ 3#5 := by intro h; simp [h] at hr
    have h4 : r ≠ 4#5 := by intro h; simp [h] at hr
    have h5 : r ≠ 5#5 := by intro h; simp [h] at hr
    simp [prologue, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, h0, h1, h3, h4, h5]
  · simp [prologue, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, atPC, atSite, BitVec.add_assoc]


def pairAt (mem : Memory) (pointer : Word) : Interval :=
  ⟨mem.read64 pointer, mem.read64 (pointer + 8)⟩

def queryIn (s : State) : Interval := ⟨reg s 4, reg s 5⟩

def advanced (s : State) : State :=
  let r := pairAt s.mem (reg s 0)
  let t := putReg s 0 (reg s 0 + 16)
  let t := putReg (putReg (putReg t 6 r.start) 7 r.stop) 3 (reg s 3 - 1)
  (t.setPState (compareFlags (reg s 5) r.start)).setPC (s.pc + 16)

private theorem regNeSmall (r : BitVec 5) (hr : 8 ≤ r.toNat) (i : BitVec 5)
    (hi : i.toNat < 8) : r ≠ i := by
  intro eq
  rw [eq] at hr
  omega

set_option linter.unusedSimpArgs false in
theorem nonemptyPrefix (base : Word) (s : State)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (nonempty : reg s 3 ≠ 0)
    (allowedStart : s.mem.canRead (reg s 0) 8 = true)
    (allowedEnd : s.mem.canRead (reg s 0 + 8) 8 = true) :
    let t := advanced s
    Traced base s (iterationTrace base (reg s 0)) t ∧ Stable s t ∧ t.pc = atSite base 7 ∧
    reg t 0 = reg s 0 + 16 ∧ reg t 1 = reg s 1 ∧ reg t 3 = reg s 3 - 1 ∧
    queryIn t = queryIn s ∧ reg t 7 = (pairAt s.mem (reg s 0)).stop := by
  let a := s.advancePC
  let b := (putReg (putReg (putReg a 0 (reg s 0 + 16)) 6
    (s.mem.read64 (reg s 0))) 7 (s.mem.read64 (reg s 0 + 8))).advancePC
  let c := (putReg b 3 (reg s 3 - 1)).advancePC
  have pcA : a.pc = atSite base 4 := by
    simp [a, State.advancePC, State.setPC, loop, atSite, BitVec.add_assoc]
  have pcB : b.pc = atSite base 5 := by
    simp [b, putReg, State.advancePC, State.setPC, State.writeReg64, pcA, atSite, BitVec.add_assoc]
  have pcC : c.pc = atSite base 6 := by
    simp [c, putReg, State.advancePC, State.setPC, State.writeReg64, pcB, atSite, BitVec.add_assoc]
  have first : Step (program base) s a := by
    have h := stepRun ⟨3,by decide⟩ image live loop
    rw [branchEmpty, if_neg nonempty] at h
    exact h
  have second : Step (program base) a b := by
    have h := stepRun ⟨4,by decide⟩ (s := a) image live pcA
    rw [loadPair base a (by exact allowedStart) (by exact allowedEnd)] at h
    exact h
  have third : Step (program base) b c := by
    have h := stepRun ⟨5,by decide⟩ (s := b) image live pcB
    rw [decrement] at h
    simpa [b, c, putReg, reg, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using h
  have fourth : Step (program base) c (advanced s) := by
    have h := stepRun ⟨6,by decide⟩ (s := c) image live pcC
    rw [compareFirst] at h
    simpa [a, b, c, advanced, pairAt, putReg, reg, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc] using h
  refine ⟨traceStep loop live first (traceStep pcA live second (traceStep pcB live third (traceStep pcC live fourth (.nil _)))), ?_, ?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro r hr
    simp [advanced, pairAt, putReg, reg, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, regNeSmall r hr 0#5 (by decide), regNeSmall r hr 3#5 (by decide),
      regNeSmall r hr 6#5 (by decide), regNeSmall r hr 7#5 (by decide)]
  · simp [advanced, pairAt, queryIn, putReg, reg, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, loop, atSite, BitVec.add_assoc]

def afterTest (s : State) : State :=
  let t := advanced s
  if (queryIn s).stop < (pairAt s.mem (reg s 0)).start then t.setPC (t.pc - 16)
  else t.advancePC

def beforeTest (s : State) : State :=
  let t := afterTest s
  let r := pairAt s.mem (reg s 0)
  let u := (t.setPState (compareFlags (queryIn s).start r.stop)).advancePC
  if r.stop < (queryIn s).start then u.setPC (u.pc - 24) else u.advancePC

theorem comparedAfter (base : Word) (s : State)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (nonempty : reg s 3 ≠ 0)
    (allowedStart : s.mem.canRead (reg s 0) 8 = true)
    (allowedEnd : s.mem.canRead (reg s 0 + 8) 8 = true) :
    Traced base s (iterationTrace base (reg s 0) ++ [event base 7]) (afterTest s) := by
  obtain ⟨head, _, atPC, _⟩ :=
    nonemptyPrefix base s loop live image nonempty allowedStart allowedEnd
  have branch := stepRun ⟨7,by decide⟩ (s := advanced s) image live atPC
  rw [branchAfter base (advanced s) (queryIn s).stop (pairAt s.mem (reg s 0)).start rfl] at branch
  exact appendSteps head (traceStep atPC live (show Step (program base) (advanced s) (afterTest s) from
    branch) (.nil _))

theorem comparedBefore (base : Word) (s : State)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (nonempty : reg s 3 ≠ 0)
    (allowedStart : s.mem.canRead (reg s 0) 8 = true)
    (allowedEnd : s.mem.canRead (reg s 0 + 8) 8 = true)
    (left : ¬ (queryIn s).stop < (pairAt s.mem (reg s 0)).start) :
    Traced base s (iterationTrace base (reg s 0) ++ [event base 7,event base 8,event base 9]) (beforeTest s) := by
  have ha := comparedAfter base s loop live image nonempty allowedStart allowedEnd
  let a := (advanced s).advancePC
  have aDef : afterTest s = a := if_neg left
  rw [aDef] at ha
  let b := (a.setPState (compareFlags (queryIn s).start (pairAt s.mem (reg s 0)).stop)).advancePC
  have pcA : a.pc = atSite base 8 := by
    simp [a, advanced, State.advancePC, State.setPC, loop, atSite, BitVec.add_assoc]
  have pcB : b.pc = atSite base 9 := by
    simp [b, State.advancePC, State.setPState, pcA, atSite, BitVec.add_assoc]
  have cm := stepRun ⟨8,by decide⟩ (s := a) image live pcA
  rw [compareSecond] at cm
  have cm' : Step (program base) a b := by
    simpa [a, b, advanced, queryIn, pairAt, putReg, reg, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using cm
  have br := stepRun ⟨9,by decide⟩ (s := b) image live pcB
  rw [branchBefore base b (queryIn s).start (pairAt s.mem (reg s 0)).stop rfl] at br
  simpa only [List.append_assoc] using appendSteps ha (traceStep pcA live cm' (traceStep pcB live (by simpa [beforeTest, aDef, b] using br) (.nil _)))

def LoopNext (base : Word) (s t : State) : Prop :=
  Stable s t ∧ t.pc = atSite base 3 ∧ reg t 0 = reg s 0 + 16 ∧
  reg t 1 = reg s 1 ∧ reg t 3 = reg s 3 - 1 ∧ queryIn t = queryIn s

private theorem afterTestNext (base : Word) (s : State) (loop : s.pc = atSite base 3)
    (left : (queryIn s).stop < (pairAt s.mem (reg s 0)).start)
    (stable : Stable s (advanced s)) : LoopNext base s (afterTest s) := by
  rw [show afterTest s = (advanced s).setPC ((advanced s).pc - 16) from if_pos left]
  refine ⟨stable, ?_⟩
  simp [advanced, pairAt, queryIn, putReg, reg, State.setPC, State.setPState, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, loop, atSite, BitVec.add_assoc, BitVec.sub_eq_add_neg]

private theorem beforeTestNext (base : Word) (s : State) (loop : s.pc = atSite base 3)
    (left : ¬ (queryIn s).stop < (pairAt s.mem (reg s 0)).start)
    (right : (pairAt s.mem (reg s 0)).stop < (queryIn s).start)
    (stable : Stable s (advanced s)) : LoopNext base s (beforeTest s) := by
  have aDef : afterTest s = (advanced s).advancePC := if_neg left
  unfold beforeTest
  rw [if_pos right, aDef]
  refine ⟨stable, ?_⟩
  simp [advanced, pairAt, queryIn, putReg, reg, State.advancePC, State.setPC, State.setPState,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write, loop, atSite,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem matched (base : Word) (s : State)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (nonempty : reg s 3 ≠ 0)
    (allowedStart : s.mem.canRead (reg s 0) 8 = true)
    (allowedEnd : s.mem.canRead (reg s 0 + 8) 8 = true)
    (left : ¬ (queryIn s).stop < (pairAt s.mem (reg s 0)).start)
    (right : ¬ (pairAt s.mem (reg s 0)).stop < (queryIn s).start) :
    ∃ t, Traced base s (iterationTrace base (reg s 0) ++ [event base 7,event base 8,event base 9,event base 10]) t ∧ Stable s t ∧
      t.pc = atSite base 11 ∧ reg t 1 = 1 := by
  have hs := (nonemptyPrefix base s loop live image nonempty allowedStart allowedEnd).2.1
  have steps := comparedBefore base s loop live image nonempty allowedStart allowedEnd left
  let q := queryIn s
  let p := pairAt s.mem (reg s 0)
  let a := (advanced s).advancePC
  let b := (a.setPState (compareFlags q.start p.stop)).advancePC
  have aDef : afterTest s = a := if_neg left
  have bDef : beforeTest s = b.advancePC := by
    unfold beforeTest
    rw [if_neg right, aDef]
  have atBranch : (beforeTest s).pc = atSite base 10 := by
    simp [bDef, a, b, advanced, State.advancePC, State.setPC, State.setPState, atSite, loop,
      BitVec.add_assoc]
  let t := (putReg (beforeTest s) 1 1).advancePC
  have marked : Step (program base) (beforeTest s) t := by
    have h := stepRun ⟨10,by decide⟩ (s := beforeTest s)
      (by rw [bDef]; exact image) (by rw [bDef]; exact live) atBranch
    exact h
  have endStep := traceStep (data := []) (tail := []) atBranch
    (by rw [bDef]; exact live) marked (.nil _)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using appendSteps steps endStep
  · unfold Stable
    dsimp only [t]
    rw [bDef]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro r hr
    have old := hs.2.2.2.2 r hr
    have changeReg : reg ((putReg b.advancePC 1 1).advancePC) r = reg (advanced s) r := by
      simp [a, b, putReg, reg, State.advancePC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        regNeSmall r hr 1#5 (by decide)]
    exact changeReg.trans old
  · simp [t, putReg, State.advancePC, State.writeReg64, atBranch, atSite, BitVec.add_assoc]
  · simp [t, putReg, reg, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]

theorem exhausted (base : Word) (s : State)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (empty : reg s 3 = 0) :
    ∃ t, Traced base s [event base 3] t ∧ Stable s t ∧ t.pc = atSite base 11 ∧ reg t 1 = reg s 1 := by
  let t := s.setPC (s.pc + 32)
  have branch := stepRun ⟨3,by decide⟩ image live loop
  rw [branchEmpty, if_pos empty] at branch
  exact ⟨t, traceStep loop live branch (.nil _), stableRefl s,
    by simp [t, State.setPC, loop, atSite, BitVec.add_assoc], rfl⟩

theorem finish (base : Word) (s : State)
    (atPC : s.pc = atSite base 11) (live : s.status = .Running) (image : HasImage base s.mem)
    (allow : s.mem.canWrite (reg s 2) 8 = true)
    (afterStore : HasImage base (s.mem.write64 (reg s 2) (reg s 1))) :
    ∃ t, Traced base s (tailTrace base (reg s 2)) t ∧ t.status = .Running ∧ t.pc = reg s 30 ∧
      t.mem = s.mem.write64 (reg s 2) (reg s 1) ∧ t.sp = s.sp ∧ reg t 0 = 0 ∧
      (∀ r, 8 ≤ r.toNat → reg t r = reg s r) := by
  let a := (s.setMem (s.mem.write64 (reg s 2) (reg s 1))).advancePC
  let b := (putReg a 0 0).advancePC
  let t := b.setPC (reg b 30)
  have pcA : a.pc = atSite base 12 := by
    simp [a, State.advancePC, State.setMem, atPC, atSite, BitVec.add_assoc]
  have pcB : b.pc = atSite base 13 := by
    simp [b, putReg, State.advancePC, State.writeReg64, pcA, atSite, BitVec.add_assoc]
  have store := stepRun ⟨11,by decide⟩ image live atPC
  rw [storeResult base s allow] at store
  have zero : Step (program base) a b := stepRun ⟨12,by decide⟩ afterStore live pcA
  have done : Step (program base) b t := stepRun ⟨13,by decide⟩ afterStore live pcB
  refine ⟨t, traceStep atPC live store (traceStep pcA live zero (traceStep pcB live done (.nil _))), live,
    rfl, rfl, rfl, rfl, ?_⟩
  intro r hr
  simp [t, a, b, putReg, reg, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write, regNeSmall r hr 0#5 (by decide)]

def pairsFrom (mem : Memory) (pointer : Word) : Nat → List Interval
  | 0 => []
  | n + 1 => pairAt mem pointer :: pairsFrom mem (pointer + 16) n

def readPairs (mem : Memory) (pointer : Word) (count : Nat) : Prop :=
  ∀ i, i < count →
    let a := pointer + BitVec.ofNat 64 (16 * i)
    mem.canRead a 8 = true ∧ mem.canRead (a + 8) 8 = true

def path : List Quic.CrxTouches.Inspection → List Nat
  | [] => []
  | .afterQuery :: more => [3,4,5,6,7] ++ path more
  | .beforeQuery :: more => [3,4,5,6,7,8,9] ++ path more
  | .touch :: more => [3,4,5,6,7,8,9,10] ++ path more
  | .exhausted :: more => 3 :: path more

def scanTrace (base cursor : Word) : List Quic.CrxTouches.Inspection → List Obs
  | [] => []
  | .afterQuery :: more =>
    (iterationTrace base cursor ++ [event base 7]) ++ scanTrace base (cursor + 16) more
  | .beforeQuery :: more =>
    (iterationTrace base cursor ++ [event base 7,event base 8,event base 9]) ++
      scanTrace base (cursor + 16) more
  | .touch :: more =>
    (iterationTrace base cursor ++ [event base 7,event base 8,event base 9,event base 10]) ++
      scanTrace base (cursor + 16) more
  | .exhausted :: more => event base 3 :: scanTrace base cursor more

theorem traceLength (base cursor : Word) (es : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor es).length = (path es).length := by
  induction es generalizing cursor with
  | nil => rfl
  | cons i is ih => cases i <;> simp [scanTrace, path, iterationTrace, ih]

private theorem readPairsTail (m : Memory) (pointer : Word) (count : Nat)
    (h : readPairs m pointer (count + 1)) : readPairs m (pointer + 16) count := by
  intro i hi
  have next := h (i+1) (by omega)
  have a : pointer + BitVec.ofNat 64 (16 * (i+1)) =
      pointer + 16 + BitVec.ofNat 64 (16 * i) := by
    rw [show 16 * (i+1) = 16 + 16*i by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  simpa only [a] using next

theorem scanExecution (base : Word) (s : State) (count : Nat) (limit : count ≤ 4)
    (loop : s.pc = atSite base 3) (live : s.status = .Running) (image : HasImage base s.mem)
    (n : reg s 3 = BitVec.ofNat 64 count) (zero : reg s 1 = 0)
    (readable : readPairs s.mem (reg s 0) count) :
    let observed := scan (queryIn s) (pairsFrom s.mem (reg s 0) count)
    ∃ t, Traced base s (scanTrace base (reg s 0) observed.1) t ∧ Stable s t ∧
      t.pc = atSite base 11 ∧ reg t 1 = observed.2 := by
  induction count generalizing s with
  | zero =>
    obtain ⟨t,steps,stable,pc,value⟩ := exhausted base s loop live image n
    exact ⟨t,steps,stable,pc,value.trans zero⟩
  | succ count ih =>
    have nonempty : reg s 3 ≠ 0 := by
      rw [n]
      intro eq
      have he := congrArg BitVec.toNat eq
      have fit : count + 1 < 2^64 := by omega
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at he
    have allowed := readable 0 (by omega)
    have low : s.mem.canRead (reg s 0) 8 = true := by simpa using allowed.1
    have high : s.mem.canRead (reg s 0 + 8) 8 = true := by simpa using allowed.2
    let q := queryIn s
    let p := pairAt s.mem (reg s 0)
    simp only [pairsFrom, scan]
    have head := nonemptyPrefix base s loop live image nonempty low high
    have stepNext
        (t : State) (events : List Obs) (step : Traced base s events t)
        (valid : LoopNext base s t) :
        ∃ u, Traced base s (events ++ scanTrace base (reg s 0+16) (scan q (pairsFrom s.mem (reg s 0 + 16) count)).1) u ∧
          Stable s u ∧ u.pc = atSite base 11 ∧
          reg u 1 = (scan q (pairsFrom s.mem (reg s 0 + 16) count)).2 := by
      obtain ⟨stable, pc, cursor, value, ctr, query⟩ := valid
      have newCount : reg t 3 = BitVec.ofNat 64 count := by
        rw [ctr, n, BitVec.ofNat_add]
        change BitVec.ofNat 64 count + 1 - 1 = _
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      obtain ⟨u, tail, stableTail, fin, result⟩ :=
        ih t (by omega) pc (stable.2.1.trans live) (by rwa [stable.1]) newCount
          (value.trans zero) (by rw [stable.1, cursor]; exact readPairsTail _ _ _ readable)
      rw [stable.1, cursor, query] at tail result
      exact ⟨u,appendSteps step tail,stable.trans stableTail,fin,result⟩
    by_cases left : q.stop < p.start
    · rw [if_pos left]
      exact stepNext _ _ (comparedAfter base s loop live image nonempty low high)
        (afterTestNext base s loop left head.2.1)
    · rw [if_neg left]
      by_cases right : p.stop < q.start
      · rw [if_pos right]
        exact stepNext _ _ (comparedBefore base s loop live image nonempty low high left)
          (beforeTestNext base s loop left right head.2.1)
      · rw [if_neg right]
        exact matched base s loop live image nonempty low high left right

theorem pairsFrom_length (m : Memory) (p : Word) (n : Nat) :
    (pairsFrom m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pairsFrom, ih]

theorem path_bound (es : List Quic.CrxTouches.Inspection) : (path es).length ≤ 8 * es.length := by
  induction es with
  | nil => decide
  | cons ins es ih => cases ins <;> simp [path] <;> omega

def params (s : State) : Interval := pairAt s.mem (reg s 1)
def countAtEntry (s : State) : Nat := (s.mem.read64 (reg s 0)).toNat
def activePairs (s : State) : List Interval := pairsFrom s.mem (reg s 0 + 8) (countAtEntry s)

theorem fetchedExecution (base : Word) (s : State)
    (atPC : s.pc = base) (live : s.status = .Running) (image : HasImage base s.mem)
    (allowCount : s.mem.canRead (reg s 0) 8 = true)
    (allowStart : s.mem.canRead (reg s 1) 8 = true)
    (allowEnd : s.mem.canRead (reg s 1 + 8) 8 = true)
    (limit : countAtEntry s ≤ 4)
    (readable : readPairs s.mem (reg s 0 + 8) (countAtEntry s))
    (writeable : s.mem.canWrite (reg s 2) 8 = true)
    (separate : ∀ value, HasImage base (s.mem.write64 (reg s 2) value)) :
    let events := headTrace base (reg s 0) (reg s 1) ++
      scanTrace base (reg s 0+8) (scan (params s) (activePairs s)).1 ++ tailTrace base (reg s 2)
    ∃ t, Traced base s events t ∧ t.status = .Running ∧ t.pc = reg s 30 ∧
      t.mem = s.mem.write64 (reg s 2) (result (params s) (activePairs s)) ∧
      t.sp = s.sp ∧ reg t 0 = 0 ∧ (∀ r, 8 ≤ r.toNat → reg t r = reg s r) ∧
      events.length ≤ 8 * (countAtEntry s + 1) + 6 := by
  obtain ⟨head, stableHead, pc, ptr, zero, ctr, qlo, qhi⟩ :=
    prologueRun base s atPC live image allowCount allowStart allowEnd
  let a := prologue s
  have aCount : reg a 3 = BitVec.ofNat 64 (countAtEntry s) := by
    rw [ctr, countAtEntry, BitVec.ofNat_toNat]; simp
  have aQuery : queryIn a = params s := by
    unfold queryIn params pairAt
    rw [qlo, qhi]
  obtain ⟨b, loop, stableLoop, pcB, value⟩ :=
    scanExecution base a _ limit pc (stableHead.2.1.trans live) (by rwa [stableHead.1])
      aCount zero (by rwa [stableHead.1, ptr])
  have stable := stableHead.trans stableLoop
  rw [aQuery, stableHead.1, ptr] at loop value
  have value' : reg b 1 = result (params s) (activePairs s) := value.trans (scan_result _ _)
  obtain ⟨t, tail, running, ret, memory, sp, status, regs⟩ :=
    finish base b pcB (stable.2.1.trans live) (by rwa [stable.1])
      (by rwa [stable.1, stable.2.2.2.1]) (by rw [stable.1, stable.2.2.2.1]; exact separate _)
  have link : reg b 30 = reg s 30 := stable.2.2.2.2 30 (by decide)
  rw [stable.2.2.2.1] at tail
  refine ⟨t, appendSteps (appendSteps head loop) tail, running, ret.trans link,
    ?_, sp.trans stable.2.2.1, status, fun r hr => (regs r hr).trans (stable.2.2.2.2 r hr), ?_⟩
  · rwa [stable.1, stable.2.2.2.1, value'] at memory
  · have paths := path_bound (scan (params s) (activePairs s)).1
    have results := scan_bound (params s) (activePairs s)
    rw [show (activePairs s).length = countAtEntry s from pairsFrom_length _ _ _] at results
    simp only [headTrace, tailTrace, List.length_append, List.length_cons, List.length_nil, traceLength]
    omega

end Quic.CrxTouches.ARM64
