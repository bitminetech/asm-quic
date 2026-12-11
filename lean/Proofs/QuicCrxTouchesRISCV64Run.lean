import Proofs.QuicCrxTouchesRISCV64Simulation
import Expected.QuicCrxTouchesRISCV64Equal

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Reference.CrxTouches (Interval result)
open Registered (Chain Obs)
open Quic.Put24.Contract (Event)

def pairAt (mapping : LinuxMapping) (a : Address) : Interval :=
  ⟨word mapping a, word mapping (a + 8)⟩

def pairsFrom (mapping : LinuxMapping) (a : Address) : Nat → List Interval
  | 0 => []
  | n+1 => pairAt mapping a :: pairsFrom mapping (a + 16) n

def path : List Quic.CrxTouches.Inspection → List Nat
  | [] => []
  | .afterQuery :: more => [10,12,16,20,22,24] ++ path more
  | .beforeQuery :: more => [10,12,16,20,22,24,28] ++ path more
  | .touch :: more => [10,12,16,20,22,24,28,32] ++ path more
  | .exhausted :: more => 10 :: path more

def event (base : Address) (site : Nat) (data : List Event := []) : Obs :=
  let pc := sitePC base site
  ⟨⟨.fetch, pc, if pc.toNat % 4 = 0 then 4 else (expandedAt site).get!.1⟩, data, []⟩

abbrev Traced (base : Address) := Chain (transition base)

theorem traceStep {mapping : LinuxMapping} {base : Address} {initial s t u : RAMMachine}
    {site : Nat} {data : List Event} {tail : List Obs}
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (pc : At base site s) (step : retire.run s = .ok true t) (remaining : Traced base t tail u)
    (here : site ∈ sites := by decide)
    (observed : observe s (sitePC base site) site (expandedAt site).get!.1 = event base site data := by rfl) :
    Traced base s (event base site data :: tail) u := by
  have ready := runtime.fetched s site stable pc here
  have fetch := fetch_decode mapping s _ site here ready.pc ready.aligned ready.compressed ready.landing ready.fetch
  have existsInstruction : expandedAt site = some (expandedAt site).get! := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [existsInstruction] at fetch
  exact .next ⟨site, here, _, _, pc, fetch, observed.symm, step⟩ remaining

theorem appendSteps {base : Address} {s t u : RAMMachine} {head tail : List Obs}
    (first : Traced base s head t) (rest : Traced base t tail u) :
    Traced base s (head ++ tail) u := by
  induction first with
  | nil => exact rest
  | next observed _ ih => exact .next observed (ih rest)

def headTrace (base received query : Address) : List Obs :=
  [event base 0 [⟨.read, received, 8⟩], event base 2 [⟨.read, query, 8⟩],
   event base 4 [⟨.read, query+8, 8⟩], event base 6, event base 8]

def iterationTrace (base cursor : Address) : List Obs :=
  [event base 10, event base 12 [⟨.read, cursor, 8⟩], event base 16 [⟨.read, cursor+8, 8⟩],
   event base 20, event base 22]

def tailTrace (base output : Address) : List Obs :=
  [event base 34 [⟨.write, output, 8⟩], event base 36, event base 38]

private theorem A0 {s : RAMMachine} {v : Address} (h : Arg.a0.has s v) :
    (s.regs.get? .x10).getD 0 = v := by
  change s.regs.get? .x10 = some v at h
  rw [h]; rfl

private theorem A1 {s : RAMMachine} {v : Address} (h : Arg.a1.has s v) :
    (s.regs.get? .x11).getD 0 = v := by
  change s.regs.get? .x11 = some v at h
  rw [h]; rfl

private theorem A2 {s : RAMMachine} {v : Address} (h : Arg.a2.has s v) :
    (s.regs.get? .x12).getD 0 = v := by
  change s.regs.get? .x12 = some v at h
  rw [h]; rfl

structure Loop (base : Address) (s : RAMMachine) (cursor : Address) (query : Interval)
    (remain output : Address) : Prop where
  pc : At base 10 s
  ptr : Arg.a0.has s cursor
  result : Arg.a1.has s 0
  dst : Arg.a2.has s output
  count : Arg.a3.has s remain
  lo : Arg.a4.has s query.start
  hi : Arg.a5.has s query.stop

private theorem sitePlus (base : Address) (a b : Nat) :
    sitePC base a + BitVec.ofNat 64 b = sitePC base (a+b) := by
  simp [sitePC, BitVec.ofNat_add, BitVec.add_assoc]

private theorem atAdvance (s : RAMMachine) (base : Address) (site width : Nat) (arg : Arg)
    (value : Address) : At base (site+width) (setAndAdvance s base site width arg value) :=
  setAndAdvance_pc s base site width arg value

private theorem nextSame (initial s : RAMMachine) (base : Address) (site width : Nat)
    (same : SameEnvironment initial s) :
    SameEnvironment initial (sequential s base site width) := same.trans ⟨rfl, fun _ _ n _ =>
      read_put_other _ _ _ _ n⟩

private theorem stageCompressed {mapping : LinuxMapping} {base : Address} {initial : RAMMachine}
    (runtime : Runtime mapping base initial) (s : RAMMachine) (site width : Nat)
    (stable : SameEnvironment initial s) :
    (currentlyEnabled .Ext_Zca).run (sequential s base site width) =
      .ok true (sequential s base site width) :=
  runtime.compressed _ (nextSame initial s base site width stable)

theorem empty (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (cursor output : Address) (query : Interval) (state : Loop base s cursor query 0 output) :
    let t := putPC s (sitePC base 34)
    Traced base s [event base 10] t ∧ SameEnvironment initial t ∧ At base 34 t ∧
      Arg.a1.has t 0 ∧ Arg.a2.has t output := by
  dsimp only
  have step := branchEQRegister (runtime.fetched s 10 stable state.pc (by decide)) 0 state.count
    (stageCompressed runtime s 10 2 stable)
  rw [if_pos rfl] at step
  exact ⟨traceStep runtime stable state.pc step (.nil _), stable.trans (putPC_preserves _ _), putPC_pc _ _,
    putPC_retains _ _ _ _ state.result, putPC_retains _ _ _ _ state.dst⟩

def loadedPair (mapping : LinuxMapping) (base : Address) (s : RAMMachine) (cursor remain : Address) :
    RAMMachine :=
  let a := putPC s (sitePC base 12)
  let b := setAndAdvance a base 12 4 .a6 (word mapping cursor)
  let c := setAndAdvance b base 16 4 .a7 (word mapping (cursor+8))
  let d := setAndAdvance c base 20 2 .a0 (cursor+16)
  setAndAdvance d base 22 2 .a3 (remain-1)

structure LoadedPair (mapping : LinuxMapping) (base : Address) (s : RAMMachine) (cursor : Address)
    (query : Interval) (remain output : Address) : Prop where
  pc : At base 24 s
  ptr : Arg.a0.has s (cursor + 16)
  result : Arg.a1.has s 0
  dst : Arg.a2.has s output
  count : Arg.a3.has s (remain - 1)
  lo : Arg.a4.has s query.start
  hi : Arg.a5.has s query.stop
  first : Arg.a6.has s (word mapping cursor)
  last : Arg.a7.has s (word mapping (cursor + 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem loadIteration (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (cursor remain output : Address) (query : Interval)
    (state : Loop base s cursor query remain output) (nonempty : remain ≠ 0)
    (permit : ReadPair mapping initial cursor) :
    let t := loadedPair mapping base s cursor remain
    Traced base s (iterationTrace base cursor) t ∧ SameEnvironment initial t ∧
      LoadedPair mapping base t cursor query remain output := by
  let a := putPC s (sitePC base 12)
  let b := setAndAdvance a base 12 4 .a6 (word mapping cursor)
  let c := setAndAdvance b base 16 4 .a7 (word mapping (cursor+8))
  let d := setAndAdvance c base 20 2 .a0 (cursor+16)
  let t := loadedPair mapping base s cursor remain
  have atA : At base 12 a := putPC_pc _ _
  have atB : At base 16 b := atAdvance _ _ _ _ _ _
  have atC : At base 20 c := atAdvance _ _ _ _ _ _
  have atD : At base 22 d := atAdvance _ _ _ _ _ _
  have stableA := stable.trans (putPC_preserves s (sitePC base 12))
  have stableB := stableA.trans (setAndAdvance_preserves a base 12 4 .a6 (word mapping cursor))
  have stableC := stableB.trans (setAndAdvance_preserves b base 16 4 .a7 (word mapping (cursor+8)))
  have stableD := stableC.trans (setAndAdvance_preserves c base 20 2 .a0 (cursor+16))
  have stableT := stableD.trans (setAndAdvance_preserves d base 22 2 .a3 (remain-1))
  have branch := branchEQRegister (runtime.fetched s 10 stable state.pc (by decide)) remain state.count
    (stageCompressed runtime s 10 2 stable)
  rw [if_neg nonempty] at branch
  have ptrA := putPC_retains s (sitePC base 12) .a0 cursor state.ptr
  have read1 := loadRegister (runtime.fetched a 12 stableA atA (by decide)) (by decide)
    0 .a0 .a6 (by rfl) cursor 0#64 rfl ptrA
    (by rw [BitVec.add_zero]; exact (permit _ (nextSame initial a base 12 4 stableA)).1)
  have read1' : retire.run a = .ok true b := by rw [BitVec.add_zero] at read1; exact read1
  have ptrB : Arg.a0.has b cursor := setAndAdvance_other a base 12 4 (d := .a6) _ _ (by decide) ptrA
  have read2 : retire.run b = .ok true c :=
    loadRegister (runtime.fetched b 16 stableB atB (by decide)) (by decide)
      8 .a0 .a7 (by rfl) cursor 8 rfl ptrB (permit _ (nextSame initial b base 16 4 stableB)).2
  have ptrC : Arg.a0.has c cursor := setAndAdvance_other b base 16 4 (d := .a7) _ _ (by decide) ptrB
  have advance : retire.run c = .ok true d :=
    addiRegister (runtime.fetched c 20 stableC atC (by decide)) (by decide) 16 .a0 .a0 rfl cursor ptrC
  have countA : Arg.a3.has a remain := putPC_retains _ _ _ _ state.count
  have countB : Arg.a3.has b remain := setAndAdvance_other a base 12 4 (d := .a6) _ _ (by decide) countA
  have countC : Arg.a3.has c remain := setAndAdvance_other b base 16 4 (d := .a7) _ _ (by decide) countB
  have countD : Arg.a3.has d remain := setAndAdvance_other c base 20 2 (d := .a0) _ _ (by decide) countC
  have dec : retire.run d = .ok true t := by
    have dec := addiRegister (runtime.fetched d 22 stableD atD (by decide)) (by decide)
      (-1) .a3 .a3 rfl remain countD
    have sub : remain + sign_extend (m := 64) (-1 : BitVec 12) = remain - 1 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [sub] at dec
    exact dec
  have retained (q : Arg) (v : Address) (ha : .a6 ≠ q) (hb : .a7 ≠ q)
      (hc : .a0 ≠ q) (hd : .a3 ≠ q) (h : q.has s v) : q.has t v :=
    setAndAdvance_other d base 22 2 _ _ hd <|
      setAndAdvance_other c base 20 2 _ _ hc <|
        setAndAdvance_other b base 16 4 _ _ hb <|
          setAndAdvance_other a base 12 4 _ _ ha <| putPC_retains _ _ _ _ h
  refine ⟨traceStep runtime stable state.pc branch
    (traceStep runtime stableA atA read1'
      (traceStep runtime stableB atB read2
        (traceStep runtime stableC atC advance (traceStep runtime stableD atD dec (.nil _)))
        (observed := by simp [observe, event]; exact A0 ptrB))
      (observed := by simp [observe, event]; exact A0 ptrA)),
    stableT, atAdvance _ _ _ _ _ _, ?_, ?_, ?_, setAndAdvance_new _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact setAndAdvance_other d base 22 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)
  · exact retained .a1 _ (by decide) (by decide) (by decide) (by decide) state.result
  · exact retained .a2 _ (by decide) (by decide) (by decide) (by decide) state.dst
  · exact retained .a4 _ (by decide) (by decide) (by decide) (by decide) state.lo
  · exact retained .a5 _ (by decide) (by decide) (by decide) (by decide) state.hi
  · exact setAndAdvance_other d base 22 2 _ _ (by decide) <|
      setAndAdvance_other c base 20 2 _ _ (by decide) <|
        setAndAdvance_other b base 16 4 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)
  · exact setAndAdvance_other d base 22 2 _ _ (by decide) <|
      setAndAdvance_other c base 20 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)

theorem firstDecision (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (cursor remain output : Address) (query : Interval)
    (state : LoadedPair mapping base s cursor query remain output) :
    let next := if query.stop < (pairAt mapping cursor).start then 10 else 28
    let t := putPC s (sitePC base next)
    Traced base s [event base 24] t ∧ SameEnvironment initial t ∧ At base next t ∧
      Arg.a0.has t (cursor+16) ∧ Arg.a1.has t 0 ∧ Arg.a2.has t output ∧
      Arg.a3.has t (remain-1) ∧ Arg.a4.has t query.start ∧ Arg.a5.has t query.stop ∧
      Arg.a7.has t (pairAt mapping cursor).stop := by
  dsimp only
  have step := branchLTRegisters (runtime.fetched s 24 stable state.pc (by decide)) (by decide)
    (-14) .a5 .a6 rfl query.stop (word mapping cursor) state.hi state.first (by decide)
    (stageCompressed runtime s 24 4 stable)
  have back : sitePC base 24 + sign_extend (m := 64) (-14 : BitVec 13) = sitePC base 10 := by
    simp [sitePC, BitVec.add_assoc]; rfl
  have on : sitePC base 24 + 4 = sitePC base 28 := by simp [sitePC, BitVec.add_assoc]
  rw [back, on] at step
  have dest : (if query.stop.toNat < (word mapping cursor).toNat then sitePC base 10 else sitePC base 28)
      = sitePC base (if query.stop < (pairAt mapping cursor).start then 10 else 28) := by
    split <;> first | rw [if_pos ‹_›] | rw [if_neg ‹_›]
  rw [dest] at step
  exact ⟨traceStep runtime stable state.pc step (.nil _), stable.trans (putPC_preserves _ _), putPC_pc _ _,
    putPC_retains _ _ _ _ state.ptr, putPC_retains _ _ _ _ state.result,
    putPC_retains _ _ _ _ state.dst, putPC_retains _ _ _ _ state.count,
    putPC_retains _ _ _ _ state.lo, putPC_retains _ _ _ _ state.hi,
    putPC_retains _ _ _ _ state.last⟩

theorem secondDecision (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (cursor remain output pairStop : Address) (query : Interval)
    (pc : At base 28 s) (ptr : Arg.a0.has s cursor) (zero : Arg.a1.has s 0)
    (dst : Arg.a2.has s output) (ctr : Arg.a3.has s remain)
    (lo : Arg.a4.has s query.start) (hi : Arg.a5.has s query.stop) (last : Arg.a7.has s pairStop) :
    let next := if pairStop < query.start then 10 else 32
    let t := putPC s (sitePC base next)
    Traced base s [event base 28] t ∧ SameEnvironment initial t ∧ At base next t ∧
      Arg.a0.has t cursor ∧ Arg.a1.has t 0 ∧ Arg.a2.has t output ∧
      Arg.a3.has t remain ∧ Arg.a4.has t query.start ∧ Arg.a5.has t query.stop := by
  dsimp only
  have step := branchLTRegisters (runtime.fetched s 28 stable pc (by decide)) (by decide)
    (-18) .a7 .a4 rfl pairStop query.start last lo (by decide)
    (stageCompressed runtime s 28 4 stable)
  have back : sitePC base 28 + sign_extend (m := 64) (-18 : BitVec 13) = sitePC base 10 := by
    simp [sitePC, BitVec.add_assoc]; rfl
  have on : sitePC base 28 + 4 = sitePC base 32 := by simp [sitePC, BitVec.add_assoc]
  rw [back, on] at step
  have dest : (if pairStop.toNat < query.start.toNat then sitePC base 10 else sitePC base 32)
      = sitePC base (if pairStop < query.start then 10 else 32) := by
    split <;> first | rw [if_pos ‹_›] | rw [if_neg ‹_›]
  rw [dest] at step
  exact ⟨traceStep runtime stable pc step (.nil _), stable.trans (putPC_preserves _ _), putPC_pc _ _,
    putPC_retains _ _ _ _ ptr, putPC_retains _ _ _ _ zero, putPC_retains _ _ _ _ dst,
    putPC_retains _ _ _ _ ctr, putPC_retains _ _ _ _ lo, putPC_retains _ _ _ _ hi⟩

theorem hit (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (output : Address) (pc : At base 32 s) (dst : Arg.a2.has s output) :
    let t := setAndAdvance s base 32 2 .a1 1
    Traced base s [event base 32] t ∧ SameEnvironment initial t ∧ At base 34 t ∧
      Arg.a1.has t 1 ∧ Arg.a2.has t output := by
  dsimp only
  have step := addiZero (runtime.fetched s 32 stable pc (by decide)) (by decide) 1 .a1 rfl
  exact ⟨traceStep runtime stable pc step (.nil _), stable.trans (setAndAdvance_preserves _ _ _ _ _ _),
    atAdvance _ _ _ _ _ _, setAndAdvance_new _ _ _ _ _ _,
    setAndAdvance_other _ _ _ _ _ _ (by decide) dst⟩

set_option maxHeartbeats 4000000 in
def scanTrace (base cursor : Address) : List Quic.CrxTouches.Inspection → List Obs
  | [] => []
  | .afterQuery :: more =>
    (iterationTrace base cursor ++ [event base 24]) ++ scanTrace base (cursor+16) more
  | .beforeQuery :: more =>
    (iterationTrace base cursor ++ [event base 24,event base 28]) ++ scanTrace base (cursor+16) more
  | .touch :: more =>
    (iterationTrace base cursor ++ [event base 24,event base 28,event base 32]) ++ scanTrace base (cursor+16) more
  | .exhausted :: more => event base 10 :: scanTrace base cursor more

theorem traceLength (base cursor : Address) (es : List Quic.CrxTouches.Inspection) :
    (scanTrace base cursor es).length = (path es).length := by
  induction es generalizing cursor with
  | nil => rfl
  | cons i is ih => cases i <;> simp [scanTrace, path, iterationTrace, ih]

theorem scanExecution (mapping : LinuxMapping) (base : Address) (initial : RAMMachine)
    (runtime : Runtime mapping base initial) (n : Nat) (limit : n ≤ 4) (s : RAMMachine)
    (cursor output : Address) (query : Interval) (stable : SameEnvironment initial s)
    (entry : Loop base s cursor query (BitVec.ofNat 64 n) output)
    (permit : ReadWindow mapping initial cursor n) :
    let observed := scan query (pairsFrom mapping cursor n)
    ∃ t, Traced base s (scanTrace base cursor observed.1) t ∧ SameEnvironment initial t ∧ At base 34 t ∧
      Arg.a1.has t observed.2 ∧ Arg.a2.has t output := by
  induction n generalizing s cursor with
  | zero =>
    exact ⟨_, empty mapping base initial s runtime stable cursor output query entry⟩
  | succ n ih =>
    have nonempty : BitVec.ofNat 64 (n+1) ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      have fit : n+1 < 2^64 := by omega
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at h
    have decremented : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]
      change BitVec.ofNat 64 n + 1 - 1 = _
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have head := loadIteration mapping base initial s runtime stable cursor
      (BitVec.ofNat 64 (n+1)) output query entry nonempty permit.1
    let a := loadedPair mapping base s cursor (BitVec.ofNat 64 (n+1))
    have first := firstDecision mapping base initial a runtime head.2.1 cursor
      (BitVec.ofNat 64 (n+1)) output query head.2.2
    simp only [scan, pairsFrom]
    by_cases after : query.stop < (pairAt mapping cursor).start
    · rw [if_pos after] at first ⊢
      obtain ⟨jump, same, atPC, ptr, zero, dst, ctr, lo, hi, _⟩ := first
      rw [decremented] at ctr
      obtain ⟨t, tail, sameT, pcT, v, dstT⟩ :=
        ih (by omega) _ _ same ⟨atPC,ptr,zero,dst,ctr,lo,hi⟩ permit.2
      exact ⟨t, appendSteps (appendSteps head.1 jump) tail, sameT, pcT, v, dstT⟩
    · rw [if_neg after] at first ⊢
      obtain ⟨jump, same, atPC, ptr, zero, dst, ctr, lo, hi, last⟩ := first
      rw [decremented] at ctr
      have second := secondDecision mapping base initial (putPC a (sitePC base 28)) runtime same
        (cursor+16) (BitVec.ofNat 64 n) output (pairAt mapping cursor).stop query
        atPC ptr zero dst ctr lo hi last
      by_cases before : (pairAt mapping cursor).stop < query.start
      · rw [if_pos before] at second ⊢
        obtain ⟨jump2,same2,pc2,ptr2,zero2,dst2,ctr2,lo2,hi2⟩ := second
        obtain ⟨t,tail,sameT,pcT,v,dstT⟩ :=
          ih (by omega) _ _ same2 ⟨pc2,ptr2,zero2,dst2,ctr2,lo2,hi2⟩ permit.2
        exact ⟨t, appendSteps (appendSteps head.1 (appendSteps jump jump2)) tail, sameT, pcT, v, dstT⟩
      · rw [if_neg before] at second ⊢
        obtain ⟨jump2,same2,pc2,_,_,dst2,_⟩ := second
        have done := hit mapping base initial _ runtime same2 output pc2 dst2
        have preceding := appendSteps (appendSteps head.1 jump) jump2
        have allSteps := appendSteps preceding done.1
        exact ⟨_, allSteps, done.2⟩

def prologue (mapping : LinuxMapping) (base : Address) (s : RAMMachine) (ranges query : Address) : RAMMachine :=
  let a := setAndAdvance s base 0 2 .a3 (word mapping ranges)
  let b := setAndAdvance a base 2 2 .a4 (word mapping query)
  let c := setAndAdvance b base 4 2 .a5 (word mapping (query+8))
  let d := setAndAdvance c base 6 2 .a0 (ranges+8)
  setAndAdvance d base 8 2 .a1 0

set_option maxHeartbeats 4000000 in
theorem prologueExecution (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (ranges query output : Address) (inputs : Inputs s ranges query output) (atPC : At base 0 s)
    (readCount : ∀ stage, SameEnvironment initial stage → LoadRAM mapping stage ranges)
    (readQuery : ReadPair mapping initial query) :
    let t := prologue mapping base s ranges query
    Traced base s (headTrace base ranges query) t ∧ SameEnvironment initial t ∧
      Loop base t (ranges+8) (pairAt mapping query) (word mapping ranges) output := by
  let a := setAndAdvance s base 0 2 .a3 (word mapping ranges)
  let b := setAndAdvance a base 2 2 .a4 (word mapping query)
  let c := setAndAdvance b base 4 2 .a5 (word mapping (query+8))
  let d := setAndAdvance c base 6 2 .a0 (ranges+8)
  let t := prologue mapping base s ranges query
  have pcA : At base 2 a := atAdvance _ _ _ _ _ _
  have pcB : At base 4 b := atAdvance _ _ _ _ _ _
  have pcC : At base 6 c := atAdvance _ _ _ _ _ _
  have pcD : At base 8 d := atAdvance _ _ _ _ _ _
  have stableA := stable.trans (setAndAdvance_preserves s base 0 2 .a3 (word mapping ranges))
  have stableB := stableA.trans (setAndAdvance_preserves a base 2 2 .a4 (word mapping query))
  have stableC := stableB.trans (setAndAdvance_preserves b base 4 2 .a5 (word mapping (query+8)))
  have stableD := stableC.trans (setAndAdvance_preserves c base 6 2 .a0 (ranges+8))
  have stableT := stableD.trans (setAndAdvance_preserves d base 8 2 .a1 0)
  have step1 : retire.run s = .ok true a := by
    have load := loadRegister (runtime.fetched s 0 stable atPC (by decide)) (by decide)
      0 .a0 .a3 rfl ranges 0#64 rfl inputs.rangesReg
      (by rw [BitVec.add_zero]; exact readCount _ (nextSame initial s base 0 2 stable))
    rw [BitVec.add_zero] at load
    exact load
  have queryA : Arg.a1.has a query :=
    setAndAdvance_other s base 0 2 _ _ (by decide) inputs.queryReg
  have queryB : Arg.a1.has b query :=
    setAndAdvance_other a base 2 2 _ _ (by decide) queryA
  have step2 : retire.run a = .ok true b := by
    have load := loadRegister (runtime.fetched a 2 stableA pcA (by decide)) (by decide)
      0 .a1 .a4 rfl query 0#64 rfl queryA
      (by rw [BitVec.add_zero]; exact (readQuery _ (nextSame initial a base 2 2 stableA)).1)
    rw [BitVec.add_zero] at load
    exact load
  have step3 : retire.run b = .ok true c :=
    loadRegister (runtime.fetched b 4 stableB pcB (by decide)) (by decide)
      8 .a1 .a5 rfl query 8 rfl queryB (readQuery _ (nextSame initial b base 4 2 stableB)).2
  have rangesC : Arg.a0.has c ranges := setAndAdvance_other b base 4 2 _ _ (by decide) <|
    setAndAdvance_other a base 2 2 _ _ (by decide) <|
      setAndAdvance_other s base 0 2 _ _ (by decide) inputs.rangesReg
  have step4 : retire.run c = .ok true d :=
    addiRegister (runtime.fetched c 6 stableC pcC (by decide)) (by decide) 8 .a0 .a0 rfl ranges rangesC
  have step5 : retire.run d = .ok true t :=
    addiZero (runtime.fetched d 8 stableD pcD (by decide)) (by decide) 0 .a1 rfl
  refine ⟨traceStep runtime stable atPC step1
    (traceStep runtime stableA pcA step2
      (traceStep runtime stableB pcB step3
        (traceStep runtime stableC pcC step4 (traceStep runtime stableD pcD step5 (.nil _)))
        (observed := by simp [observe, event]; exact A1 queryB))
      (observed := by simp [observe, event]; exact A1 queryA))
    (observed := by simp [observe, event]; exact A0 inputs.rangesReg),
    stableT, atAdvance _ _ _ _ _ _, ?_, setAndAdvance_new _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact setAndAdvance_other d base 8 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)
  · exact setAndAdvance_other d base 8 2 _ _ (by decide) <|
      setAndAdvance_other c base 6 2 _ _ (by decide) <|
        setAndAdvance_other b base 4 2 _ _ (by decide) <|
          setAndAdvance_other a base 2 2 _ _ (by decide) <|
            setAndAdvance_other s base 0 2 _ _ (by decide) inputs.outputReg
  · exact setAndAdvance_other d base 8 2 _ _ (by decide) <|
      setAndAdvance_other c base 6 2 _ _ (by decide) <|
        setAndAdvance_other b base 4 2 _ _ (by decide) <|
          setAndAdvance_other a base 2 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)
  · exact setAndAdvance_other d base 8 2 _ _ (by decide) <|
      setAndAdvance_other c base 6 2 _ _ (by decide) <|
        setAndAdvance_other b base 4 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)
  · exact setAndAdvance_other d base 8 2 _ _ (by decide) <|
      setAndAdvance_other c base 6 2 _ _ (by decide) (setAndAdvance_new _ _ _ _ _ _)

theorem wordPatchRegs (s : RAMMachine) (p value : Address) :
    (patchWord s p value).regs = s.regs := by
  unfold patchWord
  have loop : ∀ (xs : List Nat) (m : RAMMachine), (xs.foldl
      (fun q i => patchRAM q (p + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) m).regs =
      m.regs := by
    intro xs
    induction xs with
    | nil => intro m; rfl
    | cons i xs ih =>
      intro m
      simp only [List.foldl_cons, ih]
      rfl
  exact loop _ _

private theorem wordPatchMem (s t : RAMMachine) (p value : Address) (same : t.mem = s.mem) :
    (patchWord t p value).mem = (patchWord s p value).mem := by
  unfold patchWord
  have loop : ∀ (xs : List Nat) (s t : RAMMachine), t.mem = s.mem →
      (xs.foldl (fun q i => patchRAM q (p + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) t).mem =
      (xs.foldl (fun q i => patchRAM q (p + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s).mem := by
    intro xs
    induction xs with
    | nil => intros; assumption
    | cons i xs ih =>
      intro s t same
      simp only [List.foldl_cons]
      apply ih
      simp only [patchRAM, same]
  exact loop _ _ _ same

theorem finish (mapping : LinuxMapping) (base : Address) (initial s : RAMMachine)
    (runtime : Runtime mapping base initial) (stable : SameEnvironment initial s)
    (output physical value target : Address) (out : OutputRAM mapping base initial output physical)
    (pc : At base 34 s) (src : Arg.a1.has s value) (dst : Arg.a2.has s output)
    (link : initial.regs.get? .x1 = some target)
    (retAligned : Sail.BitVec.access target 0 = 0#1) :
    ∃ t, Traced base s (tailTrace base output) t ∧
      SameEnvironment (patchWord initial physical value) t ∧
      t.regs.get? .PC = some target ∧ Arg.a0.has t 0 := by
  let patched := patchWord initial physical value
  let a := put (patchWord (sequential s base 34 2) physical value) .PC (sitePC base 36)
  let b := setAndAdvance a base 36 2 .a0 0
  let t := put (put (sequential b base 38 2) .nextPC target) .PC target
  have pcA : At base 36 a := read_put _ _ _
  have pcB : At base 38 b := atAdvance _ _ _ _ _ _
  have step1 : retire.run s = .ok true a := by
    have step := storeStep (runtime.fetched s 34 stable pc (by decide)) output physical value
      (Arg.read _ _ _ (Arg.afterNext _ _ _ _ dst)) (Arg.read _ _ _ (Arg.afterNext _ _ _ _ src))
      (out.writable _ (nextSame initial s base 34 2 stable)) out.aligned
    erw [sitePlus base 34 2] at step
    exact step
  have stableA : SameEnvironment patched a := by
    refine ⟨wordPatchMem initial (sequential s base 34 2) physical value stable.1, ?_⟩
    intro r notPC notNext notArg
    unfold a patched sequential
    rw [read_put_other _ _ _ _ notPC, wordPatchRegs, wordPatchRegs, read_put_other _ _ _ _ notNext]
    exact stable.2 r notPC notNext notArg
  have stableB := stableA.trans (setAndAdvance_preserves a base 36 2 .a0 0)
  have step2 : retire.run a = .ok true b :=
    addiZero ((out.runtime value).fetched a 36 stableA pcA (by decide)) (by decide) 0 .a0 rfl
  have stableStage := nextSame patched b base 38 2 stableB
  have linkStage : (sequential b base 38 2).regs.get? .x1 = some target := by
    rw [stableStage.2 .x1 (by decide) (by decide) (by intro a; cases a <;> decide), wordPatchRegs]
    exact link
  have step3 : retire.run b = .ok true t :=
    returnStep ((out.runtime value).fetched b 38 stableB pcB (by decide)) target linkStage retAligned
      ((out.runtime value).compressed _ stableStage) (out.landing value _ stableStage)
  have stableT := stableStage.trans (putPC_preserves (sequential b base 38 2) target)
  exact ⟨t, traceStep runtime stable pc step1
      (traceStep (out.runtime value) stableA pcA step2
        (traceStep (out.runtime value) stableB pcB step3 (.nil _)))
      (observed := by simp [observe, event]; exact A2 dst), stableT,
    read_put _ _ _, putPC_retains _ _ _ _ (Arg.afterNext _ _ _ _ (setAndAdvance_new _ _ _ _ _ _))⟩

theorem pairsFrom_length (mapping : LinuxMapping) (p : Address) (n : Nat) :
    (pairsFrom mapping p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pairsFrom, ih]

theorem path_bound (es : List Quic.CrxTouches.Inspection) : (path es).length ≤ 8 * es.length := by
  induction es with
  | nil => decide
  | cons ins es ih => cases ins <;> simp [path] <;> omega

theorem fetchedExecution (mapping : LinuxMapping) (base : Address) (s : RAMMachine)
    (runtime : Runtime mapping base s)
    (ranges query output physical target : Address) (input : Inputs s ranges query output)
    (pc : At base 0 s) (link : s.regs.get? .x1 = some target)
    (retAligned : Sail.BitVec.access target 0 = 0#1)
    (readCount : ∀ stage, SameEnvironment s stage → LoadRAM mapping stage ranges)
    (readQuery : ReadPair mapping s query)
    (limit : (word mapping ranges).toNat ≤ 4)
    (readWindow : ReadWindow mapping s (ranges+8) (word mapping ranges).toNat)
    (write : OutputRAM mapping base s output physical) :
    let pairs := pairsFrom mapping (ranges+8) (word mapping ranges).toNat
    let value := result (pairAt mapping query) pairs
    let events := headTrace base ranges query ++
      scanTrace base (ranges+8) (scan (pairAt mapping query) pairs).1 ++ tailTrace base output
    ∃ t, Traced base s events t ∧
      SameEnvironment (patchWord s physical value) t ∧
      t.regs.get? .PC = some target ∧ Arg.a0.has t 0 ∧
      events.length ≤ 8 * ((word mapping ranges).toNat + 1) + 8 := by
  dsimp only
  obtain ⟨head, stable, entry⟩ := prologueExecution mapping base s s runtime (sameRefl s)
    ranges query output input pc readCount readQuery
  have count : BitVec.ofNat 64 (word mapping ranges).toNat = word mapping ranges := by
    rw [BitVec.ofNat_toNat]; simp
  have loopEntry : Loop base (prologue mapping base s ranges query) (ranges+8) (pairAt mapping query)
      (BitVec.ofNat 64 (word mapping ranges).toNat) output := by rwa [count]
  obtain ⟨b, loop, stableB, pcB, resultReg, outputReg⟩ :=
    scanExecution mapping base s runtime _ limit _ _ _ _ stable loopEntry readWindow
  rw [scan_result] at resultReg
  obtain ⟨t, epilogue, stableT, pcT, status⟩ := finish mapping base s b runtime stableB output
    physical _ target write pcB resultReg outputReg link retAligned
  refine ⟨t, appendSteps (appendSteps head loop) epilogue, stableT, pcT, status, ?_⟩
  let ins := (scan (pairAt mapping query) (pairsFrom mapping (ranges+8) (word mapping ranges).toNat)).1
  have pathLength := path_bound ins
  have inspect := scan_bound (pairAt mapping query) (pairsFrom mapping (ranges+8) (word mapping ranges).toNat)
  rw [pairsFrom_length] at inspect
  simp only [headTrace, tailTrace, List.length_append, List.length_cons, List.length_nil, traceLength]
  change ins.length ≤ _ at inspect
  change 5 + (path ins).length + 3 ≤ _
  omega

end Quic.CrxTouches.RISCV64
