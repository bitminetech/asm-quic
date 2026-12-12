import Proofs.QuicAppendInLeafRISCV64Loop

noncomputable section
namespace Quic.AppendIn.Leaf.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def entryCursor (entry : Loaded l s) : Cursor l s 0 :=
  ⟨s.machine, by simpa [atOffset] using entry.pc, by
    intro g
    apply entry.registers
    cases g <;> decide +kernel, frame_refl _ _⟩

def headers (k : Public) : List Access :=
  [readAt k.entry 0 k.state 8, readAt k.entry 4 k.length 8, plain k.entry 8, plain k.entry 12]
def checks (k : Public) : List Access := [plain k.entry 16, plain k.entry 20, plain k.entry 24]
def setup (k : Public) : List Access := [plain k.entry 28, plain k.entry 32, plain k.entry 36, plain k.entry 40]
def failTail (k : Public) : List Access := [plain k.entry 80, plain k.entry 84]
def passTail (k : Public) : List Access := [writeAt k.entry 68 k.state 8, plain k.entry 72, plain k.entry 76]

def trace (k : Public) : List Access :=
  if capacity < k.used then headers k ++ [plain k.entry 16] ++ failTail k
  else if capacity - k.used < k.count then headers k ++ checks k ++ failTail k
  else headers k ++ checks k ++ setup k ++ loopTrace k.entry k.src (dst k) k.count ++ passTail k

structure BeforeCheck (l : Load .linuxRV) (s : Guest) where
  c : Cursor l s 16
  path : Segment (continuation l) s.machine (headers (key l s)) c.cpu
  state : G.a0.get c.cpu = (key l s).state
  source : G.a1.get c.cpu = (key l s).src
  used : G.t0.get c.cpu = read64 s (key l s).state
  count : G.t1.get c.cpu = read64 s (key l s).length
  roomBase : G.t2.get c.cpu = 7440
  memory : c.cpu.mem = s.machine.mem

theorem arg0 (m : RAMMachine) : G.a0.get m = reg m .x10 := by
  simp only [G.get, G.reg, reg]
  cases m.regs.get? Register.x10 <;> rfl

theorem arg1 (m : RAMMachine) : G.a1.get m = reg m .x11 := by
  simp only [G.get, G.reg, reg]
  cases m.regs.get? Register.x11 <;> rfl

theorem arg2 (m : RAMMachine) : G.a2.get m = reg m .x12 := by
  simp only [G.get, G.reg, reg]
  cases m.regs.get? Register.x12 <;> rfl

def loadHeaders (entry : Loaded l s) : BeforeCheck l s := by
  let k := key l s
  let c := entryCursor entry
  have statePtr : loadAddress c.cpu .a0 0 = k.state := by
    change G.a0.get s.machine + 0#64 = k.state
    rw [arg0, BitVec.add_zero]
    rfl
  let u := loadResult s c.cpu (loadAddress c.cpu .a0 0) false
  let a := c.writeStage 4 .t0 u
  have loadUsed := c.load entry (by decide) 0 .a0 .t0 false
    (by rw [statePtr]; exact .inl ⟨rfl,.inl rfl⟩) (by rw [statePtr]; exact entry.geometry.stateAligned) rfl
  have lengthPtr : loadAddress a.cpu .a2 0 = k.length := by
    change G.a2.get a.cpu + 0#64 = k.length
    rw [BitVec.add_zero]
    simp [a]
    change G.a2.get s.machine = k.length
    exact arg2 _
  let n := loadResult s a.cpu (loadAddress a.cpu .a2 0) false
  let b := a.writeStage 4 .t1 n
  have loadLength := a.load entry (by decide) 0 .a2 .t1 false
    (by rw [lengthPtr]; exact .inl ⟨rfl,.inr rfl⟩) (by rw [lengthPtr]; exact entry.geometry.lengthAligned) rfl
  let d := b.writeStage 4 .t2 8192
  have hi := b.lui entry (by decide) 2 .t2 rfl
  let e := d.writeStage 4 .t2 (G.t2.get d.cpu + (-752#64))
  have lo := d.addi entry (by decide) (-752) (some .t2) .t2 rfl
  have seq := ((loadUsed.join loadLength).join hi).join lo
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa only [headers, List.cons_append, List.nil_append, statePtr, lengthPtr] using seq
  · simp [e,d,b,a]
    exact arg0 _
  · simp [e,d,b,a]
    exact arg1 _
  · have value : G.t0.get e.cpu = u := by simp [e,d,b,a]
    rw [value]
    change loadResult s c.cpu (loadAddress c.cpu .a0 0) false = _
    rw [statePtr]
    rfl
  · have value : G.t1.get e.cpu = n := by simp [e,d,b]
    rw [value]
    change loadResult s a.cpu (loadAddress a.cpu .a2 0) false = _
    rw [lengthPtr]
    rfl
  · simp [e,d]

theorem publishOther (entry : Loaded l s) (m : RAMMachine) (v a : Word)
    (apart : ∀ i < 8, a ≠ atOffset (key l s).state i) :
    liveByte s (patchWord m (s.physicalAt (key l s).state) v) a = liveByte s m a := by
  unfold liveByte
  apply congrArg (fun x : Option Byte => x.getD 0)
  apply patchWord_outside
  intro i hi eq
  apply apart i hi
  have addr : (s.physicalAt (key l s).state) + BitVec.ofNat 64 i =
      s.physicalAt (atOffset (key l s).state i) := (entry.countContiguous i hi).symm
  have physical := BitVec.eq_of_toNat_eq eq
  rw [addr] at physical
  exact (entry.noSynonym _ (inside_offset entry.geometry.validState (show i < 8+capacity by omega)) _ physical.symm).symm

theorem publishRead (entry : Loaded l s) (m : RAMMachine) (v : Word) :
    liveWord s (patchWord m (s.physicalAt (key l s).state) v) (key l s).state = v := by
  apply mappedBytes_of_word
  intro j hj
  change ((patchWord m (s.physicalAt (key l s).state) v).mem[
    (s.physicalAt (atOffset (key l s).state j)).toNat]?).getD 0 = _
  rw [entry.countContiguous j hj]
  exact congrArg (fun x : Option Byte => x.getD 0) (patchWord_byte m _ v j hj)

structure RunResult (k : Public) (s : Guest) (t : RAMMachine) : Prop where
  bounds : fits k.used k.count → reg t .x10 = 0 ∧
    liveWord s t k.state = BitVec.ofNat 64 (k.used+k.count) ∧
    ∀ i < k.count, liveByte s t (atOffset (dst k) i) = liveByte s s.machine (atOffset k.src i)
  reject : ¬ fits k.used k.count → reg t .x10 = 1 ∧ t.mem = s.machine.mem
  other : ∀ a, ¬ (countRegion k).Contains a → ¬ (destination k).Contains a →
    liveByte s t a = liveByte s s.machine a
  frame : ProtectedFrame s.footprint s.machine t
  shell : Shell s.machine t
  pc : t.regs.get? .PC = some k.resume

theorem fail (entry : Loaded l s) (c : Cursor l s 80) (mem : c.cpu.mem = s.machine.mem)
    (prefixRun : Segment (continuation l) s.machine es c.cpu)
    (bad : ¬ fits (key l s).used (key l s).count) :
    ∃ t, Steps (continuation l) s.machine (es ++ failTail (key l s)) t ∧ RunResult (key l s) s t := by
  let a := c.writeStage 4 .a0 1
  let t := retired (put (a.stage 4) .nextPC (continuation l)) (continuation l)
  have set := c.addi entry (by decide) 1 none .a0 rfl
  have ret := a.returnStep entry (by decide) rfl
  have run := (prefixRun.join set).appendTo ret.1
  have word : reg t .x10 = 1 := by
    rw [← arg0]
    unfold t retired
    rw [G.getPC, G.getNextPC]
    change G.a0.get (put a.cpu .nextPC _) = 1
    rw [G.getNextPC]
    simp [a]
  have ram : t.mem = s.machine.mem := mem
  refine ⟨t, ?_, (fun h => (bad h).elim), fun _ => ⟨word,ram⟩,
    fun a _ _ => byteEqual s ram a, ret.2, (prefixRun.join set).shell.trans (by rfl), read_put _ _ _⟩
  simpa only [failTail, List.append_assoc] using run

private theorem runFromHeaders (entry : Loaded l s) (h : BeforeCheck l s) :
    ∃ t, Steps (continuation l) s.machine (trace (key l s)) t ∧ RunResult (key l s) s t := by
  let k := key l s
  let c := h.c
  have used : (G.t0.get c.cpu).toNat = k.used := congrArg BitVec.toNat h.used
  have count : (G.t1.get c.cpu).toNat = k.count := congrArg BitVec.toNat h.count
  have first : branchCond (srcValue c.cpu (some .t2)) (srcValue c.cpu (some .t0)) .BLTU =
      decide (capacity < k.used) := by
    change decide ((G.t2.get c.cpu).toNat < (G.t0.get c.cpu).toNat) = _
    rw [h.roomBase, used]
    rfl
  by_cases invalid : capacity < k.used
  · let d := c.branchStage 4 80 true
    have branch := c.branch entry (by decide) 80 (by decide) 64 .BLTU (by simp)
      (some .t2) (some .t0) true (by simp [first, invalid]) (branchTarget _ _ _ _ (by decide)) rfl
    obtain ⟨t, steps, facts⟩ := fail entry d (by simpa [d] using h.memory)
      (h.path.join branch) (fun fit => (Nat.not_le_of_lt invalid) fit.1)
    exact ⟨t, by simpa [trace, invalid, k] using steps, facts⟩
  · let d := c.branchStage 4 80 false
    have branch := c.branch entry (by decide) 80 (by decide) 64 .BLTU (by simp)
      (some .t2) (some .t0) false (by simp [first, invalid]) (branchTarget _ _ _ _ (by decide)) rfl
    let e := d.writeStage 4 .t2 (arithmetic true (G.t2.get d.cpu) (G.t0.get d.cpu))
    have sub := d.arith entry (by decide) true .t2 .t0 .t2 rfl
    have checkedUsed : k.used ≤ capacity := by omega
    have roomNat : (G.t2.get e.cpu).toNat = capacity-k.used := by
      have room : G.t2.get e.cpu = 7440 - G.t0.get c.cpu := by
        simp [e,d,arithmetic]
        exact h.roomBase
      rw [room, BitVec.toNat_sub, used]
      change (2^64 - k.used + 7440) % 2^64 = capacity-k.used
      change k.used ≤ 7440 at checkedUsed
      change _ = 7440-k.used
      omega
    have eCount : (G.t1.get e.cpu).toNat = k.count := by simpa [e,d] using count
    have second : branchCond (srcValue e.cpu (some .t2)) (srcValue e.cpu (some .t1)) .BLTU =
        decide (capacity - k.used < k.count) := by
      change decide ((G.t2.get e.cpu).toNat < (G.t1.get e.cpu).toNat) = _
      rw [roomNat,eCount]
    have prefixRun := (h.path.join branch).join sub
    by_cases shortage : capacity - k.used < k.count
    · let f := e.branchStage 4 80 true
      have check := e.branch entry (by decide) 80 (by decide) 56 .BLTU (by simp)
        (some .t2) (some .t1) true (by simp [second, shortage]) (branchTarget _ _ _ _ (by decide)) rfl
      obtain ⟨t, steps, facts⟩ := fail entry f (by simpa [f,e,d] using h.memory)
        (prefixRun.join check) (fun fit => (Nat.not_le_of_lt shortage) fit.2)
      exact ⟨t, by simpa [trace, invalid, shortage, checks, k, List.append_assoc] using steps, facts⟩
    · let f := e.branchStage 4 80 false
      have check := e.branch entry (by decide) 80 (by decide) 56 .BLTU (by simp)
        (some .t2) (some .t1) false (by simp [second, shortage]) (branchTarget _ _ _ _ (by decide)) rfl
      have fit : fits k.used k.count := ⟨checkedUsed, by omega⟩
      have cap := capacity_sum fit
      let g := f.writeStage 4 .a3 (arithmetic false (G.t0.get f.cpu) (G.t1.get f.cpu))
      have total := f.arith entry (by decide) false .t0 .t1 .a3 rfl
      let j := g.writeStage 4 .a4 (G.a0.get g.cpu + 8)
      have dataStart := g.addi entry (by decide) 8 (some .a0) .a4 rfl
      let q := j.writeStage 4 .a4 (arithmetic false (G.a4.get j.cpu) (G.t0.get j.cpu))
      have dest := j.arith entry (by decide) false .a4 .t0 .a4 rfl
      have qState : G.a0.get q.cpu = k.state := by simpa [q,j,g,f,e,d] using h.state
      have qSrc : G.a1.get q.cpu = k.src := by simpa [q,j,g,f,e,d] using h.source
      have qCount : (G.t1.get q.cpu).toNat = k.count := by simpa [q,j,g,f,e,d] using count
      have qTotal : G.a3.get q.cpu = BitVec.ofNat 64 (k.used + k.count) := by
        simp [q,j,g,f,e,d,arithmetic]
        rw [BitVec.ofNat_add, ← used, ← count]
        simp
      have qDest : G.a4.get q.cpu = dst k := by
        simp [q,j,g,f,e,d,arithmetic]
        rw [show G.a0.get c.cpu = k.state from h.state]
        change k.state + 8 + G.t0.get c.cpu = atOffset k.state (8+k.used)
        rw [atOffset, BitVec.ofNat_add, ← used, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
        rfl
      let empty := decide (k.count = 0)
      have qCond : branchCond (srcValue q.cpu (some .t1)) (srcValue q.cpu none) .BEQ = empty := by
        change (G.t1.get q.cpu == 0#64) = decide (k.count = 0)
        have eq : G.t1.get q.cpu = 0#64 ↔ k.count = 0 := by
          rw [← BitVec.toNat_inj, qCount]; rfl
        by_cases no : k.count = 0 <;> simp [no, eq]
      let y := q.branchStage 4 68 empty
      have skip := q.branch entry (by decide) 68 (by decide) 28 .BEQ (by simp)
        (some .t1) none empty qCond (branchTarget _ _ _ _ (by decide)) rfl
      have point : (if empty then 68 else 40+4) = if k.count = 0 then 68 else 44 := by
        by_cases no : k.count = 0 <;> simp [empty,no]
      let start : Cursor l s (if k.count = 0 then 68 else 44) := point ▸ y
      have startEq : start.cpu = y.cpu := castCpu point y
      have ys : G.a0.get start.cpu = k.state := by rw [startEq]; simpa [y] using qState
      have ysrc : G.a1.get start.cpu = k.src := by rw [startEq]; simpa [y] using qSrc
      have ydst : G.a4.get start.cpu = dst k := by rw [startEq]; simpa [y] using qDest
      have ytotal : G.a3.get start.cpu = BitVec.ofNat 64 (k.used+k.count) := by
        rw [startEq]; simpa [y] using qTotal
      have ymem : start.cpu.mem = s.machine.mem := by
        rw [startEq]; simpa [y,q,j,g,f,e,d] using h.memory
      have seq := ((((prefixRun.join check).join total).join dataStart).join dest).join skip
      have path : Segment (continuation l) s.machine
          (headers k ++ checks k ++ setup k) start.cpu := by
        rw [startEq]
        simpa [checks,setup,k,List.append_assoc] using seq
      have loan : LoopLoan k k.count start.cpu := by
        refine ⟨?_, 0, k.used, ?_, ydst, ?_, cap⟩
        · rw [startEq]; simpa [y] using qCount
        · simpa [atOffset] using ysrc
        · simpa using entry.geometry.sourceExtent
      obtain ⟨out, loop, copied⟩ := copyLoop entry k.count start loan
      have outState := copied.state.trans ys
      have outTotal := copied.total.trans ytotal
      have storage (i : Nat) (hi : i < 8) : (stateRegion k).Contains (atOffset k.state i) :=
        inside_offset entry.geometry.validState (show i < 8+capacity by omega)
      have safe (i : Nat) (hi : i < 8) : ¬ s.footprint (atOffset (s.physicalAt k.state) i).toNat := by
        change ¬ s.footprint (atOffset (s.physicalAt (key l s).state) i).toNat
        rw [← entry.countContiguous i hi]
        exact entry.writeUnprotected _ (storage i hi)
      have grant : OrdinaryWordWrite (out.stage 4) (G.a0.get out.cpu) (s.physicalAt k.state) := by
        rw [outState]
        exact entry.countGrant _ (out.stageFrame 4)
      let p := out.wordStage (s.physicalAt k.state) (G.a3.get out.cpu) safe
      have publish := out.storeWord entry (by decide) .a3 .a0 _ safe grant
        (by rw [outState]; exact entry.geometry.stateAligned) rfl
      let w := p.writeStage 4 .a0 0
      have set := p.addi entry (by decide) 0 none .a0 rfl
      let t := retired (put (w.stage 4) .nextPC (continuation l)) (continuation l)
      have ret := w.returnStep entry (by decide) rfl
      have preEnd := (((path.join loop).join publish).join set)
      have final := preEnd.appendTo ret.1
      have memory : t.mem = (patchWord out.cpu (s.physicalAt k.state) (G.a3.get out.cpu)).mem :=
        wordMem out _ _ safe
      have notHeader (i : Nat) (hi : i < k.count) (j : Nat) (hj : j < 8) :
          atOffset (dst k) i ≠ atOffset k.state j := by
        rw [at_dst]
        intro eq
        have := offset_unique entry.geometry.validState (show 8 + k.used + i < 8+capacity by omega)
          (show j < 8+capacity by omega) eq
        omega
      refine ⟨t, ?_, ?_, fun no => (no fit).elim, ?_, ret.2,
        preEnd.shell.trans (by rfl), read_put _ _ _⟩
      · rw [outState, ysrc, ydst] at final
        simpa [trace, invalid, shortage, passTail, k, List.append_assoc] using final
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [← arg0]
          unfold t retired
          rw [G.getPC, G.getNextPC]
          change G.a0.get (put w.cpu .nextPC _) = 0
          rw [G.getNextPC]
          simp [w]
        · exact (liveWord_mem memory _).trans ((publishRead entry _ _).trans outTotal)
        · intro i hi
          refine (byteEqual s memory _).trans ((publishOther entry _ _ _ (notHeader i hi)).trans ?_)
          have eq := copied.copied i hi
          rw [ydst,ysrc] at eq
          exact eq.trans (byteEqual s ymem _)
      · intro addr nh nd
        refine (byteEqual s memory _).trans ((publishOther entry _ _ _ (fun i hi => ?_)).trans ?_)
        · intro eq
          apply nh
          rw [eq]
          apply inside_offset _ hi
          change k.state.toNat + 8 ≤ 2^64
          have valid := entry.geometry.validState
          change k.state.toNat + (8+capacity) ≤ 2^64 at valid
          omega
        · rw [copied.other _ (fun i hi => ?_)]
          · exact byteEqual s ymem _
          · rw [ydst]
            intro eq
            exact nd (eq.symm ▸ inside_offset (dst_valid entry.geometry.validState fit (Nat.zero_lt_of_lt hi)) hi)

theorem run (entry : Loaded l s) :
    ∃ t, Steps (continuation l) s.machine (trace (key l s)) t ∧ RunResult (key l s) s t :=
  runFromHeaders entry (loadHeaders entry)

end Quic.AppendIn.Leaf.RISCV64
