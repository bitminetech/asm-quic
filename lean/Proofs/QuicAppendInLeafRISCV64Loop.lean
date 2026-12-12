import Proofs.QuicAppendInLeafRISCV64Memory

noncomputable section
namespace Quic.AppendIn.Leaf.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def byteTrace (base src dst : Word) : List Access :=
  [readAt base 44 src 1, writeAt base 48 dst 1, plain base 52, plain base 56, plain base 60, plain base 64]

def loopTrace (base src dst : Word) : Nat → List Access
  | 0 => []
  | n+1 => byteTrace base src dst ++ loopTrace base (src+1) (dst+1) n

theorem loopTraceLength (base src dst : Word) (n : Nat) :
    (loopTrace base src dst n).length = 6*n := by
  induction n generalizing src dst with
  | zero => rfl
  | succ n ih => simp [loopTrace, byteTrace, ih]; omega

private theorem shiftIndex (a : Word) (i : Nat) : atOffset (a+1) i = atOffset a (i+1) := by
  simpa [atOffset, Nat.add_comm] using offset_add a 1 i

theorem setByteAt (s : Guest) (m : RAMMachine) (a : Word) (b : Byte) :
    liveByte s (patchRAM m (s.physicalAt a) b) a = b := by simp [liveByte, patchRAM_at]

theorem setByteOther (entry : Loaded l s) (m : RAMMachine) (dst a : Word) (b : Byte)
    (inside : (stateRegion (key l s)).Contains dst) (apart : a ≠ dst) :
    liveByte s (patchRAM m (s.physicalAt dst) b) a = liveByte s m a := by
  unfold liveByte
  apply congrArg (fun x : Option Byte => x.getD 0)
  apply patchRAM_outside
  intro same
  exact apart (entry.noSynonym dst inside a (BitVec.eq_of_toNat_eq same.symm)).symm

theorem castCpu {i j : Nat} (eq : i = j) (c : Cursor l s i) :
    (eq ▸ c : Cursor l s j).cpu = c.cpu := by subst j; rfl

structure Iteration (l : Load .linuxRV) (s : Guest) (c : Cursor l s 44) (n : Nat) where
  next : Cursor l s (if n = 0 then 68 else 44)
  steps : Segment (continuation l) c.cpu [readAt l.actualEntry 44 (G.a1.get c.cpu) 1,
    writeAt l.actualEntry 48 (G.a4.get c.cpu) 1, plain l.actualEntry 52, plain l.actualEntry 56,
    plain l.actualEntry 60, plain l.actualEntry 64] next.cpu
  source : G.a1.get next.cpu = G.a1.get c.cpu + 1
  destination : G.a4.get next.cpu = G.a4.get c.cpu + 1
  count : (G.t1.get next.cpu).toNat = n
  state : G.a0.get next.cpu = G.a0.get c.cpu
  total : G.a3.get next.cpu = G.a3.get c.cpu
  mem : next.cpu.mem = (patchRAM c.cpu (s.physicalAt (G.a4.get c.cpu))
    (liveByte s c.cpu (G.a1.get c.cpu))).mem

def iteration (entry : Loaded l s) (c : Cursor l s 44) (n : Nat)
    (count : (G.t1.get c.cpu).toNat = n+1)
    (source : (sourceRegion (key l s)).Contains (G.a1.get c.cpu))
    (off : Nat) (bound : off < capacity)
    (dest : G.a4.get c.cpu = atOffset (key l s).state (8+off)) : Iteration l s c n := by
  let src := G.a1.get c.cpu
  let dst := G.a4.get c.cpu
  let value := loadResult s c.cpu (loadAddress c.cpu .a1 0) true
  let a := c.writeStage 4 .a5 value
  have eqSrc : loadAddress c.cpu .a1 0 = src := by
    change src + 0#64 = src
    simp
  have load := c.load entry (by decide) 0 .a1 .a5 true
    (by rw [eqSrc]; exact .inr ⟨rfl,source⟩) (by exact Nat.mod_one _) rfl
  have eqDst : G.a4.get a.cpu = dst := by simp [a,dst]
  have inside : (stateRegion (key l s)).Contains dst := by
    change (stateRegion (key l s)).Contains (G.a4.get c.cpu)
    rw [dest]
    exact inside_offset entry.geometry.validState (show 8+off < 8+capacity by omega)
  have safe : ¬ s.footprint (s.physicalAt dst).toNat := entry.writeUnprotected dst inside
  have grant : OrdinaryByteWrite (a.stage 4) (G.a4.get a.cpu) (s.physicalAt dst) := by
    rw [eqDst]
    change OrdinaryByteWrite (a.stage 4) (G.a4.get c.cpu) (s.physicalAt (G.a4.get c.cpu))
    rw [dest]
    exact entry.byteGrant _ (a.stageFrame 4) off bound
  let b := a.byteStage (s.physicalAt dst) ((G.a5.get a.cpu).truncate 8) safe
  have store := a.storeByte entry (by decide) .a5 .a4 (s.physicalAt dst) safe grant rfl
  let d := b.writeStage 4 .a1 (G.a1.get b.cpu + 1)
  have addSource := b.addi entry (by decide) 1 (some .a1) .a1 rfl
  let e := d.writeStage 4 .a4 (G.a4.get d.cpu + 1)
  have addDest := d.addi entry (by decide) 1 (some .a4) .a4 rfl
  let f := e.writeStage 4 .t1 (G.t1.get e.cpu + (-1#64))
  have subCount := e.addi entry (by decide) (-1) (some .t1) .t1 rfl
  have cnt : (G.t1.get f.cpu).toNat = n := by
    have before : G.t1.get e.cpu = G.t1.get c.cpu := by simp [e,d,b,a]
    rw [show G.t1.get f.cpu = G.t1.get e.cpu + (-1#64) by simp [f], before]
    have sub : G.t1.get c.cpu + (-1#64) = G.t1.get c.cpu - 1#64 := by bv_omega
    rw [sub, BitVec.toNat_sub, count]
    have bound := (G.t1.get c.cpu).isLt
    rw [count] at bound
    change (2^64 - 1 + (n+1)) % 2^64 = n
    rw [show 2^64 - 1 + (n+1) = 2^64+n by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let take := decide (n ≠ 0)
  have cond : branchCond (srcValue f.cpu (some .t1)) (srcValue f.cpu none) .BNE = take := by
    change (G.t1.get f.cpu != 0#64) = decide (n ≠ 0)
    have eq : G.t1.get f.cpu = 0#64 ↔ n = 0 := by
      rw [← BitVec.toNat_inj, cnt]
      rfl
    by_cases h : n = 0
    · simp [h, eq.mpr h]
    · have hn : G.t1.get f.cpu ≠ 0#64 := fun z => h (eq.mp z)
      simp [h, hn]
  let g := f.branchStage 4 44 take
  have loop := f.branch entry (by decide) 44 (by decide) (-20) .BNE (by simp)
    (some .t1) none take cond (branchTarget _ _ _ _ (by decide)) rfl
  have point : (if take then 44 else 64+4) = if n = 0 then 68 else 44 := by
    by_cases h : n = 0 <;> simp [take,h]
  let out : Cursor l s (if n = 0 then 68 else 44) := point ▸ g
  have outCpu : out.cpu = g.cpu := castCpu point g
  have seq := (((((load.join store).join addSource).join addDest).join subCount).join loop)
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outCpu]
    simpa only [List.cons_append, List.nil_append, eqSrc, eqDst] using seq
  · rw [outCpu]
    simp [g,f,e,d,b,a]
  · rw [outCpu]
    simp [g,f,e,d,b,a]
  · rw [outCpu, show G.t1.get g.cpu = G.t1.get f.cpu by simp [g]]
    exact cnt
  · rw [outCpu]
    simp [g,f,e,d,b,a]
  · rw [outCpu]
    simp [g,f,e,d,b,a]
  · rw [outCpu]
    simp only [g,f,e,d, Cursor.branchMem, Cursor.writeMem, b, byteMem]
    have val : (G.a5.get a.cpu).truncate 8 = liveByte s c.cpu src := by
      rw [show G.a5.get a.cpu = value by simp [a]]
      change (loadResult s c.cpu (loadAddress c.cpu .a1 0) true).truncate 8 = _
      rw [eqSrc]
      simp [loadResult, mappedBytes, view]
    simp only [val, patchRAM, a, Cursor.writeMem]
    rfl

structure LoopLoan (k : Public) (n : Nat) (c : RAMMachine) where
  remaining : (G.t1.get c).toNat = n
  sourceOff : Nat
  destOff : Nat
  source : G.a1.get c = atOffset k.src sourceOff
  dest : G.a4.get c = atOffset k.state (8+destOff)
  sourceEnd : sourceOff+n ≤ k.extent
  destEnd : destOff+n ≤ capacity

structure Copied (s : Guest) (n : Nat) (m t : RAMMachine) : Prop where
  state : G.a0.get t = G.a0.get m
  total : G.a3.get t = G.a3.get m
  copied : ∀ i < n, liveByte s t (atOffset (G.a4.get m) i) = liveByte s m (atOffset (G.a1.get m) i)
  other : ∀ a, (∀ i < n, a ≠ atOffset (G.a4.get m) i) → liveByte s t a = liveByte s m a

theorem copyLoop (entry : Loaded l s) (n : Nat)
    (c : Cursor l s (if n = 0 then 68 else 44)) (loan : LoopLoan (key l s) n c.cpu) :
    ∃ t : Cursor l s 68, Segment (continuation l) c.cpu
      (loopTrace l.actualEntry (G.a1.get c.cpu) (G.a4.get c.cpu) n) t.cpu ∧
      Copied s n c.cpu t.cpu := by
  induction n with
  | zero => exact ⟨c, .atEnd _, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let k := key l s
    have geometry : Geometry .linuxRV k := entry.geometry
    have sourceInside : (sourceRegion k).Contains (G.a1.get c.cpu) := by
      rw [loan.source]
      exact inside_offset (geometry.validReads _ (by simp [readLoans])) (show loan.sourceOff < k.extent by
        have hb : loan.sourceOff + (n+1) ≤ k.extent := loan.sourceEnd; omega)
    have off : loan.destOff < capacity := by have := loan.destEnd; omega
    let a := iteration entry c n loan.remaining sourceInside loan.destOff off loan.dest
    have newLoan : LoopLoan k n a.next.cpu := by
      refine ⟨a.count, loan.sourceOff+1, loan.destOff+1, ?_, ?_, ?_, ?_⟩
      · rw [a.source, loan.source, ← offset_add]; rfl
      · rw [a.destination, loan.dest]
        change atOffset (atOffset k.state (8 + loan.destOff)) 1 = _
        rw [offset_add]
        rfl
      · have hb : loan.sourceOff + (n+1) ≤ k.extent := loan.sourceEnd; omega
      · have := loan.destEnd; omega
    obtain ⟨t, path, data⟩ := ih a.next newLoan
    have steps := a.steps.join path
    have d := loan.destEnd
    have ss : loan.sourceOff + (n+1) ≤ k.extent := loan.sourceEnd
    have inside : (stateRegion k).Contains (G.a4.get c.cpu) := by
      rw [loan.dest]
      exact inside_offset geometry.validState (show 8+loan.destOff < 8+capacity by omega)
    have avoid (addr : Word) (h : addr ≠ G.a4.get c.cpu) : liveByte s a.next.cpu addr = liveByte s c.cpu addr := by
      exact (byteEqual s a.mem _).trans (setByteOther entry _ _ _ _ inside h)
    refine ⟨t, ?_, data.state.trans a.state, data.total.trans a.total, ?_, ?_⟩
    · simpa only [loopTrace, byteTrace, a.source, a.destination] using steps
    · intro i hi
      cases i with
      | zero =>
        simp only [show ∀ p : Word, atOffset p 0 = p by simp [atOffset]]
        rw [data.other _ (fun j hj => ?_)]
        · exact (byteEqual s a.mem _).trans (setByteAt s _ _ _)
        · rw [a.destination, shiftIndex, loan.dest, offset_add]
          intro eq
          have := offset_unique geometry.validState
            (show 8+loan.destOff < 8+capacity by omega)
            (show 8+loan.destOff+(j+1) < 8+capacity by omega) eq
          omega
      | succ j =>
        have old := data.copied j (by omega)
        rw [a.source, a.destination, shiftIndex, shiftIndex] at old
        rw [old]
        apply avoid
        intro eq
        have read : (sourceRegion k).Contains (atOffset (G.a1.get c.cpu) (j+1)) := by
          rw [loan.source, offset_add]
          exact inside_offset (geometry.validReads _ (by simp [readLoans]))
            (show loan.sourceOff+(j+1) < k.extent by omega)
        exact geometry.separate (sourceRegion k) (by simp [readLoans]) _ inside (eq ▸ read)
    · intro addr untouched
      rw [data.other _ (fun i hi => ?_)]
      · apply avoid
        simpa [atOffset] using untouched 0 (by omega)
      · rw [a.destination, shiftIndex]
        exact untouched (i+1) (by omega)

end Quic.AppendIn.Leaf.RISCV64
