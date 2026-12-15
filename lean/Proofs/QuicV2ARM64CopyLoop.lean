import Requirements.QuicV2ARM64CopyLoop
import Proofs.QuicV2ARM64Copy

namespace Quic.V2.ARM64
open Arm64

private theorem fetchedAppend {p : Program} {s t u : State} {left right : List Quic.Vget.TraceEvent}
    (a : Quic.Vget.ARM64.Fetched p s left t) (b : Quic.Vget.ARM64.Fetched p t right u) :
    Quic.Vget.ARM64.Fetched p s (left ++ right) u := by
  induction a with
  | done => exact b
  | next run fetch _ ih => exact .next run fetch (ih b)

private theorem effectReads {m n : Memory} {src dst : Word} (i k : Nat) (initial : Memory)
    (same : ∀ j, i ≤ j → j < i + k →
      m.read8 (src + BitVec.ofNat 64 j) = n.read8 (src + BitVec.ofNat 64 j)) :
    copyEffect m src dst i k initial = copyEffect n src dst i k initial := by
  induction k generalizing i initial with
  | zero => rfl
  | succ remaining step =>
    simp only [copyEffect, same i (by omega) (by omega)]
    exact step (i + 1) _ (by intro j lo hi; exact same j (by omega) (by omega))

private theorem indexAfter {idx count : Word} (small : idx.toNat < count.toNat ∧ count.toNat ≤ 8) :
    (idx + 1#64).toNat = idx.toNat + 1 := by
  rw [BitVec.toNat_add]
  change (idx.toNat + 1) % 2^64 = idx.toNat + 1
  apply Nat.mod_eq_of_lt
  omega

private theorem writeRetains (m : Memory) (addr : Word) (v : BitVec 8) :
    (m.write8 addr v).canWrite addr 1 = m.canWrite addr 1 := by
  simp [Memory.canWrite, Memory.allPerm, Memory.perm, Memory.write8]
  cases h : m.cells addr with
  | none => simp [Memory.rawPerm, h]
  | some cell =>
    obtain ⟨perm, byte⟩ := cell
    cases perm <;> simp [Memory.rawPerm, h, Perm.rwx]

private theorem copyRun (base : Word) (remaining : Nat) (s : State) (e : CopyLoopEntry base s)
    (hr : (copyCount s).toNat - (copyIndex s).toNat = remaining) :
    ∃ t, platform t = platform s ∧ Quic.Vget.ARM64.Fetched (program base) s
        (copyEvents base (copySource s) (copyDestination s) (copyIndex s).toNat remaining) t ∧
      t.pc = base + 128 ∧ t.status = .Running ∧ t.sp = s.sp ∧ copySource t = copySource s ∧
      copyDestination t = copyDestination s ∧ copyCount t = copyCount s ∧ copyIndex t = copyCount s ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.mem = copyEffect s.mem (copySource s) (copyDestination s) (copyIndex s).toNat remaining s.mem := by
  induction remaining generalizing s with
  | zero =>
    have h := e.bounded.1
    omega
  | succ k ih =>
    have idx := e.bounded.1
    have idxWord : BitVec.ofNat 64 (copyIndex s).toNat = copyIndex s := by simp
    have copied : CopyEntry base s := by
      refine ⟨e.atLoop, e.running, e.bounded, ?_, ?_, e.image, ?_⟩
      · simpa [copyRead, idxWord] using e.input (copyIndex s).toNat idx
      · simpa [copyWrite, idxWord] using e.staging (copyIndex s).toNat idx
      · intro i hi
        simpa [copyWrite, Quic.Vget.relativeAddress, idxWord] using e.apartCode i hi (copyIndex s).toNat idx
    obtain ⟨q, kept, walk, running, stack, source, dest, count, index, mem, r19, r21, r22, position⟩ :=
      copy_iteration_fetched base s copied
    have nextIndex : (copyIndex q).toNat = (copyIndex s).toNat + 1 := by
      rw [index]
      exact indexAfter e.bounded
    have iterationEvents :
        copyEvents base (copySource s) (copyDestination s) (copyIndex s).toNat (k + 1) =
          copyTrace base s ++ copyEvents base (copySource s) (copyDestination s)
            ((copyIndex s).toNat + 1) k := by
      simp [copyEvents, copyTrace, copyRead, copyWrite, idxWord]
    have iterationEffect :
        copyEffect s.mem (copySource s) (copyDestination s) (copyIndex s).toNat (k + 1) s.mem =
          copyEffect s.mem (copySource s) (copyDestination s) ((copyIndex s).toNat + 1) k q.mem := by
      simp [copyEffect, mem, copyRead, copyWrite, idxWord]
    by_cases loop : (copyIndex s).toNat + 1 < (copyCount s).toNat
    · have still : (copyIndex q).toNat < (copyCount q).toNat := by rwa [nextIndex, count]
      have atLoop : q.pc = base + 108 := position.trans (if_pos loop)
      have sameInput (j : Nat) (hj : j < (copyCount s).toNat) :
          q.mem.cells (copySource s + BitVec.ofNat 64 j) =
            s.mem.cells (copySource s + BitVec.ofNat 64 j) := by
        have disjoint : copySource s + BitVec.ofNat 64 j ≠ copyWrite s := by
          simpa [Quic.Vget.relativeAddress, copyWrite, idxWord] using e.apartInput j hj (copyIndex s).toNat idx
        rw [mem]
        simp only [Memory.write8, if_neg disjoint]
      have next : CopyLoopEntry base q := by
        refine ⟨atLoop, running, ⟨still, by rw [count]; exact e.bounded.2⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          obtain ⟨align, perm, bytes⟩ := e.image i
          obtain ⟨permEq, byteEq⟩ := storeStable base s copied (s.mem.read8 (copyRead s)) i
          exact ⟨align, by rw [mem, permEq]; exact perm, by rw [mem, byteEq]; exact bytes⟩
        · rw [source, count]
          intro j hj
          have point : (∀ n, n < 1 → q.mem.cells (copySource s + BitVec.ofNat 64 j + BitVec.ofNat 64 n) =
              s.mem.cells (copySource s + BitVec.ofNat 64 j + BitVec.ofNat 64 n)) := by
            intro n hn
            have : n = 0 := by omega
            simpa [this] using sameInput j hj
          have properties := Quic.Vget.ARM64.stableAll _ 1 point
          rw [Memory.canRead, properties.1, properties.2]
          exact e.input j hj
        · rw [dest, count]
          intro j hj
          let addr := copyDestination s + BitVec.ofNat 64 j
          change q.mem.canWrite addr 1 = true
          rw [mem]
          by_cases eq : addr = copyWrite s
          · rw [eq, writeRetains, ← eq]
            exact e.staging j hj
          · have point : ∀ n, n < 1 →
                (s.mem.write8 (copyWrite s) (s.mem.read8 (copyRead s))).cells (addr + BitVec.ofNat 64 n) =
                  s.mem.cells (addr + BitVec.ofNat 64 n) := by
              intro n hn
              have : n = 0 := by omega
              simp [this, Memory.write8, eq]
            rw [Memory.canWrite, (Quic.Vget.ARM64.stableAll _ 1 point).1]
            exact e.staging j hj
        · simpa only [source, dest, count] using e.apartInput
        · simpa only [dest, count] using e.apartCode
      have rem : (copyCount q).toNat - (copyIndex q).toNat = k := by
        rw [count, nextIndex]
        omega
      obtain ⟨t, more, rest, tpc, trun, tsp, tsrc, tdst, tcount, tidx, rr19, rr21, rr22, tmem⟩ := ih q next rem
      refine ⟨t, more.trans kept, ?_, tpc, trun, tsp.trans stack, tsrc.trans source, tdst.trans dest,
        tcount.trans count, tidx.trans count, rr19.trans r19, rr21.trans r21, rr22.trans r22, ?_⟩
      · rw [source, dest, nextIndex] at rest
        rw [iterationEvents]
        exact fetchedAppend walk rest
      · rw [source, dest, nextIndex] at tmem
        rw [tmem, iterationEffect]
        apply effectReads
        intro j lower upper
        have hj : j < (copyCount s).toNat := by omega
        simp only [Memory.read8, sameInput j hj]
    · have only : k = 0 := by omega
      subst k
      have final : q.pc = base + 128 := position.trans (if_neg loop)
      have exactly : copyIndex q = copyCount s := by
        apply BitVec.eq_of_toNat_eq
        omega
      refine ⟨q, kept, ?_, final, running, stack, source, dest, count, exactly, r19, r21, r22, ?_⟩
      · rw [iterationEvents]
        simpa [copyEvents] using walk
      · rw [iterationEffect]
        rfl

theorem copy_loop_fetched : CopyLoopExpected := by
  intro base s e
  exact copyRun base _ s e rfl

#print axioms copy_loop_fetched

end Quic.V2.ARM64
