import Requirements.QuicV2ARM64Finish
import Proofs.QuicV2ARM64Publish
import Proofs.QuicV2ARM64Dispatch
import Proofs.QuicV2ARM64Empty

namespace Quic.V2.ARM64
open Arm64

set_option maxHeartbeats 1200000

theorem FetchedReturn.append {p : Program} {s t u : State} {xs ys : List Quic.Vget.TraceEvent}
    (first : FetchedReturn p s xs t) (second : FetchedReturn p t ys u) :
    FetchedReturn p s (xs ++ ys) u := by
  induction first with
  | done _ => exact second
  | next running fetch step _ ih => exact .next running fetch step (ih second)

theorem publishOutside (s : State) (a : Word)
    (apart : ∀ i, i < 24 → a ≠ Quic.Vget.relativeAddress (targetOutput s) i) :
    (publishMemory s).cells a = s.mem.cells a := by
  have later (off : Nat) (ho : off ≤ 16) (m : Memory) (v : Word) :
      (m.write64 (targetOutput s + BitVec.ofNat 64 off) v).cells a = m.cells a := by
    apply Quic.Vget.ARM64.stableCell
    intro i hi
    simpa only [Quic.Vget.relativeAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      using apart (off + i) (by omega)
  have first := later 0 (by decide) s.mem (firstValue s)
  rw [BitVec.add_zero] at first
  change (((s.mem.write64 (targetOutput s) (firstValue s)).write64
    (targetOutput s + 8#64) (secondValue s)).write64 (targetOutput s + 16#64)
      (nextCursor s - originalCursor s)).cells a = s.mem.cells a
  rw [later 16 (by decide), later 8 (by decide), first]

private theorem offsetBound (r : BitVec 5) (off : Word) (saved : (r, off) ∈ savedRegisters) :
    off.toNat ≤ 88 := by
  simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at saved
  rcases saved with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨_, rfl⟩ <;> decide

private theorem publishFrame (base : Word) (s : State) (e : PublishReturnEntry base s)
    (off : Word) (bound : off.toNat ≤ 88) :
    let addr := s.sp + off
    (publishMemory s).canRead addr 8 = s.mem.canRead addr 8 ∧
      (publishMemory s).read64 addr = s.mem.read64 addr := by
  dsimp only
  have stable (i : Nat) (hi : i < 8) :
      (publishMemory s).cells (s.sp + off + BitVec.ofNat 64 i) =
        s.mem.cells (s.sp + off + BitVec.ofNat 64 i) := by
    apply publishOutside
    intro k hk
    have bounded : off.toNat + i < 96 := by omega
    have n := e.frameSeparate (off.toNat + i) bounded k hk
    simpa only [Quic.Vget.relativeAddress, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]
      using n
  obtain ⟨perm, lazy⟩ := Quic.Vget.ARM64.stableAll (s.sp + off) 8 stable
  refine ⟨by rw [Memory.canRead, Memory.canRead, perm, lazy], ?_⟩
  simp only [Memory.read64, Memory.read8, stable 0 (by decide), stable 1 (by decide),
    stable 2 (by decide), stable 3 (by decide), stable 4 (by decide), stable 5 (by decide),
    stable 6 (by decide), stable 7 (by decide)]

private theorem publishImage (base : Word) (s : State) (e : PublishEntry base s)
    (i : Fin words.length) :
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ (publishMemory s).canExec p 4 = true ∧
      (publishMemory s).read32 p = words[i.val] := by
  have ⟨aligned, exec, stored⟩ := e.image i
  let p := base + BitVec.ofNat 64 (4 * i.val)
  have stable (j : Nat) (hj : j < 4) :
      (publishMemory s).cells (p + BitVec.ofNat 64 j) = s.mem.cells (p + BitVec.ofNat 64 j) := by
    apply publishOutside
    intro k hk
    have bound := i.isLt
    simpa only [p, Quic.Vget.relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]
      using e.separate (4 * i.val + j) (by omega) k hk
  obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll p 4 stable
  change p.toNat % 4 = 0 ∧ (publishMemory s).canExec p 4 = true ∧
    (publishMemory s).read32 p = words[i.val]
  change s.mem.canExec p 4 = true at exec
  change s.mem.read32 p = words[i.val] at stored
  refine ⟨aligned, ?_, ?_⟩
  · simp only [Memory.canExec, perm]
    exact exec
  · simp only [Memory.read32, Memory.read8, stable 0 (by decide), stable 1 (by decide),
      stable 2 (by decide), stable 3 (by decide)]
    exact stored

theorem publish_return_fetched : PublishReturnExpected := by
  intro base s e
  obtain ⟨t, kept, first, pc, running, stack, ok, memory⟩ := publish_fetched base s e.toPublishEntry
  have entry : RejectEntry base t := by
    refine ⟨running, ?_, ?_, ?_⟩
    · simpa only [State.spAligned, stack] using e.stackAligned
    · intro i
      simpa only [memory] using publishImage base s e.toPublishEntry i
    · intro r off member
      rw [memory, stack, (publishFrame base s e off (offsetBound r off member)).1]
      exact e.saves r off member
  obtain ⟨u, preserved, second, ret, run, mem, sp, status, saves⟩ := epilogue_fetched base t entry pc
  refine ⟨u, preserved.trans kept, first.append (by simpa only [stack] using second), ?_, run, mem.trans memory,
    by simpa only [stack] using sp, status.trans ok, ?_⟩
  · rw [ret, stack, memory, (publishFrame base s e 8 (by decide)).2]
  · intro r off member
    rw [saves r off member, stack, memory, (publishFrame base s e off (offsetBound r off member)).2]

theorem dispatch_empty_fetched : DispatchEmptyExpected := by
  intro base s e empty readable
  obtain ⟨t, kept, first, pc, running, stack, memory, _, _, _, _⟩ := dispatch_fetched base s e
  rw [if_neg (Nat.not_lt.mpr empty)] at pc
  have entry : RejectEntry base t := by
    refine ⟨running, ?_, ?_, ?_⟩
    · simpa only [State.spAligned, stack] using e.stackAligned
    · simpa only [memory] using e.image
    · simpa only [memory, stack] using readable
  obtain ⟨u, preserved, second, returned⟩ := empty_reject_fetched base t entry pc
  exact ⟨u, preserved.trans kept, first.append (by simpa only [stack] using second),
    by simpa only [Returned, memory, stack] using returned⟩

#print axioms publish_return_fetched
#print axioms dispatch_empty_fetched

end Quic.V2.ARM64
