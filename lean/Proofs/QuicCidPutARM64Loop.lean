import Proofs.QuicCidPutARM64Chunk

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

private theorem writeNoLazy (m : Memory) (p : BitVec 64) (f : BitVec 8) (q : BitVec 64)
    (n : Nat) (safe : m.allNoLazyFree q n = true) : (m.write8 p f).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at safe ⊢
    refine ⟨?_, ih _ safe.2⟩
    by_cases h : q = p
    · subst q
      cases hp : m.rawPerm p <;> simp [Memory.write8, Memory.isLazyFree, hp]
    · simpa [Memory.write8, Memory.isLazyFree, h] using safe.1

private theorem setupNoLazy (s : State) (words : Nat) (p : BitVec 64) (width : Nat)
    (safe : s.mem.allNoLazyFree p width = true) :
    (setupMemory s words).allNoLazyFree p width = true := by
  induction words with
  | zero => exact safe
  | succ w ih =>
    simp only [setupMemory, Memory.write64]
    repeat apply writeNoLazy
    exact ih

structure Loop {os : OS} (load : Load os.profile) (s now : State) (done remaining : Nat) : Prop where
  pc : now.pc = site load.actualEntry 6
  source : now.readReg64 .x0 = address (s.readReg64 .x0) done
  destination : now.readReg64 .x2 = address (s.readReg64 .x2) (8 + done)
  count : now.readReg64 .x3 = BitVec.ofNat 64 remaining
  copied : Copied (setupMemory s 4).read8 now.mem.read8
    (address (s.readReg64 .x2) 8) (s.readReg64 .x0) done
  same : ambient now = ambient s
  frame : ∀ r, r ≠ 0#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → now.regs.regs r = s.regs.regs r
  image : HasImage load.actualEntry now.mem
  permissions : ∀ a, now.mem.perm a = s.mem.perm a
  noLazy : ∀ a width, s.mem.allNoLazyFree a width = true → now.mem.allNoLazyFree a width = true

theorem initialLoop {os : OS} {load : Load os.profile} {s : State} (h : Entry load s) :
    Loop load s (setupState s 6) 0 (key load s).count := by
  constructor
  · change site s.pc 6 = _
    rw [h.pc]
  · simp [setupState, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.write, RegFile.read, address]
  · rfl
  · simp [setupState, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.write, RegFile.read, key]
  · exact Quic.Copy.copied_zero _ _ _
  · rfl
  · intro r _ h2 h3 _
    exact setupRegFrame h2 h3
  · exact setupLoaded h 4 (by decide)
  · exact setupPerm _ _
  · exact setupNoLazy _ _

theorem transfersSucc (p : Public) (first count : Nat) :
    transfers p first (count + 1) = transfer p first ++ transfers p (first + 1) count := by
  simp [transfers, List.range_succ_eq_map, List.flatMap_map, Nat.add_assoc, Nat.add_comm 1]

theorem repeatLoop {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (done remaining : Nat) (total : done + remaining = (key load s).count)
    {now : State} (loop : Loop load s now done remaining) :
    ∃ out : State, Executes load.actualEntry (transfers (key load s) done remaining ++ suffix (key load s)) now out ∧
      abi load s out ∧ ambient out = ambient s ∧
      Copied (setupMemory s 4).read8 out.mem.read8
        (address (s.readReg64 .x2) 8) (s.readReg64 .x0) (key load s).count := by
  let p := key load s
  change done + remaining = p.count at total
  have small : p.count ≤ 20 := h.geometry.countBound
  have fit : p.dst.toNat + 32 ≤ 2^64 := h.geometry.dstValid
  have payload : (address p.dst 8).toNat = p.dst.toNat + 8 :=
    Quic.Copy.address_toNat _ _ (by omega)
  have live : now.status = .Running :=
    (congrArg State.status loop.same).trans h.running
  induction remaining generalizing done now with
  | zero =>
    have n := Nat.add_zero done
    have allDone : done = (key load s).count := n.symm.trans total
    subst done
    let out := (now.writeReg64 .x0 0).setPC (now.readReg64 .lr)
    refine ⟨out, ?_, ?_, loop.same, loop.copied⟩
    · exact returnSteps _ _ loop.pc loop.image live loop.count
    · refine ⟨?_, live, ?_, ?_⟩
      · have lr := loop.frame 30 (by decide) (by decide) (by decide) (by decide)
        change now.readReg64 .lr = continuation load
        exact lr.trans h.link
      · simp [out, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
      · intro r h0 h2 h3 h4
        simpa [out, State.setPC, State.writeReg64, RegFile.write, h0] using
          loop.frame r h0 h2 h3 h4
  | succ left ih =>
    have inside : 8 + done < 32 := by change done + (left + 1) = p.count at total; omega
    have apart (j : Nat) (hj : j < 52) : now.readReg64 .x2 ≠ address load.actualEntry j := by
      intro clash
      rw [loop.destination] at clash
      have wr : (region p.dst 32).Contains (address load.actualEntry j) :=
        clash ▸ insideOf h.geometry.dstValid inside
      have code : (region p.entry (imageSize os.profile + if os.profile = .linuxRV then 2 else 0)).Contains
          (address load.actualEntry j) := by
        apply insideOf h.geometry.codeValid
        cases os <;> exact hj
      exact h.geometry.separatedImage _ wr code
    have nonzero : now.readReg64 .x3 ≠ 0 := by
      rw [loop.count]
      intro zero
      have leftSmall : left + 1 < 2^64 := by omega
      have nzero := congrArg BitVec.toNat zero
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftSmall] at nzero
    have read : now.mem.canRead (now.readReg64 .x0) 1 = true := by
      rw [loop.source]
      unfold Memory.canRead
      rw [allPermCongr loop.permissions]
      have available : done < (key load s).count := by change done < p.count; omega
      have safe := h.readableSource done available
      rw [Memory.canRead, Bool.and_eq_true] at safe
      rw [Bool.and_eq_true]
      exact ⟨safe.1, loop.noLazy _ _ safe.2⟩
    have write : now.mem.canWrite (now.readReg64 .x2) 1 = true := by
      rw [loop.destination]
      unfold Memory.canWrite
      rw [allPermCongr loop.permissions]
      exact h.writableRecord (8+done) inside
    let next := chunkAfter load.actualEntry now
    have nextCopy : Copied (setupMemory s 4).read8 next.mem.read8
        (address (s.readReg64 .x2) 8) (s.readReg64 .x0) (done+1) := by
      have dfit : (address (s.readReg64 .x2) 8).toNat + p.count ≤ 2^64 := by
        change (address p.dst 8).toNat + p.count ≤ 2^64
        omega
      have safe : Quic.Copy.ForwardSafe (address (s.readReg64 .x2) 8) (s.readReg64 .x0) p.count := by
        refine Or.inr (fun a wr => h.geometry.separatedSource a ?_)
        change Inside (address p.dst 8) p.count a at wr
        change Inside p.dst 32 a
        unfold Inside at wr ⊢
        omega
      refine Quic.Copy.extend dfit h.geometry.srcValid safe loop.copied (by omega) ?_ ?_
      · intro j hj
        have eq : j = 0 := by omega
        subst j
        change (chunkMemory now).read8 (address (address (s.readReg64 .x2) 8) (done + 0)) =
          now.mem.read8 (address (s.readReg64 .x0) (done + 0))
        rw [Nat.add_zero, addressOf, ← loop.destination, ← loop.source, chunkMemory, readSame]
      · intro a away
        change (chunkMemory now).read8 a = now.mem.read8 a
        apply readDifferent
        rw [loop.destination]
        simpa only [Nat.add_zero, addressOf] using away 0 (by decide)
    have nextReg := chunkRegisters load.actualEntry now
    have nextLoop : Loop load s next (done+1) left := by
      refine ⟨rfl, ?_, ?_, ?_, nextCopy, loop.same, ?_, preserveImage loop.image apart _, ?_, ?_⟩
      · exact nextReg.1.trans (by rw [loop.source, addressOf])
      · exact nextReg.2.1.trans (by rw [loop.destination, addressOf, Nat.add_assoc])
      · rw [nextReg.2.2, loop.count, BitVec.ofNat_add]
        bv_omega
      · intro r h0 h2 h3 h4
        exact (chunkFrame _ now r h0 h2 h3 h4).trans (loop.frame r h0 h2 h3 h4)
      · intro a
        change (chunkMemory now).perm a = _
        rw [chunkMemory, unchangedPerm, loop.permissions]
      · intro a width safe
        change (chunkMemory now).allNoLazyFree a width = true
        exact writeNoLazy _ _ _ _ _ (loop.noLazy _ _ safe)
    have iteration : Executes load.actualEntry (transfer p done) now next := by
      simpa only [transfer, loop.source, loop.destination] using
        chunk _ now loop.pc loop.image live nonzero read write apart
    have nextLive : next.status = .Running :=
      (congrArg State.status nextLoop.same).trans h.running
    have nextTotal : done+1+left = p.count := by omega
    have rest : ∃ out : State, Executes load.actualEntry
        (transfers (key load s) (done+1) left ++ suffix (key load s)) next out ∧
        abi load s out ∧ ambient out = ambient s ∧
        Copied (setupMemory s 4).read8 out.mem.read8 (address (s.readReg64 .x2) 8)
          (s.readReg64 .x0) (key load s).count := by
      apply ih (done := done+1) (now := next)
      all_goals first | exact nextLive | exact nextTotal | exact nextLoop
    obtain ⟨out, tail, post⟩ := rest
    refine ⟨out, ?_, post⟩
    rw [transfersSucc, List.append_assoc]
    exact followedBy iteration tail

end Quic.CidPut.ARM64
