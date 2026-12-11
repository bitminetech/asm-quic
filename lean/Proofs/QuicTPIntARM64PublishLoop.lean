import Expected.QuicTPIntARM64PublishLoop
import Proofs.QuicTPIntARM64
import Proofs.QuicTPIntARM64Copy
import Proofs.QuicTPIntARM64Stage
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private def instructions : List Instr :=
  [.ret .lr, .addSubImm .W64 .SUBS .xzr .x2 8 false, .bCond .CC 20,
   .ldr .W64 .X64 false .x3 (.PostIndex .x1 8), .str .X64 .x3 (.PostIndex .x0 8),
   .addSubImm .W64 .SUB .x2 .x2 8 false, .b (-20), .cbz .W64 false .x2 20,
   .ldr .W32 .B8 false .x3 (.PostIndex .x1 1), .str .B8 .x3 (.PostIndex .x0 1),
   .addSubImm .W64 .SUB .x2 .x2 1 false, .b (-16), .moveWide .W64 .MOVZ .x0 0 0]

private theorem decoded : ∀ i : Fin 12,
    decode words[80+i.val]! = some instructions[i.val+1]! := by decide +kernel

private theorem fetchAt {base : Word} {s : State} (i : Fin 12)
    (pc : s.pc = publishSite base (i.val+1)) (image : HasImage base s.mem) :
    (program base).fetchMem s.mem s.pc = some instructions[i.val+1]! := by
  have index : 80+i.val < words.length := by have := i.isLt; change 80 + i.val < 100; omega
  have atPC : s.pc = addr base (80+i.val) := by
    rw [pc]
    simp only [publishSite]
    congr 1
    omega
  rw [atPC, fetch_equal.2.1 base _ ⟨_, index⟩ image]
  have h := decoded i
  rwa [getElem!_pos words _ index] at h

private theorem advance (base : Word) (i : Nat) :
    publishSite base i + 4#64 = publishSite base (i+1) := by
  simp [publishSite, addr, Nat.add_assoc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem subtract (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

private def comp (s : State) : PState := (AddWithCarry64 (ptr s 2) (~~~8#64) true).2

private theorem compareCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem step {base : Word} {s q t : State} {i : Instr} {trace : List Observation}
    (live : s.status = .Running) (fetch : (program base).fetchMem s.mem s.pc = some i)
    (ev : (program base).evalInst i s = q) (tail : Fetched base q trace t) :
    Fetched base s (observe s i :: trace) t := .next live fetch (ev.symm ▸ tail)

private theorem compareStep (base : Word) (s : State) :
    (program base).evalInst instructions[1]! s = (s.setPState (comp s)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, comp, ptr, evalAddSub, State.readReg, State.writeReg,
    State.setPState, State.writeReg, State.writeReg64]

private def StoredChunk (base : Word) (s : State) (wide : Bool) : Prop :=
  ∃ t, Fetched base s (publishChunkTrace base s wide) t ∧
    t.pc = publishSite base (publishHead wide) ∧ t.status = .Running ∧
    t.sp = s.sp ∧ t.mem = publishChunkMemory s wide ∧
    ptr t 0 = copyAt (ptr s 0) (publishWidth wide) ∧
    ptr t 1 = copyAt (ptr s 1) (publishWidth wide) ∧
    ptr t 2 = ptr s 2 - BitVec.ofNat 64 (publishWidth wide) ∧
    (∀ i : BitVec 5, 4 ≤ i.toNat → ptr t i = ptr s i)

private theorem wordChunk (base : Word) (s : State)
    (pc : s.pc = publishSite base 1) (img : HasImage base s.mem) (live : s.status = .Running)
    (enough : 8 ≤ (ptr s 2).toNat)
    (read : s.mem.canRead (ptr s 1) 8 = true) (write : s.mem.canWrite (ptr s 0) 8 = true)
    (sep : apart base 400 (ptr s 0) 8) : StoredChunk base s true := by
  let a := (s.setPState (comp s)).setPC (publishSite base 2)
  let b := a.setPC (publishSite base 3)
  let c := ((b.writeReg64 .x1 (ptr s 1 + 8)).writeReg64 .x3 (s.mem.read64 (ptr s 1))).setPC
    (publishSite base 4)
  let d := ((c.setMem (publishChunkMemory s true)).writeReg64 .x0 (ptr s 0 + 8)).setPC
    (publishSite base 5)
  let e := (d.writeReg64 .x2 (ptr s 2 - 8)).setPC (publishSite base 6)
  let t := e.setPC (publishSite base 1)
  have cmp : (program base).evalInst instructions[1]! s = a := by
    rw [compareStep]
    simp [a, State.advancePC, State.setPState, State.setPC, pc, advance]
  have flags : (comp s).c = true := by
    change 8 ≤ (ptr s 2#5).toNat at enough
    simpa [comp, enough] using compareCarry (ptr s 2) 8
  have skip : (program base).evalInst instructions[2]! a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags,
      a, b, State.setPState, State.advancePC, State.setPC, advance]
  have readReg : s.mem.canRead (s.regs.read 1#5) 8 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 0#5) 8 = true := write
  have load : (program base).evalInst instructions[3]! b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, ptr, readReg,
      a, b, c, State.readReg64, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC, advance]
  have store : (program base).evalInst instructions[4]! c = d := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.writeSized, ptr, writeReg, publishChunkMemory,
      a, b, c, d, State.setPState, State.advancePC, State.setPC, State.setMem, advance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have subEight (x : Word) : (AddWithCarry64 x 18446744073709551607#64 true).1 = x - 8#64 := subtract x 8
  have decrease : (program base).evalInst instructions[5]! d = e := by
    simp [instructions, Program.evalInst, execInstWithSvc, ptr, subEight, evalAddSub, State.readReg, State.writeReg,
      a, b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem, advance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have back : (program base).evalInst instructions[6]! e = t := by
    change e.setPC (publishSite base 6 + (-20#64)) = _
    have jump : publishSite base 6 + (-20#64) = publishSite base 1 := by
      change base + 340#64 + (-20#64) = base + 320#64
      bv_omega
    rw [jump]
  have after : HasImage base d.mem := by
    exact Quic.CloseTimer.ARM64.frameImage s.mem [(ptr s 0, s.mem.read64 (ptr s 1))] img
      (by intro p h; simp at h; subst p; exact sep)
  have walk := step live (fetchAt 0 (s := s) pc img) cmp
    (step live (fetchAt 1 (s := a) rfl img) skip
      (step live (fetchAt 2 (s := b) rfl img) load
        (step live (fetchAt 3 (s := c) rfl img) store
          (step live (fetchAt 4 (s := d) rfl after) decrease
            (step live (fetchAt 5 (s := e) rfl after) back (Fetched.done (base := base) t))))))
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [publishChunkTrace, observe, instructions, pc, a, b, c, d, e, ptr, State.setPState,
      State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using walk
  · intro i hi
    have h0 : i ≠ 0#5 := by bv_omega
    have h1 : i ≠ 1#5 := by bv_omega
    have h2 : i ≠ 2#5 := by bv_omega
    have h3 : i ≠ 3#5 := by bv_omega
    simp [t, a, b, c, d, e, ptr, State.setPC, State.setPState, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, h0, h1, h2, h3]

private theorem byteChunk (base : Word) (s : State)
    (pc : s.pc = publishSite base 7) (img : HasImage base s.mem) (live : s.status = .Running)
    (enough : 1 ≤ (ptr s 2).toNat)
    (read : s.mem.canRead (ptr s 1) 1 = true) (write : s.mem.canWrite (ptr s 0) 1 = true)
    (sep : apart base 400 (ptr s 0) 1) : StoredChunk base s false := by
  let b := s.setPC (publishSite base 8)
  let c := ((b.writeReg64 .x1 (ptr s 1 + 1)).writeReg64 .x3 ((s.mem.read8 (ptr s 1)).zeroExtend 64)).setPC
    (publishSite base 9)
  let d := ((c.setMem (publishChunkMemory s false)).writeReg64 .x0 (ptr s 0 + 1)).setPC
    (publishSite base 10)
  let e := (d.writeReg64 .x2 (ptr s 2 - 1)).setPC (publishSite base 11)
  let t := e.setPC (publishSite base 7)
  have nonzero : ptr s 2#5 ≠ 0#64 := by
    intro h
    change 1 ≤ (ptr s 2#5).toNat at enough
    simp [h] at enough
  have skip : (program base).evalInst instructions[7]! s = b := by
    change (if _ then _ else _) = _
    change s.readReg .W64 .x2 ≠ 0 at nonzero
    simp [nonzero, State.advancePC, State.setPC, pc, advance, b]
    intro h
    exact (nonzero h).elim
  have readReg : s.mem.canRead (s.regs.read 1#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 0#5) 1 = true := write
  have load : (program base).evalInst instructions[8]! b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, ptr, readReg,
      b, c, State.readReg64, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC, advance]
  have store : (program base).evalInst instructions[9]! c = d := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.writeSized, ptr, writeReg, publishChunkMemory,
      b, c, d, State.setPState, State.advancePC, State.setPC, State.setMem, advance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have subOne (x : Word) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := subtract x 1
  have decrease : (program base).evalInst instructions[10]! d = e := by
    simp [instructions, Program.evalInst, execInstWithSvc, ptr, subOne, evalAddSub, State.readReg, State.writeReg,
      b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem, advance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have back : (program base).evalInst instructions[11]! e = t := by
    change e.setPC (publishSite base 11 + (-16#64)) = _
    have jump : publishSite base 11 + (-16#64) = publishSite base 7 := by
      change base + 360#64 + (-16#64) = base + 344#64
      bv_omega
    rw [jump]
  have after : HasImage base d.mem := by
    refine copyImage _ img (fun j hj => ?_)
    simpa only [BitVec.add_zero] using sep j hj 0 (by decide)
  have walk := step live (fetchAt 6 (s := s) pc img) skip
    (step live (fetchAt 7 (s := b) rfl img) load
      (step live (fetchAt 8 (s := c) rfl img) store
        (step live (fetchAt 9 (s := d) rfl after) decrease
          (step live (fetchAt 10 (s := e) rfl after) back (Fetched.done (base := base) t)))))
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [publishChunkTrace, observe, instructions, pc, b, c, d, e, ptr, State.setPState,
      State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using walk
  · intro i hi
    have h0 : i ≠ 0#5 := by bv_omega
    have h1 : i ≠ 1#5 := by bv_omega
    have h2 : i ≠ 2#5 := by bv_omega
    have h3 : i ≠ 3#5 := by bv_omega
    simp [t, b, c, d, e, ptr, State.setPC, State.setPState, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, h0, h1, h2, h3]

theorem publish_chunk_equal : PublishChunkExpected := by
  intro base s wide
  cases wide
  · exact byteChunk base s
  · exact wordChunk base s

theorem publish_tail_gate_equal : PublishTailGateExpected := by
  intro base s pc image live bound
  let c := (s.setPState (comp s)).setPC (publishSite base 2)
  let t := c.setPC (publishSite base 7)
  have cmp : (program base).evalInst instructions[1]! s = c := by
    rw [compareStep]
    simp [c, State.advancePC, State.setPState, State.setPC, pc, advance]
  have off : (comp s).c = false := by
    have small : ¬ 8 ≤ (ptr s 2#5).toNat := Nat.not_le.mpr bound
    simpa [comp, small] using compareCarry (ptr s 2) 8
  have branch : (program base).evalInst instructions[2]! c = t := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, off, c, t,
      publishSite, addr, State.setPState, State.setPC, BitVec.add_assoc]
  have walk := step live (fetchAt 0 (s := s) pc image) cmp
    (step live (fetchAt 1 (s := c) rfl image) branch (Fetched.done (base := base) t))
  exact ⟨t, by simpa [observe, instructions, pc, c, State.setPState, State.setPC] using walk,
    rfl, live, rfl, rfl, fun _ => rfl⟩

theorem publish_end_equal : PublishEndExpected := by
  intro base s pc image live zero
  let q := s.setPC (publishSite base 12)
  let t := (q.writeReg64 .x0 0).setPC (addr base 92)
  have branch : (program base).evalInst instructions[7]! s = q := by
    change (if _ then _ else _) = _
    change s.readReg .W64 .x2 = 0 at zero
    simp [zero, pc, q, publishSite, addr, BitVec.add_assoc]
  have clearStatus : (program base).evalInst instructions[12]! q = t := by
    change (q.writeReg64 .x0 0).advancePC = t
    simp [q, t, addr, publishSite, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]
  have walk := step live (fetchAt 6 (s := s) pc image) branch
    (step live (fetchAt 11 (s := q) rfl image) clearStatus (Fetched.done (base := base) t))
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl, ?_⟩
  · simpa [observe, instructions, pc, q, State.setPC] using walk
  · intro i hi
    change i ≠ 0#5 at hi
    simp [t, q, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, hi]

private theorem appendFetched {base : Word} {s t u : State} {a b : List Observation}
    (first : Fetched base s a t) (second : Fetched base t b u) :
    Fetched base s (a ++ b) u := by
  induction first with
  | done => exact second
  | next live image _ ih => exact .next live image (ih second)

private theorem copyAtAdd (a : Word) (i j : Nat) :
    copyAt (copyAt a i) j = copyAt a (i+j) := by
  simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]

private theorem chunkImage {base : Word} {s : State} (wide : Bool) (image : HasImage base s.mem)
    (sep : apart base 400 (ptr s 0) (publishWidth wide)) :
    HasImage base (publishChunkMemory s wide) := by
  cases wide
  · refine copyImage _ image (fun j hj => ?_)
    simpa only [BitVec.add_zero] using sep j hj 0 (by decide)
  · exact Quic.CloseTimer.ARM64.frameImage s.mem [(ptr s 0, s.mem.read64 (ptr s 1))] image
      (by intro p h; simp at h; subst p; exact sep)

private theorem chunkReadable (wide : Bool) (s : State) (a : Word) (k : Nat)
    (read : s.mem.canRead a k = true) : (publishChunkMemory s wide).canRead a k = true := by
  cases wide
  · exact byteReadable _ _ _ _ _ read
  · exact Quic.CloseTimer.ARM64.write64_canRead _ _ _ _ _ read

private theorem chunkWritable (wide : Bool) (s : State) (a : Word) (k : Nat) :
    (publishChunkMemory s wide).canWrite a k = s.mem.canWrite a k := by
  cases wide
  · simp [publishChunkMemory, Memory.canWrite, bytePermissionRange]
  · exact Quic.CloseTimer.ARM64.write64_canWrite _ _ _ _ _

private theorem publishLoop (base : Word) (s : State) (wide : Bool) (n : Nat)
    (e : PublishLoopEntry base s wide n) :
    ∃ t, Fetched base s (publicationEvents base (ptr s 1) (ptr s 0) wide n) t ∧
      t.pc = addr base 92 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t 0 = 0 ∧
      t.mem = publicationMemory (ptr s 1) (ptr s 0) wide n s.mem ∧
      (∀ i : BitVec 5, 4 ≤ i.toNat → ptr t i = ptr s i) := by
  by_cases enough : publishWidth wide ≤ n
  · let width := publishWidth wide
    have sep : apart base 400 (ptr s 0) width := fun i hi j hj => e.codeSeparate i hi j (by omega)
    have pre : width ≤ (ptr s 2).toNat := by rwa [e.remaining]
    have load : s.mem.canRead (ptr s 1) width = true := by
      simpa [copyAt] using e.readable 0 width (by simpa using enough)
    have store : s.mem.canWrite (ptr s 0) width = true := by
      simpa [copyAt] using e.writable 0 width (by simpa using enough)
    obtain ⟨q, ran, pc, live, sp, mem, dst, src, count, preserved⟩ :=
      publish_chunk_equal base s wide e.pc e.image e.live pre load store sep
    have next : PublishLoopEntry base q wide (n-width) := by
      refine ⟨pc, by rw [mem]; exact chunkImage wide e.image sep, live, ?_,
        by have := e.bounded; omega, ?_, ?_, ?_⟩
      · have widthFits : width < 2^64 := by have := e.bounded; omega
        rw [count, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt widthFits, e.remaining]
        change (2^64 - width + n) % 2^64 = n - width
        have fits : 2^64 ≤ 2^64 - width + n := by omega
        rw [Nat.mod_eq_sub_mod fits]
        have normalized : 2^64 - width + n - 2^64 = n - width := by omega
        rw [normalized, Nat.mod_eq_of_lt (by have := e.bounded; omega)]
      · intro i k bound
        rw [mem, src, copyAtAdd]
        exact chunkReadable wide s _ _ (e.readable (width+i) k (by omega))
      · intro i k bound
        rw [mem, dst, copyAtAdd, chunkWritable]
        exact e.writable (width+i) k (by omega)
      · intro i hi j hj
        rw [dst]
        change _ ≠ copyAt (copyAt (ptr s 0) width) j
        rw [copyAtAdd]
        exact e.codeSeparate i hi (width+j) (by omega)
    obtain ⟨t, tail, exit, running, stack, status, effect, regs⟩ := publishLoop base q wide (n-width) next
    rw [src, dst] at tail
    refine ⟨t, ?_, exit, running, stack.trans sp, status, ?_, ?_⟩
    · rw [publicationEvents, if_pos enough]
      exact appendFetched ran tail
    · rw [publicationMemory, if_pos enough, effect, src, dst, mem]
      rfl
    · intro i hi
      exact (regs i hi).trans (preserved i hi)
  · cases wide
    · have empty : n = 0 := by simp [publishWidth] at enough; omega
      subst n
      have zero : ptr s 2 = 0 := BitVec.eq_of_toNat_eq e.remaining
      obtain ⟨t, ran, pc, live, sp, mem, status, regs⟩ :=
        publish_end_equal base s e.pc e.image e.live zero
      refine ⟨t, ?_, pc, live, sp, status, ?_, ?_⟩
      · rw [publicationEvents, if_neg enough]; exact ran
      · rw [publicationMemory, if_neg enough]; exact mem
      · intro i hi
        exact regs i (by intro eq; subst i; contradiction)
    · have small : (ptr s 2).toNat < 8 := by rw [e.remaining]; simpa [publishWidth] using enough
      obtain ⟨q, gate, pc, live, sp, mem, regs⟩ :=
        publish_tail_gate_equal base s e.pc e.image e.live small
      have next : PublishLoopEntry base q false n := by
        refine ⟨pc, by rw [mem]; exact e.image, live, ?_, e.bounded, ?_, ?_, ?_⟩
        · rw [regs]; exact e.remaining
        · rw [mem, regs]; exact e.readable
        · rw [mem, regs]; exact e.writable
        · rw [regs]; exact e.codeSeparate
      obtain ⟨t, ran, exit, running, stack, status, effect, kept⟩ := publishLoop base q false n next
      rw [regs, regs] at ran
      refine ⟨t, ?_, exit, running, stack.trans sp, status, ?_, ?_⟩
      · rw [publicationEvents, if_neg enough]
        exact appendFetched gate ran
      · rw [publicationMemory, if_neg enough]
        rw [regs, regs, mem] at effect
        exact effect
      · intro i hi
        exact (kept i hi).trans (regs i)
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

theorem publish_loop_equal : PublishLoopExpected := publishLoop

end Quic.TPInt.ARM64
