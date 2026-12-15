import Expected.QuicTPIntARM64Finish
import Proofs.QuicTPIntARM64PublishFrame
import Proofs.QuicTPIntARM64PublishLoop
import Proofs.QuicTPIntARM64Restore
import Proofs.QuicTPIntARM64Capacity
import Proofs.QuicTPIntARM64Publish
import Proofs.QuicTPIntARM64Pipeline

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (frameImage word_roundtrip write64_canRead write64_canWrite)

set_option maxHeartbeats 2000000

private theorem appendFetched {base : Word} {s t u : State} {xs ys : List Observation}
    (first : Fetched base s xs t) (second : Fetched base t ys u) :
    Fetched base s (xs ++ ys) u := by
  induction first with
  | done => exact second
  | next live fetch _ ih => exact .next live fetch (ih second)

private theorem spanShift (a dst : Word) (n : Nat) :
    InSpan a (dst + 8) n → InSpan a dst (8+n) := by
  intro ⟨j, hj, eq⟩
  refine ⟨8+j, by omega, ?_⟩
  simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using eq

theorem canReadCells {m t : Memory} (a : Word) (k : Nat)
    (same : ∀ i, i < k → t.cells (copyAt a i) = m.cells (copyAt a i)) :
    t.canRead a k = m.canRead a k := by
  have both : t.allPerm (fun x => x.r) a k = m.allPerm (fun x => x.r) a k ∧
      t.allNoLazyFree a k = m.allNoLazyFree a k := by
    induction k generalizing a with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have first : t.cells a = m.cells a := by simpa [copyAt] using same 0 (by omega)
      have rest := ih (a + 1) (fun i hi => by
        have h := same (1+i) (by omega)
        simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using h)
      simp only [Memory.allPerm, Memory.perm, Memory.allNoLazyFree, Memory.isLazyFree, first]
      exact ⟨congrArg (fun b => _ && b) rest.1, congrArg (fun b => _ && b) rest.2⟩
  simp [Memory.canRead, both.1, both.2]

theorem canWriteCells {m t : Memory} (a : Word) (k : Nat)
    (same : ∀ i, i < k → t.cells (copyAt a i) = m.cells (copyAt a i)) :
    t.canWrite a k = m.canWrite a k := by
  unfold Memory.canWrite
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have first : t.cells a = m.cells a := by simpa [copyAt] using same 0 (by omega)
    simp only [Memory.allPerm, Memory.perm, first]
    have rest := ih (a+1) (fun i hi => by
      have h := same (1+i) (by omega)
      simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using h)
    exact congrArg (fun b => _ && b) rest

theorem read64Cells {m t : Memory} (a : Word)
    (same : ∀ i, i < 8 → t.cells (copyAt a i) = m.cells (copyAt a i)) :
    t.read64 a = m.read64 a := by
  unfold Memory.read64 Memory.read8
  have h0 : t.cells (a + 0#64) = m.cells (a + 0#64) := same 0 (by decide)
  have h1 : t.cells (a + 1#64) = m.cells (a + 1#64) := same 1 (by decide)
  have h2 : t.cells (a + 2#64) = m.cells (a + 2#64) := same 2 (by decide)
  have h3 : t.cells (a + 3#64) = m.cells (a + 3#64) := same 3 (by decide)
  have h4 : t.cells (a + 4#64) = m.cells (a + 4#64) := same 4 (by decide)
  have h5 : t.cells (a + 5#64) = m.cells (a + 5#64) := same 5 (by decide)
  have h6 : t.cells (a + 6#64) = m.cells (a + 6#64) := same 6 (by decide)
  have h7 : t.cells (a + 7#64) = m.cells (a + 7#64) := same 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem finish_equal : FinishExpected := by
  intro base s wire e
  obtain ⟨a, guard, apc, alive, asp, am, ax0, ax2, ar⟩ := capacity_equal base s e.image e.pc e.live
  have ax1 := ar 1 (by decide) (by decide)
  have ax22 := ar 22 (by decide) (by decide)
  have len : (stagedLength s).toNat = wire.length := by
    rw [e.length, BitVec.toNat_ofNat]
    have := e.bound
    omega
  rw [len] at apc
  have align (v : State) (sp : v.sp = s.sp) :
      (v.writeReg64 .sp (v.sp + 80)).spAligned = true := by
    simpa [State.writeReg64, State.spAligned, sp] using e.aligned
  have readSaved (v : State) (sp : v.sp = s.sp)
      (same : ∀ a, InSpan a s.sp 176 → v.mem.cells a = s.mem.cells a)
      (i : Fin 12) : v.mem.canRead (v.sp + BitVec.ofNat 64 (80+8*i.val)) 8 = true := by
    rw [sp]
    change v.mem.canRead (copyAt s.sp (80+8*i.val)) 8 = true
    have ib := i.isLt
    rw [canReadCells _ 8 (fun j hj => same _ ⟨80+8*i.val+j, by omega,
      by simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]⟩)]
    exact e.readable (80+8*i.val) 8 (by omega)
  have traceRestore (v : State) (sp : v.sp = s.sp) : restoreTrace base v = restoreTrace base s := by
    simp [restoreTrace, sp]
  by_cases short : (ptr s 21).toNat < wire.length
  · rw [if_pos short] at apc
    obtain ⟨t, tr, pc, live, sp, mem, stat, ambient, regs⟩ :=
      restore_equal base a (am.symm ▸ e.image) apc alive (align a asp)
        (readSaved a asp (fun p _ => congrArg (fun m : Memory => m.cells p) am))
    rw [asp, am] at pc regs
    rw [asp] at sp
    rw [traceRestore a asp] at tr
    exact ⟨t, _, appendFetched guard tr, pc, live, sp, ambient.trans (ar 18 (by decide) (by decide)), regs, by
      rw [if_pos short]; exact ⟨rfl, stat.trans ax0, mem.trans am⟩⟩
  · rw [if_neg short] at apc
    have w : a.mem.canWrite (ptr a 22) 8 = true := by
      rw [am, ax22]
      simpa [copyAt] using e.sink 0 8 (by decide)
    have sep : apart base 400 (ptr a 22) 8 := by
      rw [ax22]
      exact fun i hi j hj => e.codeSeparate i hi j (by omega)
    obtain ⟨b, header, bpc, blive, bsp, bm, bx0, br⟩ :=
      publish_setup_equal base a (am.symm ▸ e.image) apc alive w sep
    rw [ax22] at bx0
    have bx1 := (br 1 (by decide)).trans (ax1.trans e.source)
    have bx2 := (br 2 (by decide)).trans ax2
    rw [am, ax22, ax2, e.length] at bm
    have imageB : HasImage base b.mem := by
      rw [bm]
      exact frameImage s.mem [(ptr s 22, BitVec.ofNat 64 wire.length)] e.image
        (by intro p h; simp at h; subst p; simpa only [ax22] using sep)
    have loopEntry : PublishLoopEntry base b true wire.length := by
      refine ⟨bpc, imageB, blive, ?_, e.bound, ?_, ?_, ?_⟩
      · rw [bx2, len]
      · intro i k hk
        rw [bx1, bm]
        apply write64_canRead
        exact e.readable i k (by have := e.bound; omega)
      · intro i k hk
        rw [bx0, bm, write64_canWrite]
        have w := e.sink (8+i) k (by have := e.bound; omega)
        simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using w
      · rw [bx0]
        intro i hi j hj
        have h := e.codeSeparate i hi (8+j) (by have := e.bound; omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
    obtain ⟨c, loop, cpc, clive, csp, cx0, cm, cr⟩ := publish_loop_equal base b true wire.length loopEntry
    rw [bx0, bx1] at cm loop
    have fullSp := csp.trans (bsp.trans asp)
    have sourceSeparate (i : Nat) (hi : i < wire.length) :
        ¬ InSpan (copyAt s.sp i) (ptr s 22+8) wire.length := by
      intro overlap
      obtain ⟨j, hj, eq⟩ := spanShift _ _ _ overlap
      exact e.stackSeparate i (by have := e.bound; omega) j (by have := e.bound; omega) eq
    obtain ⟨copied, outside⟩ := publish_frame_equal s.sp (ptr s 22+8) true wire.length b.mem e.bound sourceSeparate
    have cb (p : Word) (h : ¬ InSpan p (ptr s 22+8) wire.length) : c.mem.cells p = b.mem.cells p := by
      rw [cm]
      exact outside p h
    have frame (p : Word) (h : ¬ InSpan p (ptr s 22) (8+wire.length)) : c.mem.cells p = s.mem.cells p := by
      rw [cb p (fun ov => h (spanShift _ _ _ ov)), bm, frameWord]
      intro ⟨j, hj, eq⟩
      exact h ⟨j, by omega, eq⟩
    have preserve (p : Word) (h : InSpan p s.sp 176) : c.mem.cells p = s.mem.cells p := by
      apply frame
      intro ov
      obtain ⟨i, hi, eq⟩ := h
      obtain ⟨j, hj, eq'⟩ := ov
      exact e.stackSeparate i hi j (by have := e.bound; omega) (eq.symm.trans eq')
    have imageC : HasImage base c.mem := by
      apply outsideImage words base _ e.image
      intro j hj
      apply frame
      intro ⟨i, hi, eq⟩
      exact e.codeSeparate j (by simpa using hj) i (by have := e.bound; omega) eq
    obtain ⟨t, tr, pc, live, sp, mem, stat, ambient, regs⟩ :=
      restore_equal base c imageC cpc clive (align c fullSp) (readSaved c fullSp preserve)
    rw [fullSp] at pc regs sp
    have savedValue (i : Nat) (ib : i+8 ≤ 176) :
        c.mem.read64 (s.sp + BitVec.ofNat 64 i) = s.mem.read64 (s.sp + BitVec.ofNat 64 i) := by
      apply read64Cells
      intro j hj
      exact preserve _ ⟨i+j, by omega, by simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]⟩
    rw [show s.sp + 88 = s.sp + BitVec.ofNat 64 88 by rfl, savedValue 88 (by decide)] at pc
    have restored (i : BitVec 5) (lo : 19 ≤ i.toNat) (hi : i.toNat ≤ 30) :
        ptr t i = s.mem.read64 (s.sp + BitVec.ofNat 64 (restoreOffset i.toNat)) := by
      rw [regs i lo hi, savedValue]
      unfold restoreOffset
      split <;> omega
    rw [traceRestore c fullSp] at tr
    have headerTrace : publishSetupTrace base a = publishSetupTrace base s := by
      exact congrArg (fun p : Word => ([⟨addr base 78, [], [(p, 8)]⟩, ⟨addr base 79, [], []⟩] : List Observation)) ax22
    rw [headerTrace] at header
    refine ⟨t, _, appendFetched (appendFetched (appendFetched guard header) loop) tr,
      pc, live, sp, ambient.trans ((cr 18 (by decide)).trans
        ((br 18 (by decide)).trans (ar 18 (by decide) (by decide)))), restored, ?_⟩
    rw [if_neg short]
    refine ⟨by simp only [List.append_assoc], stat.trans cx0, ?_, ?_, ?_⟩
    · rw [mem, read64Cells (m := b.mem), bm, word_roundtrip]
      intro j hj
      apply cb
      intro ⟨k, hk, eq⟩
      have cancel : BitVec.ofNat 64 j = BitVec.ofNat 64 (8+k) := by
        simp only [copyAt, BitVec.add_assoc] at eq
        bv_omega
      have h := congrArg BitVec.toNat cancel
      simp only [BitVec.toNat_ofNat] at h
      have := e.bound
      omega
    · intro i hi
      rw [mem, cm, copied i hi]
      have old : b.mem.cells (copyAt s.sp i) = s.mem.cells (copyAt s.sp i) := by
        rw [bm, frameWord]
        intro ⟨j, hj, eq⟩
        exact e.stackSeparate i (by have := e.bound; omega) j (by omega) eq
      simpa only [Memory.read8, old] using e.bytes i hi
    · intro p h
      rw [mem]
      exact frame p h

end Quic.TPInt.ARM64
