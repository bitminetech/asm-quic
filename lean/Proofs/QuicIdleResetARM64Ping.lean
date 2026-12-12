import Proofs.QuicIdleResetARM64Active

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

theorem pingMultiply (base : Word) (s : State) (pc : s.pc = addr base 50)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s
        (([50,51,52,53,54,55] ++ if maxMilliseconds < (ptr s 9).toNat then [] else [56,57]).map
          (plain base)) t ∧
      t.pc = addr base (if maxMilliseconds < (ptr s 9).toNat then 64 else 58) ∧
      t.status = .Running ∧
      (¬ maxMilliseconds < (ptr s 9).toNat → ptr t 9 = ptr s 9 * 1000) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ i, i ≠ 9 → i ≠ 11 → ptr t i = ptr s i := by
  let limit : Word := 0x4189374bc6a7ef
  let q51 := (put s 11 0xa7ef).setPC (addr base 51)
  let q52 := (put q51 11 0x4bc6a7ef).setPC (addr base 52)
  let q53 := (put q52 11 0x89374bc6a7ef).setPC (addr base 53)
  let q54 := (put q53 11 limit).setPC (addr base 54)
  have step50 : Fetched (program base) s [plain base 50] q51 :=
    moveWideStep base 50 s _ .MOVZ 0xa7ef 0 11 (by decide) image live pc (by decide +kernel) rfl
  have step51 : Fetched (program base) q51 [plain base 51] q52 := by
    apply moveWideStep base 51 q51 _ .MOVK 0x4bc6 16 11 (by decide) image live rfl (by decide +kernel)
    change put q51 11 _ = _
    simp only [q51, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  have step52 : Fetched (program base) q52 [plain base 52] q53 := by
    apply moveWideStep base 52 q52 _ .MOVK 0x8937 32 11 (by decide) image live rfl (by decide +kernel)
    change put q52 11 _ = _
    simp only [q52, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  have step53 : Fetched (program base) q53 [plain base 53] q54 := by
    apply moveWideStep base 53 q53 _ .MOVK 0x41 48 11 (by decide) image live rfl (by decide +kernel)
    change put q53 11 _ = _
    simp only [q53, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  let q55 := (q54.setPState (cmp (ptr q54 9) (ptr q54 11))).setPC (addr base 55)
  have step54 : Fetched (program base) q54 [plain base 54] q55 :=
    cmpStep base 54 q54 9 11 (by decide) image live rfl (by decide +kernel)
  have start : Fetched (program base) s ([50,51,52,53,54].map (plain base)) q55 :=
    append step50 (append step51 (append step52 (append step53 step54)))
  have q55a : ptr q54 9 = ptr s 9 := by
    simp only [q54, q53, q52, q51, getSetPC, getPutNe _ 11 9 _ (by decide) (by decide)]
  have q55b : ptr q54 11 = limit := by
    change ptr (put q53 11 limit) 11 = _
    rw [getPutSelf _ _ _ (by decide)]
  have hLimit : limit.toNat = maxMilliseconds := by decide
  have hinge := branchHi base 55 q55 (ptr q54 9) (ptr q54 11) (by decide)
    image live rfl rfl 36 64 (by decide) (by decide +kernel)
  rw [q55a, q55b, hLimit] at hinge
  by_cases hi : maxMilliseconds < (ptr s 9).toNat
  · simp only [if_pos hi] at hinge ⊢
    refine ⟨_, append start hinge, rfl, live, fun h => False.elim (h hi), rfl, rfl, ?_⟩
    intro i _ r11
    change ptr (put q53 11 limit) i = _
    simp only [getPutNe _ 11 _ _ (by decide) r11]
    change ptr (put q52 11 0x89374bc6a7ef) i = _
    simp only [getPutNe _ 11 _ _ (by decide) r11]
    change ptr (put q51 11 0x4bc6a7ef) i = _
    simp only [getPutNe _ 11 _ _ (by decide) r11]
    change ptr (put s 11 0xa7ef) i = _
    simp only [getPutNe _ 11 _ _ (by decide) r11]
  · simp only [if_neg hi] at hinge ⊢
    let q56 := q55.setPC (addr base 56)
    let q57 := (put q56 11 1000).setPC (addr base 57)
    let q58 := (put q57 9 (ptr s 9 * 1000)).setPC (addr base 58)
    have step56 : Fetched (program base) q56 [plain base 56] q57 :=
      moveWideStep base 56 q56 _ .MOVZ 1000 0 11 (by decide) image live rfl (by decide +kernel) rfl
    have step57 : Fetched (program base) q57 [plain base 57] q58 := by
      refine pureStep base 57 58 q57 (put q57 9 (ptr s 9 * 1000)) _ (by decide)
        image live rfl (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr)
        (by decide +kernel) rfl ?_ (.done _)
      change (put q57 9 (q57.readReg64 .xzr + ptr q57 9 * ptr q57 11)).advancePC = _
      have x9 : ptr q57 9 = ptr s 9 := by
        change ptr (put q56 11 1000) 9 = _
        rw [getPutNe _ 11 9 _ (by decide) (by decide)]
        exact q55a
      have x11 : ptr q57 11 = 1000 := by
        change ptr (put q56 11 1000) 11 = _
        rw [getPutSelf _ _ _ (by decide)]
      rw [x9, x11, show q57.readReg64 .xzr = 0 from rfl]
      change (put q57 9 (0#64 + ptr s 9 * 1000)).advancePC = _
      rw [BitVec.zero_add]
      exact pcAdvance base 57 _ rfl
    refine ⟨q58, append start (append hinge (append step56 step57)), rfl, live, ?_, rfl, rfl, ?_⟩
    · intro _
      exact setSelf _ _ _ (by decide)
    · intro i r9 r11
      change ptr (put q57 9 (ptr s 9 * 1000)) i = _
      simp only [getPutNe _ 9 _ _ (by decide) r9]
      change ptr (put q56 11 1000) i = _
      simp only [getPutNe _ 11 _ _ (by decide) r11]
      change ptr (put q53 11 limit) i = _
      simp only [getPutNe _ 11 _ _ (by decide) r11]
      change ptr (put q52 11 0x89374bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) r11]
      change ptr (put q51 11 0x4bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) r11]
      change ptr (put s 11 0xa7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) r11]

theorem ping : PingExpected := by
  intro base s clock ms now e
  have start := stepZero base 49 66 s 9 false 68 (by decide) e.image e.alive e.pc (by decide +kernel) (by decide)
  rw [e.milliseconds] at start
  by_cases zero : ms = (0 : Word)
  · rw [zero] at start
    change Fetched (program base) s [plain base 49] (atPC base 66 s) at start
    let q66 := atPC base 66 s
    have step66 := stepMove base 66 q66 9 .MOVN 0 disabled (by decide) e.image e.alive rfl (by decide +kernel) rfl
    refine ⟨atPC base 67 (putReg q66 9 disabled), ?_, rfl, rfl, rfl, e.alive, ?_, ?_⟩
    · simpa only [pingOffsets, if_pos zero] using append start step66
    · rw [show checkedPing now ms = disabled by simp only [checkedPing, if_pos zero]]
      exact setSelf _ _ _ (by decide)
    · intro r _ r9 _
      exact setOther _ _ _ _ (by decide) r9
  · rw [show decide (ms = 0) = false from decide_eq_false zero] at start
    change Fetched (program base) s [plain base 49] (atPC base 50 s) at start
    let q50 := atPC base 50 s
    obtain ⟨u, run, ip, live, value, mem, sp, regs⟩ := pingMultiply base q50 rfl e.alive e.image
    have ms50 : ptr q50 9 = ms := e.milliseconds
    rw [ms50] at run ip value
    have image : HasImage base u.mem := mem.symm ▸ e.image
    by_cases overflow : maxMilliseconds < ms.toNat
    · simp only [if_pos overflow] at run ip
      have clamped := deadlineClamp base 64 (Or.inr rfl) u ip live image
      refine ⟨atPC base 67 (putReg u 9 finite), ?_, rfl, mem, sp, live, ?_, ?_⟩
      · simpa only [pingOffsets, if_neg zero, if_pos overflow, List.map_append] using append start (append run clamped)
      · rw [show checkedPing now ms = finite by simp only [checkedPing, if_neg zero, if_pos overflow]]
        exact setSelf _ _ _ (by decide)
      · intro r _ r9 r11
        change ptr (putReg u 9 finite) r = _
        rw [setOther _ _ _ _ (by decide) r9]
        exact regs r r9 r11
    · simp only [if_neg overflow] at run ip
      let q59 := atPC base 59 (putReg u 1 clock)
      let q60 := atPC base 60 (putReg q59 11 now)
      have aligned : u.spAligned = true := by
        change (u.sp &&& 15) == 0
        rw [sp]
        exact e.aligned
      have loadClock := stepSPRead base 58 u 1 24 (by decide) image live ip aligned
        (by rw [sp, mem]; exact e.stackRead) (by decide +kernel)
      rw [sp, mem, show q50.sp = s.sp from rfl, show q50.mem = s.mem from rfl, e.clockSlot] at loadClock
      have clock59 : ptr q59 1 = clock := setSelf _ _ _ (by decide)
      have address : clock + 0 = clock := BitVec.add_zero clock
      have loadNow := stepRegRead base 59 q59 11 1 0 (by decide) image live rfl
        (by rw [clock59, address]; change u.mem.canRead clock 8 = true; rw [mem]; exact e.clockRead)
        (by decide +kernel)
      change Fetched (program base) q59 _ (atPC base 60 (putReg q59 11 (u.mem.read64 (ptr q59 1 + 0)))) at loadNow
      rw [clock59, address, mem, show q50.mem = s.mem from rfl, e.clockValue] at loadNow
      have duration60 : ptr q60 9 = ms*1000 := by
        change ptr (putReg q59 11 now) 9 = _
        rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 11)]
        change ptr (putReg u 1 clock) 9 = _
        rw [setOther _ _ _ _ (by decide) (by decide : (9 : BitVec 5) ≠ 1), value overflow]
      have now60 : ptr q60 11 = now := setSelf _ _ _ (by decide)
      obtain ⟨t, finish, ipc, live', sp', mem', result, regs'⟩ :=
        deadlineTail base 60 (Or.inr rfl) q60 rfl live image
      rw [duration60, now60] at finish result
      refine ⟨t, ?_, ipc, mem'.trans mem, sp'.trans sp, live', ?_, ?_⟩
      · simpa only [pingOffsets, if_neg zero, if_neg overflow, List.map_append] using
          append start (append run (append loadClock (append loadNow finish)))
      · rw [result, checkedPing, if_neg zero, if_neg overflow]
      · intro r r1 r9 r11
        rw [regs' r r9]
        change ptr (putReg q59 11 now) r = _
        rw [setOther _ _ _ _ (by decide) r11]
        change ptr (putReg u 1 clock) r = _
        rw [setOther _ _ _ _ (by decide) r1]
        exact regs r r9 r11

end Quic.IdleReset.ARM64
