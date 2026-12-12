import Proofs.QuicIdleResetARM64Memory
import Proofs.QuicIdleResetArithmetic

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)
open Quic.IdleReset.ARM64.Frame (apartSymm frameImage subApart write64_canRead write64_canWrite write64_readOutside)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem regSmall (r : BitVec 5) (lo : 12 ≤ r.toNat) (n : Nat) (hn : n < 12) :
    r ≠ BitVec.ofNat 5 n := by
  intro h
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^5)] at lo
  omega

private theorem pathCode (base : Word) (s : State) (e : Entry base s) :
    HasImage base (pathMemory s) :=
  frameImage _ (pathWords s) e.image (pathDisjoint s e.codeStack)

private theorem frameAligned (s : State) (lo : s.sp.toNat % 16 = 0) :
    ((frameBase s &&& 15#64) == 0#64) = true := by
  rw [stackProperty _ (alignmentFrame s lo)]
  rfl

private theorem statusPair (i : Inputs) :
    (Quic.PTOPeriodUncapped.result (ptoInputs i)).1 =
      activeStatus (Quic.PTOPeriodUncapped.result (ptoInputs i)).2 := by
  dsimp only [Quic.PTOPeriodUncapped.result, Quic.PTOPeriodUncapped.period]
  split <;> rfl

theorem initialToTail (base : Word) (s : State) (e : Entry base s) :
    ∃ u, InitialTrace base s u ∧ ReadyForTail base s u := by
  have correct := (arithmetic_equal (inputs s)).1
  by_cases disabledIdle : waitWord s = 0
  · obtain ⟨q21, front, ip, alive, sp, mem, wait, _, _, _, regs⟩ := selection base s e
    have preserved : q21.mem = pathMemory s := mem.trans (memoryDisabled s disabledIdle).symm
    have code : HasImage base q21.mem := preserved.symm ▸ pathCode base s e
    have branch := stepZero base 21 44 q21 10 false 92 (by decide) code alive ip
      (by decide +kernel) (by decide)
    rw [wait, disabledIdle] at branch
    change Fetched (program base) q21 [plain base 21] (atPC base 44 q21) at branch
    let q44 := atPC base 44 q21
    let u := atPC base 45 (putReg q44 9 disabled)
    have mov : Fetched (program base) q44 [plain base 44] u :=
      stepMove base 44 q44 9 .MOVN 0 disabled (by decide) code alive rfl (by decide +kernel) rfl
    refine ⟨u, ?_, rfl, alive, sp, preserved, ?_, ?_⟩
    · rw [InitialTrace, if_pos disabledIdle]
      exact append front (append branch mov)
    · have result : idleDeadline (inputs s) = disabled := by
        have h : idleWait (inputs s).localUs (inputs s).peerMs = (0 : Word) := disabledIdle
        simpa only [checkedIdle, if_pos h] using correct.symm
      rw [result]
      exact setSelf _ _ _ (by decide)
    · intro r bound r29 _
      change ptr (putReg q44 9 disabled) r = _
      rw [setOther _ _ _ _ (by decide) (show r ≠ (9 : BitVec 5) from regSmall r bound 9 (by decide))]
      exact regs r bound r29
  · obtain ⟨initial, returned, prep, leaf, pc, live, sp, status, mem, regs, stable, _⟩ :=
      through_call base s e disabledIdle
    have preserved : returned.mem = pathMemory s := mem.trans (memoryActive s disabledIdle).symm
    have ready : IdleReturnState base returned (ptr s 1) (waitWord s) (inputs s).clockUs (ptoResult s) := by
      refine ⟨pc, live, preserved.symm ▸ pathCode base s e, ?_, status.trans (statusPair (inputs s)),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change ((returned.sp &&& 15#64) == 0#64) = true
        rw [sp]; exact frameAligned s e.alignedStack
      · intro k hk
        rw [sp, preserved]
        apply readable
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl|rfl|rfl
        · exact e.stackRead ⟨3, by decide⟩
        · exact e.stackRead ⟨5, by decide⟩
        · exact e.stackRead ⟨7, by decide⟩
      · rw [preserved]
        exact readable _ _ _ e.clockRead
      · rw [sp, preserved]
        exact pathSavedWord s 24 (by decide)
      · rw [sp, preserved]; exact pathWaitWord s disabledIdle
      · rw [preserved]
        exact readStable _ _ _ (pathDisjoint s e.clockStack)
      · intro p hp
        rw [sp, preserved]; exact pathPTO s disabledIdle p hp
    obtain ⟨u, run, ip, um, us, alive, deadline, ur⟩ := idleActive base returned (ptr s 1)
      (waitWord s) (inputs s).clockUs (ptoResult s) ready disabledIdle
    refine ⟨u, ?_, ip, alive, us.trans sp, um.trans preserved, deadline.trans correct, ?_⟩
    · rw [InitialTrace, if_neg disabledIdle]
      rw [sp] at run
      exact ⟨initial, returned, prep, leaf, pc, stable, run⟩
    · intro r bound r29 r30
      exact (ur r (regSmall r bound 1 (by decide)) (regSmall r bound 9 (by decide))
        (regSmall r bound 10 (by decide)) (regSmall r bound 11 (by decide))).trans
        (regs r bound r29 r30)

theorem tailToReturn (base : Word) (s u : State) (e : Entry base s) (ready : ReadyForTail base s u) :
    ∃ t, Fetched (program base) u (tailTrace base s) t ∧ t.mem = finalMemory s ∧
      t.pc = ptr s 30 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t 0 = 0 ∧
      ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r) := by
  obtain ⟨ip, live, sp, mem, idle, saved⟩ := ready
  let f := frameBase s
  let conn := ptr s 0
  let clock := ptr s 1
  let keep := ptr s 2
  let i := inputs s
  let mid := (pathMemory s).write64 (conn+idleOffset) (idleDeadline i)
  have clockSep : apart clock 8 (conn+idleOffset) 8 := by
    simpa only [BitVec.add_zero] using
      subApart (apartSymm e.connClock) (i := 0) (j := 0x908) (m := 8) (n := 8) (by decide) (by decide)
  have keepSep : apart keep 8 (conn+idleOffset) 8 := by
    simpa only [BitVec.add_zero] using
      subApart (apartSymm e.connKeep) (i := 0) (j := 0x908) (m := 8) (n := 8) (by decide) (by decide)
  have stackSep (k off : Nat) (ks : k+8 ≤ 64) (os : off+8 ≤ connectionSize) :
      apart (f+BitVec.ofNat 64 k) 8 (conn+BitVec.ofNat 64 off) 8 :=
    subApart (apartSymm e.connStack) (i := k) (j := off) (m := 8) (n := 8) ks os
  have codeSep (off : Nat) (os : off+8 ≤ connectionSize) :
      apart base (4*words.length) (conn+BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using
      subApart e.codeConn (i := 0) (j := off) (m := 4*words.length) (n := 8) (by omega) os
  have image : HasImage base u.mem := mem.symm ▸ pathCode base s e
  have midCode : HasImage base mid := frameImage (pathMemory s) [(conn+idleOffset,idleDeadline i)]
    (pathCode base s e) (by
      intro w hw
      simp only [List.mem_singleton] at hw
      subst w
      exact codeSep 0x908 (by decide))
  have align : u.spAligned = true := by
    change ((u.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact frameAligned s e.alignedStack
  have permit (k : Fin 8) :
      (pathMemory s).canRead (f+BitVec.ofNat 64 (8*k.val)) 8 = true :=
    readable _ _ _ (e.stackRead k)
  have clockValue : mid.read64 clock = i.clockUs :=
    (write64_readOutside _ _ _ _ clockSep).trans (readStable _ _ _ (pathDisjoint s e.clockStack))
  have keepValue : mid.read64 keep = i.keepAliveMs :=
    (write64_readOutside _ _ _ _ keepSep).trans (readStable _ _ _ (pathDisjoint s e.keepStack))
  have after (k : Nat) (ok : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32) :
      mid.read64 (f+BitVec.ofNat 64 k) =
      if k = 0 then ptr s 29 else if k = 8 then ptr s 30 else if k = 16 then conn
      else if k = 24 then clock else keep :=
    (write64_readOutside _ _ _ _ (stackSep k 0x908 (by rcases ok with h|h|h|h|h <;> omega)
      (by decide))).trans (pathSavedWord s k ok)
  have storeEntry : IdleStoreState base u conn keep i.keepAliveMs := by
    refine ⟨ip, live, image, ?_, align, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem, idle]; exact midCode
    · rw [mem, sp]; exact permit ⟨2, by decide⟩
    · rw [mem, sp]; exact permit ⟨4, by decide⟩
    · rw [mem]; exact readable _ _ _ e.keepRead
    · rw [mem]; exact pathWritable _ _ _ _ (e.connWrite idleOffset (by simp))
    · rw [mem, sp]; exact pathSavedWord s 16 (by decide)
    · rw [mem, sp, idle]; exact after 32 (by decide)
    · rw [mem, idle]; exact keepValue
  obtain ⟨v, storeRun, vp, vl, vs, vm, vc, vk, vr⟩ := idleStore base u conn keep i.keepAliveMs storeEntry
  have vs' : v.sp = f := vs.trans sp
  have vm' : v.mem = mid := by rw [vm, mem, idle]
  have pingEntry : PingState base v clock i.keepAliveMs i.clockUs := by
    refine ⟨vp, vl, vm'.symm ▸ midCode, ?_, ?_, ?_, ?_, vk, vm'.symm ▸ clockValue⟩
    · change ((v.sp &&& 15#64) == 0#64) = true
      rw [vs']; exact frameAligned s e.alignedStack
    · rw [vm', vs']
      exact write64_canRead _ _ _ _ _ (permit ⟨3, by decide⟩)
    · rw [vm']
      exact write64_canRead _ _ _ _ _ (readable _ _ _ e.clockRead)
    · rw [vm', vs']; exact after 24 (by decide)
  obtain ⟨w, pingRun, wp, wm, ws, wl, wd, wr⟩ := ping base v clock i.keepAliveMs i.clockUs pingEntry
  have ws' : w.sp = f := ws.trans vs'
  have wm' : w.mem = mid := wm.trans vm'
  have wc : ptr w 0 = conn := (wr 0 (by decide) (by decide) (by decide)).trans vc
  have wd' : ptr w 9 = pingDeadline i := wd.trans (arithmetic_equal i).2
  have finishEntry : FinishState base w (ptr s 29) (ptr s 30) := by
    refine ⟨wp, wl, wm'.symm ▸ midCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wm', wc]
      apply frameImage mid [(conn+pingOffset,ptr w 9)] midCode
      intro w h
      simp only [List.mem_singleton] at h
      subst w
      exact codeSep 0x928 (by decide)
    · change ((w.sp &&& 15#64) == 0#64) = true
      rw [ws']; exact frameAligned s e.alignedStack
    · rw [wm', ws']
      apply write64_canRead
      have h : (pathMemory s).canRead (f+0#64) 8 = true := permit ⟨0, by decide⟩
      rwa [BitVec.add_zero] at h
    · rw [wm', ws']
      exact write64_canRead _ _ _ _ _ (permit ⟨1, by decide⟩)
    · rw [wm', wc]
      exact (write64_canWrite _ _ _ _ _).trans (pathWritable _ _ _ _ (e.connWrite pingOffset (by simp)))
    · rw [wm', ws', wc]
      have separate := stackSep 0 0x928 (by decide) (by decide)
      have value := (write64_readOutside mid _ _ (ptr w 9) separate).trans (after 0 (by decide))
      simpa only [BitVec.add_zero, if_true] using value
    · rw [wm', ws', wc]
      exact (write64_readOutside mid _ _ _ (stackSep 8 0x928 (by decide) (by decide))).trans
        (after 8 (by decide))
  obtain ⟨t, finishRun, tp, tl, ts, tm, t0, t29, t30, tr⟩ :=
    finish base w (ptr s 29) (ptr s 30) finishEntry
  rw [sp] at storeRun
  rw [vs'] at pingRun
  rw [ws', wc] at finishRun
  refine ⟨t, ?_, ?_, tp, tl, ?_, t0, t29, t30, ?_⟩
  · exact append (append storeRun pingRun) finishRun
  · rw [tm, wm', wc, wd']; rfl
  · rw [ts, ws']; unfold f frameBase; bv_omega
  · intro r lo hi
    have small (n : Nat) (hn : n < 12) : r ≠ BitVec.ofNat 5 n := regSmall r (by omega) n hn
    have r29 : r ≠ 29 := fun h => by rw [h] at hi; exact (by decide : ¬ (29 : BitVec 5).toNat < 29) hi
    have r30 : r ≠ 30 := fun h => by rw [h] at hi; exact (by decide : ¬ (30 : BitVec 5).toNat < 29) hi
    exact (tr r (small 0 (by decide)) r29 r30).trans
      ((wr r (small 1 (by decide)) (small 9 (by decide)) (small 11 (by decide))).trans
        ((vr r (small 0 (by decide)) (small 2 (by decide)) (small 9 (by decide))).trans
          (saved r (by omega) r29 r30)))

theorem core : CoreExpected := by
  intro base s e
  obtain ⟨u, pre, ready⟩ := initialToTail base s e
  obtain ⟨t, run, mem, abi⟩ := tailToReturn base s u e ready
  have preserve {base : Word} {x y : State} {trace : List Event}
      (run : Fetched (program base) x trace y) : frame y = frame x := by
    induction run with
    | done => rfl
    | next _ _ stable _ ih => exact ih.trans stable
  have frameU : frame u = frame s := by
    unfold InitialTrace at pre
    split at pre
    · exact preserve pre
    · obtain ⟨initial, returned, prep, _, _, stable, front⟩ := pre
      exact (preserve front).trans (stable.trans (preserve prep.1))
  obtain ⟨pc, live, sp, status, fp, lr, regs⟩ := abi
  exact ⟨u, t, pre, run, mem, pc, live, sp, status, fp, lr, (preserve run).trans frameU, regs⟩

end Quic.IdleReset.ARM64
