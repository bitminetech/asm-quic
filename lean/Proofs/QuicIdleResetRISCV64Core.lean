import Expected.QuicIdleResetRISCV64Core
import Proofs.QuicIdleResetRISCV64Active
import Proofs.QuicIdleResetRISCV64Finish
import Proofs.QuicIdleResetArithmetic

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

private theorem slotNE (c : Invocation) (a b : Nat) (ha : a < 7) (hb : b < 7) (ne : a ≠ b) :
    slot c a ≠ slot c b := by
  intro same
  change frameBase c + BitVec.ofNat 64 (8*a) = frameBase c + BitVec.ofNat 64 (8*b) at same
  have cancel (u v w : Word) (h : u+v = u+w) : v = w := by bv_omega
  have eq := cancel _ _ _ same
  have nat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at nat
  omega

private theorem savedReads (c : Invocation) (e : Entry c) (a b : Nat) (ha : a < 7) (hb : b < 7)
    (ne : a ≠ b) (s : RAMMachine) (v : Word) :
    mappedBytes (liveMap c (patchWord s (c.physical (slot c a)) v)) (slot c b) 8 =
      mappedBytes (liveMap c s) (slot c b) 8 :=
  mappedWriteOther c e s _ _ _ (localSlot c a ha) (localSlot c b hb) (slotNE c a b ha hb ne)

private theorem savedWrites (c : Invocation) (e : Entry c) (a : Nat) (ha : a < 7) (s : RAMMachine) (v : Word) :
    mappedBytes (liveMap c (patchWord s (c.physical (slot c a)) v)) (slot c a) 8 = v :=
  mappedWrite c e s _ _ (localSlot c a ha)

private theorem orderedSpilled (c : Invocation) (e : Entry c) : Saved c (spilled c) := by
  intro loc val mem
  simp only [firstWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  simp only [spilled,firstWords,List.foldl_cons,List.foldl_nil]
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [savedReads c e 3 0 (by decide) (by decide) (by decide),
      savedReads c e 2 0 (by decide) (by decide) (by decide),
      savedReads c e 1 0 (by decide) (by decide) (by decide),
      savedWrites c e 0 (by decide)]
  · rw [savedReads c e 3 1 (by decide) (by decide) (by decide),
      savedReads c e 2 1 (by decide) (by decide) (by decide),
      savedWrites c e 1 (by decide)]
  · rw [savedReads c e 3 2 (by decide) (by decide) (by decide),savedWrites c e 2 (by decide)]
  · rw [savedWrites c e 3 (by decide)]

private theorem keepSpills (c : Invocation) (e : Entry c) (s : RAMMachine) (n : Nat)
    (v : Word) (low : 4 ≤ n) (high : n < 7) (saved : Saved c s) :
    Saved c (patchWord s (c.physical (slot c n)) v) := by
  intro a value member
  have addr : ∃ j < 4, a = slot c j := by
    simp only [firstWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    rcases member with p | p | p | p
    · exact ⟨0, by decide, p.1⟩
    · exact ⟨1, by decide, p.1⟩
    · exact ⟨2, by decide, p.1⟩
    · exact ⟨3, by decide, p.1⟩
  obtain ⟨j, hj, rfl⟩ := addr
  exact (mappedWriteOther c e s _ _ v (localSlot c n high) (localSlot c j (by omega))
    (slotNE c n j high (by omega) (by omega))).trans (saved _ _ member)

private theorem ptoStatus (c : Invocation) :
    (Quic.PTOPeriodUncapped.result (ptoInputs c)).1 = if (ptoResult c).isSome then 0 else 2 := by
  unfold ptoResult Quic.PTOPeriodUncapped.result Quic.PTOPeriodUncapped.period
  dsimp only
  generalize Quic.PTOPeriodUncapped.duration (ptoInputs c).space (ptoInputs c).smooth
    (ptoInputs c).variance (ptoInputs c).delay (ptoInputs c).count = d
  by_cases ok : (ptoInputs c).space.toNat ≤ 2 ∧ d < 2^64
  · rw [if_pos ok]; rfl
  · rw [if_neg ok]; rfl

private theorem patchCalleeMem (c : Invocation) (s t : RAMMachine) (h : s.mem = t.mem) :
    (calleeMemory c s).mem = (calleeMemory c t).mem := by
  unfold calleeMemory
  split
  · exact memPatchEq _ _ _ _ h
  · exact h

private theorem patchCallMem (c : Invocation) (s t : RAMMachine) (h : s.mem = t.mem) :
    (callMemory c s).mem = (callMemory c t).mem :=
  memPatchEq _ _ _ _ (memPatchEq _ _ _ _ h)

private theorem patchTimerMem (c : Invocation) (s t : RAMMachine) (idle ping : Word)
    (h : s.mem = t.mem) : (timerMemory c s idle ping).mem = (timerMemory c t idle ping).mem :=
  memPatchEq _ _ _ _ (memPatchEq _ _ _ _ h)

local macro "length_bound" : tactic =>
  `(tactic| repeat first
    | simp (config := {failIfUnchanged := true}) only [List.length_append,List.length_map,List.length_cons,
        List.length_nil,List.length_range,Nat.reduceAdd,Nat.reduceLe]
    | split
    | exact of_decide_eq_true rfl)

private theorem localBound (c : Invocation) : (localTrace c).length ≤ 30 := by
  unfold localTrace enterTrace inputTrace thresholdTrace convertTrace chooseTrace callTrace
  length_bound

private theorem activeBound (c : Invocation) (p : Option Word) : (activeTrace c p).length ≤ 17 := by
  unfold activeTrace Timer.sumTrace Timer.clampTrace
  cases p <;> length_bound

private theorem finishBound (c : Invocation) : (finishTrace c).length ≤ 28 := by
  unfold finishTrace pingTrace thresholdTrace Timer.sumTrace Timer.clampTrace
  length_bound

theorem core_equal : CoreExpected := by
  intro c e ram sep
  obtain ⟨a,ra,fa,ma,pa,spa,a10⟩ := enter_equal c e
  obtain ⟨b,rb,fb,mb,pb,b5,b6,b10,bSP⟩ := read_inputs_equal c e a fa pa a10
  obtain ⟨d,rd,fd,md,pd,d7,keepD⟩ := threshold_equal c e b 8 (.inl rfl) fb pb
  obtain ⟨g,rg,fg,mg,pg,g6,keepG⟩ := convert_equal c e d fd pd
    ((keepD .x6 (by decide) (by decide) (by decide)).trans b6) d7
  obtain ⟨j,rj,fj,mj,pj,j6,keepJ⟩ := choose_equal c e g fg pg
    ((keepG .x5 (by decide) (by decide) (by decide) (by decide)).trans
    ((keepD .x5 (by decide) (by decide) (by decide)).trans b5)) g6
  have keepAll (reg : Register) (npc : reg ≠ .PC) (nn : reg ≠ .nextPC)
      (n6 : reg ≠ .x6) (n7 : reg ≠ .x7) :
      j.regs.get? reg = b.regs.get? reg :=
    (keepJ reg npc nn n6).trans ((keepG reg npc nn n6 n7).trans (keepD reg npc nn n7))
  have jSP := (keepAll .x2 (by decide) (by decide) (by decide) (by decide)).trans (bSP.trans spa)
  have j10 := (keepAll .x10 (by decide) (by decide) (by decide) (by decide)).trans b10
  obtain ⟨k,rk,fk,out⟩ := prepare_call_equal c e j fj pj jSP j6 j10
  have localRun : Fetched c.initial (localTrace c) k := by
    simpa only [localTrace,List.append_assoc] using join ra (join rb (join rd (join rg (join rj rk))))
  have jMem := mj.trans (mg.trans (md.trans (mb.trans ma)))
  have arithmetic := arithmetic_equal (inputs c)
  have iBound := localBound c
  have fBound := finishBound c
  by_cases off : waitWord c = 0
  · rw [if_pos off] at out
    obtain ⟨d,run,fd,md,pd,v,sp⟩ := disabled_equal c e k fk out.1
    have dMem : d.mem = (spilled c).mem := md.trans (out.2.2.trans jMem)
    have saved : Saved c d := fun a v member =>
      (mappedMemEq c d (spilled c) a dMem).trans (orderedSpilled c e a v member)
    obtain ⟨t,rt,ft,mt,pt,lr,spT,status⟩ := finish_equal c e ram.connExtent sep d disabled fd pd
      (sp.trans out.2.1) v saved
    have idleEq : disabled = idleDeadline (inputs c) := by
      rw [← arithmetic.1]
      exact (if_pos off).symm
    refine ⟨t,disabledTrace c,?_,?_,?_,⟨ft,pt,lr,spT,status⟩,?_⟩
    · rw [schedule,if_pos off]
    · rw [invocationFetched,if_pos off]
      refine ⟨?_,rfl⟩
      simpa only [disabledTrace,List.append_assoc] using join localRun (join run rt)
    · unfold referenceMemory preTimerMemory
      rw [if_pos off,← idleEq,← arithmetic.2]
      exact mt.trans (patchTimerMem c d (spilled c) _ _ dMem)
    · simp only [disabledTrace,List.length_append,List.length_cons,List.length_nil]
      omega
  · rw [if_neg off] at out
    obtain ⟨ctx,resumed,ctxEntry,ctxBase,ctxTarget,ctxConn,ctxSpace,ctxOut,ctxInput,leaf,
      leafBound,ret,spR,statusR,memR,fr⟩ := leaf_equal c e ram k j fk out.1 out.2
    have leafArgs : LeafArgs c ctx := ⟨ctxBase,ctxTarget,ctxConn,ctxSpace,ctxOut,ctxInput⟩
    have rMem := memR.trans (patchCalleeMem c k (callMemory c (spilled c)) (out.2.trans (patchCallMem c _ _ jMem)))
    let initialSpills := spilled c
    let callSpills := callMemory c initialSpills
    let leafSpills := calleeMemory c callSpills
    have callSaved : Saved c callSpills :=
      keepSpills c e _ 5 2 (by decide) (by decide) (keepSpills c e _ 4 _ (by decide) (by decide) (orderedSpilled c e))
    have leafSaved : Saved c leafSpills := by
      unfold leafSpills calleeMemory
      split
      · exact keepSpills c e _ 6 _ (by decide) (by decide) callSaved
      · exact callSaved
    have rSaved : Saved c resumed := fun a v member =>
      (mappedMemEq c resumed leafSpills a rMem).trans (leafSaved a v member)
    have slot4 : mappedBytes (liveMap c callSpills) (slot c 4) 8 = waitWord c := by
      unfold callSpills callMemory
      rw [mappedWriteOther c e _ (slot c 5) (slot c 4) 2 (localSlot c 5 (by decide))
        (localSlot c 4 (by decide)) (slotNE c 5 4 (by decide) (by decide) (by decide))]
      exact mappedWrite c e _ _ _ (localSlot c 4 (by decide))
    have waits : mappedBytes (liveMap c resumed) (slot c 4) 8 = waitWord c := by
      rw [mappedMemEq c resumed leafSpills _ rMem]
      unfold leafSpills calleeMemory
      split
      · rw [mappedWriteOther c e _ (slot c 6) (slot c 4) _ (localSlot c 6 (by decide))
          (localSlot c 4 (by decide)) (slotNE c 6 4 (by decide) (by decide) (by decide))]
        exact slot4
      · exact slot4
    have pto : ∀ p, ptoResult c = some p → mappedBytes (liveMap c resumed) (slot c 6) 8 = p := by
      intro p hp
      rw [mappedMemEq c resumed leafSpills _ rMem]
      unfold leafSpills calleeMemory
      rw [hp]
      exact mappedWrite c e _ _ _ (localSlot c 6 (by decide))
    obtain ⟨m,run,fm,mm,pm,m5,spM⟩ := active_equal c e resumed (ptoResult c) fr ret spR
      (by rw [← ptoStatus]; exact statusR) off pto waits (rSaved _ _ (by simp [firstWords]))
    have mSaved : Saved c m := fun a v member =>
      (mappedMemEq c m resumed a mm).trans (rSaved a v member)
    obtain ⟨t,rt,ft,mt,pt,lr,spT,status⟩ := finish_equal c e ram.connExtent sep m _ fm pm spM m5 mSaved
    have aBound := activeBound c (ptoResult c)
    have post : Fetched resumed (activeTail c) t := join run rt
    refine ⟨t,invocationTrace c ctx,?_,?_,?_,⟨ft,pt,lr,spT,status⟩,?_⟩
    · rw [schedule,if_neg off]
      exact ⟨ctx,leafArgs,rfl⟩
    · rw [invocationFetched,if_neg off]
      exact ⟨ctx,resumed,leafArgs,ctxEntry ▸ localRun,ctxEntry ▸ out.1,ctxEntry ▸ leaf,ret,post,rfl⟩
    · unfold referenceMemory preTimerMemory
      rw [if_neg off,← arithmetic.1,← arithmetic.2]
      exact mt.trans (patchTimerMem c m leafSpills _ _ (mm.trans rMem))
    · simp only [invocationTrace,activeTail,List.length_append]
      omega

end Quic.IdleReset.RISCV64
