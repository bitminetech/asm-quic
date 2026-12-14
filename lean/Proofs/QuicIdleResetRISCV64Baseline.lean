import Expected.QuicIdleResetRISCV64Baseline
import Proofs.QuicIdleResetBaseline
import Proofs.QuicIdleResetRISCV64Core

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped (Event)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

private theorem localUnique  {s t u : RAMMachine} {a b}
    (x : Fetched s a t) (y : Fetched s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next decoded obs step _ ih =>
    cases y with
    | done => simp at len
    | next decoded₂ obs₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem leafUnique {base : Word} {s t u : RAMMachine} {a b}
    (x : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s a t) (y : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next obs step _ ih =>
    cases y with
    | done => simp at len
    | next obs₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem replay : Registered.Replay model := by
  intro s t a ran b u observed len
  have first := ran.2.1
  obtain ⟨_, x, path, ha⟩ := first
  obtain ⟨_, y, path₂, hb⟩ := observed
  have pair : t.machine = u.machine ∧ y = x := by
    unfold invocationFetched at path path₂
    split at path <;> rename_i h <;> simp only [h, if_true, if_false] at path₂
    · exact ⟨localUnique path.1 path₂.1 rfl, path₂.2.trans path.2.symm⟩
    · obtain ⟨i, j, ai, pre, _, leaf, _, tail, tx⟩ := path
      obtain ⟨k, l, ak, pre₂, _, leaf₂, _, tail₂, ty⟩ := path₂
      have start := localUnique pre pre₂ rfl
      have events := Quic.PTOPeriodUncapped.RISCV64.public_trace i k
        (ai.2.2.2.2.2.trans ak.2.2.2.2.2.symm) (ai.1.trans ak.1.symm)
        (ai.2.2.1.trans ak.2.2.1.symm) (ai.2.2.2.1.trans ak.2.2.2.1.symm)
        (ai.2.2.2.2.1.trans ak.2.2.2.2.1.symm)
      rw [← start, ← events] at leaf₂
      have middle := leafUnique leaf leaf₂ rfl
      subst l
      exact ⟨localUnique tail tail₂ rfl, by rw [ty, tx]; simp only [invocationTrace, events]⟩
  obtain ⟨stop, rfl⟩ := pair
  have same := hb.trans ha.symm
  rw [same]
  cases t
  cases u
  simp only at stop
  subst_vars
  refine ⟨rfl, ran.1, ?_, ?_, ?_⟩
  · exact ran.2.1
  · exact ran.2.2.1
  · exact ran.2.2.2

private theorem sameSchedule : Registered.sameTrace model := by
  intro s t a b key sa sb
  obtain ⟨as',ha,rfl⟩ := sa
  obtain ⟨bs',hb,rfl⟩ := sb
  have base : s.call.base = t.call.base := congrArg Registered.Public.base key
  have conn : s.call.conn = t.call.conn := congrArg Registered.Public.conn key
  have clock : s.call.clock = t.call.clock := congrArg Registered.Public.clock key
  have keep : s.call.keep = t.call.keep := congrArg Registered.Public.keep key
  have stack : s.call.stack = t.call.stack := congrArg Registered.Public.stack key
  have vals : inputs s.call = inputs t.call := congrArg Registered.Public.values key
  have slots (n : Nat) : slot s.call n = slot t.call n := by simp only [slot,frameBase,stack]
  have plainSame : plain s.call = plain t.call := by funext n; simp only [plain, base]
  have waits : waitWord s.call = waitWord t.call := by simp only [waitWord,vals]
  have pto : ptoInputs s.call = ptoInputs t.call := by simp only [ptoInputs,vals]
  have sums (timer : Timer) (val : Word) :
      timer.sumTrace s.call val = timer.sumTrace t.call val := by
    simp only [Timer.sumTrace,Timer.clampTrace,plainSame,base,slots,clock,vals]
  have clamp (timer : Timer) : timer.clampTrace s.call = timer.clampTrace t.call := by
    simp only [Timer.clampTrace,plainSame]
  have front : localTrace s.call = localTrace t.call := by
    simp only [localTrace,enterTrace,inputTrace,thresholdTrace,convertTrace,chooseTrace,callTrace,
      plainSame,base,slots,conn,vals,waits]
  have finish : finishTrace s.call = finishTrace t.call := by
    simp only [finishTrace,pingTrace,thresholdTrace,idleLocation,pingLocation,plainSame,slots,base,
      conn,keep,vals,sums,clamp]
  have tail : activeTail s.call = activeTail t.call := by
    simp only [activeTail,activeTrace,ptoResult,pto,plainSame,base,slots,waits,sums,clamp,finish]
  by_cases off : waitWord t.call = 0
  · rw [schedule,waits,if_pos off] at ha
    rw [schedule,if_pos off] at hb
    rw [ha,hb]
    simp only [disabledTrace,front,plainSame,finish]
  · rw [schedule,waits,if_neg off] at ha
    rw [schedule,if_neg off] at hb
    obtain ⟨i,⟨ib,_,ic,is,io,iv⟩,rfl⟩ := ha
    obtain ⟨j,⟨jb,_,jc,js,jo,jv⟩,rfl⟩ := hb
    have ptoBaseEq : ptoBase s.call = ptoBase t.call := by simp only [ptoBase,base]
    have leaf := Quic.PTOPeriodUncapped.RISCV64.public_trace i j (iv.trans (pto.trans jv.symm))
      (ib.trans (ptoBaseEq.trans jb.symm)) (ic.trans (conn.trans jc.symm))
      (is.trans ((slots 5).trans js.symm)) (io.trans ((slots 6).trans jo.symm))
    simp only [invocationTrace,front,leaf,tail]

private theorem bounded :
    ∀ s trace, model.schedule s trace → ∀ e ∈ trace, Registered.BoundedAccess .linuxRV (publicView s) e := by
  intro s trace sched evt member
  obtain ⟨events,h,rfl⟩ := sched
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
  let c := s.call
  let safe := fun e => Registered.BoundedAccess .linuxRV (publicView s) (Registered.embed e)
  change schedule c events at h
  change safe e
  have plainOne (addr : Word) : safe (addr,none,none) := by
    simp [safe,Registered.BoundedAccess,Registered.embed]
  have pureList (xs : List Nat) : ∀ e ∈ xs.map (plain c), safe e := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact plainOne _
  have combine {x y : List Event} (hx : ∀ e ∈ x, safe e) (hy : ∀ e ∈ y, safe e) :
      ∀ e ∈ x ++ y, safe e := fun e h => (List.mem_append.mp h).elim (hx e) (hy e)
  have clamp (timer : Timer) : ∀ e ∈ timer.clampTrace c, safe e := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact plainOne _
  have threshold (start : Nat) : ∀ e ∈ thresholdTrace c start, safe e := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact plainOne _
  have slotWrite (i : Nat) (hi : i < 7) : (slot c i,8) ∈ Registered.stackWrites .linuxRV (publicView s) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Registered.stackWrites,publicView,c,slot,frameBase,address,BitVec.add_zero]
  have slotRead (i : Nat) (hi : i < 7) : (slot c i,8) ∈ Registered.stackReads .linuxRV (publicView s) :=
    slotWrite i hi
  have readingSlot (pc : Word) (i : Nat) (hi : i < 7) : safe (pc,some (slot c i,8),none) := by
    change Registered.BoundedAccess .linuxRV (publicView s) (Registered.embed (pc,some (slot c i,8),none))
    simpa [Registered.BoundedAccess,Registered.embed] using
      List.mem_append_right (Registered.timerReads (publicView s)) (slotRead i hi)
  have writingSlot (pc : Word) (i : Nat) (hi : i < 7) : safe (pc,none,some (slot c i,8)) := by
    change Registered.BoundedAccess .linuxRV (publicView s) (Registered.embed (pc,none,some (slot c i,8)))
    simpa [Registered.BoundedAccess,Registered.embed] using
      List.mem_append_right (Registered.timerWrites (publicView s)) (slotWrite i hi)
  have clockRead (pc : Word) : safe (pc,some (c.clock,8),none) := by
    simp [safe,Registered.BoundedAccess,Registered.embed,Registered.timerReads,publicView,c]
  have sums (timer : Timer) (interval : Word) : ∀ e ∈ timer.sumTrace c interval, safe e := by
    unfold Timer.sumTrace
    apply combine
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact readingSlot _ 2 (by decide)
      · exact clockRead _
      · exact plainOne _
      · exact plainOne _
    · split
      · exact clamp _
      · apply combine
        · intro e he
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          exact plainOne _
        · split
          · exact clamp _
          · simp
  have enter : ∀ e ∈ enterTrace c, safe e := by
    intro e he
    simp only [enterTrace,List.mem_cons,List.mem_map,List.mem_range] at he
    rcases he with rfl | ⟨i,hi,rfl⟩
    · exact plainOne _
    · exact writingSlot _ i (by omega)
  have reads : ∀ e ∈ inputTrace c, safe e := by
    intro e he
    simp only [inputTrace,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp [safe,Registered.BoundedAccess,Registered.embed,Registered.timerReads,publicView,c,
        localOffset,peerOffset]
  have peer : ∀ e ∈ convertTrace c (inputs c).peerMs, safe e := by
    unfold convertTrace
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact plainOne _
    split at he
    · exact pureList [72] e he
    · exact pureList [60,64,68] e he
  have choose : ∀ e ∈ chooseTrace c (inputs c).localUs (convertedPeer (inputs c).peerMs), safe e := by
    intro e he
    unfold chooseTrace at he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact plainOne _
    split at he
    · simp at he
    · simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact plainOne _
      split at he
      · simp only [List.mem_singleton] at he
        subst e
        exact plainOne _
      · simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact plainOne _
        split at he
        · simp at he
        · simp only [List.mem_singleton] at he
          subst e
          exact plainOne _
  have call : ∀ e ∈ callTrace c, safe e := by
    intro e he
    simp only [callTrace,List.mem_cons] at he
    rcases he with rfl | he
    · exact plainOne _
    split at he
    · simp at he
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact writingSlot _ 4 (by decide)
      · exact plainOne _
      · exact writingSlot _ 5 (by decide)
      · exact plainOne _
      · exact plainOne _
      · exact plainOne _
  have localAccess : ∀ e ∈ localTrace c, safe e :=
    combine (combine (combine (combine (combine enter reads) (threshold 8)) peer) choose) call
  have firstIdle : ∀ p, ∀ e ∈ activeTrace c p, safe e := by
    intro p
    unfold activeTrace
    apply combine (pureList [120])
    split
    · exact clamp _
    · apply combine
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact readingSlot _ 6 (by decide)
        · exact readingSlot _ 4 (by decide)
        · exact plainOne _
        · exact plainOne _
      · split
        · exact clamp _
        · apply combine (pureList [140,144])
          split
          · exact clamp _
          · rw [List.append_assoc]
            apply combine (pureList [148])
            apply combine _ (sums _ _)
            split
            · exact pureList [152]
            · simp
  have ping : ∀ e ∈ pingTrace c, safe e := by
    unfold pingTrace
    apply combine
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact readingSlot _ 3 (by decide)
      · simp [safe,Registered.BoundedAccess,Registered.embed,Registered.timerReads,publicView,c]
      · exact plainOne _
    · split
      · exact pureList [284]
      · apply combine (combine (threshold 54) (pureList [240]))
        split
        · exact clamp _
        · exact combine (pureList [244,248]) (sums _ _)
  have finish : ∀ e ∈ finishTrace c, safe e := by
    unfold finishTrace
    rw [List.append_assoc]
    apply combine
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact readingSlot _ 1 (by decide)
      · exact plainOne _
      · simp [safe,Registered.BoundedAccess,Registered.embed,Registered.timerWrites,publicView,c,
          idleLocation,idleOffset]
    · apply combine ping
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · simp [safe,Registered.BoundedAccess,Registered.embed,Registered.timerWrites,publicView,c,
          pingLocation,pingOffset]
      · exact plainOne _
      · exact readingSlot _ 0 (by decide)
      · exact plainOne _
      · exact plainOne _
  by_cases off : waitWord c = 0
  · rw [schedule,if_pos off] at h
    rw [h] at he
    exact combine (combine localAccess (pureList [188])) finish e he
  · rw [schedule,if_neg off] at h
    obtain ⟨ctx,⟨_,_,conn,space,out,_⟩,rfl⟩ := h
    have leaf : ∀ e ∈ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx, safe e := by
      intro e he
      apply Registered.pto_access _ e (Quic.PTOPeriodUncapped.RISCV64.trace_access ctx e he) conn
      · rw [show ctx.p.spacePtr = slot c 5 from space]; exact slotRead 5 (by decide)
      · rw [show ctx.p.outPtr = slot c 6 from out]; exact slotWrite 6 (by decide)
    exact combine (combine localAccess leaf) (combine (firstIdle (ptoResult c)) finish) e he

theorem linux_baseline_equal : LinuxBaseline := by
  refine Registered.baseline model replay ?_ sameSchedule bounded ?_ ?_ ?_
  · intro l s trace t e run
    exact congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.2.2.2
  · intro l s trace t e run
    exact (congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.1).trans e.2.2.2.2.2.1
  · intro l s trace t e run
    obtain ⟨frame,_,ra,sp,_⟩ := run.2.2.2
    refine ⟨frame,?_⟩
    intro reg ns
    by_cases link : reg = .x1
    · subst reg
      exact ra.trans e.2.1.returnPC.symm
    by_cases stack : reg = .x2
    · subst reg
      exact sp.trans e.2.1.stack.symm
    exact frame.1 reg ⟨ns,link,stack⟩
  · intro l s ent
    obtain ⟨init,entry,⟨ram⟩,sep,base,_,_,_,_⟩ := ent
    obtain ⟨t,trace,sched,fetch,mem,abi,bound⟩ := core_equal s.call entry ram sep
    have leaf : ptoBase s.call = l.pto := by
      simp only [ptoBase,base,Registered.Load.base,Registered.Load.pto,Linked.ptoDistance]
      bv_omega
    have resume : continuation s.call = l.continuation := by rw [continuation,base]; rfl
    let final := { s with machine := t }
    refine ⟨trace.map Registered.embed, final, ⟨⟨trace,sched,rfl⟩,⟨init,trace,fetch,rfl⟩,?_,abi⟩,
      ⟨leaf,resume,?_⟩, ?_⟩
    · change (fun m : RAMMachine => t.mem = m.mem) = fun m => (referenceMemory s.call).mem = m.mem
      rw [mem]
    · by_cases off : waitWord s.call = 0
      · rw [if_pos off]
        rw [invocationFetched,if_pos off] at fetch
        rw [fetch.2]
      · rw [if_neg off]
        rw [invocationFetched,if_neg off] at fetch
        exact ⟨trace,fetch,rfl⟩
    · simpa only [List.length_map] using bound

theorem linux_image : byteImage = Linked.byteImage .linuxRV := linked_words_decode.1

end Quic.IdleReset.RISCV64
