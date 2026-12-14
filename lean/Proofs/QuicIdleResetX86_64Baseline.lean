import Expected.QuicIdleResetX86_64Baseline
import Proofs.QuicIdleResetBaseline
import Proofs.QuicIdleResetX86_64Core

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.Linked (Profile)
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private theorem localUnique {base : Word} {s t u : Cpu} {a b}
    (x : Fetched base s a t) (y : Fetched base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next live step _ ih =>
    cases y with
    | done => simp at len
    | next live₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem leafUnique {base : Word} {s t u : Cpu} {a b}
    (x : Quic.PTOPeriodUncapped.X86_64.FetchedFull base s a t) (y : Quic.PTOPeriodUncapped.X86_64.FetchedFull base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next live step _ ih =>
    cases y with
    | done => simp at len
    | next live₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem replay (p : Quic.PTOPeriodUncapped.Linked.Profile) : Registered.Replay (model p) := by
  intro s t a ran b u observed len
  have first := ran.2.1
  obtain ⟨x, path, ha⟩ := first
  obtain ⟨y, path₂, hb⟩ := observed
  have pair : t = u ∧ y = x := by
    unfold fetchedInvocation at path path₂
    split at path <;> rename_i h <;> simp only [h, if_true, if_false] at path₂
    · exact ⟨localUnique path.1 path₂.1 rfl, path₂.2.trans path.2.symm⟩
    · obtain ⟨i, j, _, pre, _, _, leaf, _, tail, tx⟩ := path
      obtain ⟨k, l, _, pre₂, _, _, leaf₂, _, tail₂, ty⟩ := path₂
      have start := localUnique pre pre₂ rfl
      subst k
      have middle := leafUnique leaf leaf₂ rfl
      subst l
      exact ⟨localUnique tail tail₂ rfl, ty.trans tx.symm⟩
  obtain ⟨stop, rfl⟩ := pair
  have same := hb.trans ha.symm
  subst u
  rw [same]
  exact ⟨rfl, ran⟩

private theorem nativeSchedule {s t : Cpu} {a b : List Quic.PTOPeriodUncapped.Event}
    (key : publicView s = publicView t) (sa : schedule s a) (sb : schedule t b) : a = b := by
  have base : s.rip = t.rip := congrArg Registered.Public.base key
  have conn : s.regs.rdi = t.regs.rdi := congrArg Registered.Public.conn key
  have clock : s.regs.rsi = t.regs.rsi := congrArg Registered.Public.clock key
  have keep : s.regs.rdx = t.regs.rdx := congrArg Registered.Public.keep key
  have stack : s.regs.rsp = t.regs.rsp := congrArg Registered.Public.stack key
  have vals : inputs s = inputs t := congrArg Registered.Public.values key
  have f : frameBase s = frameBase t := congrArg (·-64) stack
  have wait : waitWord s = waitWord t := by simp only [waitWord, vals]
  by_cases disabled : waitWord t = 0
  · rw [schedule, wait, if_pos disabled] at sa
    rw [schedule, if_pos disabled] at sb
    rw [sa,sb]
    simp only [disabledTrace, localTrace, localTail, saveTrace, callTrace, base, conn, clock, keep, f, vals, wait]
  · rw [schedule, wait, if_neg disabled] at sa
    rw [schedule, if_neg disabled] at sb
    obtain ⟨i, ⟨hi,ic,is,io,istack⟩,ha⟩ := sa
    obtain ⟨j, ⟨hj,jc,js,jo,jstack⟩,hb⟩ := sb
    have leaf := Quic.PTOPeriodUncapped.X86_64.public_trace (ptoBase t.rip) i j
      (hi.trans ((congrArg ptoInputs vals).trans hj.symm)) (ic.trans (conn.trans jc.symm))
      (is.trans ((congrArg (·+40) f).trans js.symm)) (io.trans ((congrArg (·+48) f).trans jo.symm))
      (istack.trans (f.trans jstack.symm))
    rw [ha,hb]
    simp only [checkedTrace, activeTail, localTrace, localTail, saveTrace, callTrace,
      ptoResult, base, conn, clock, keep, f, vals, wait, leaf]

private theorem sameSchedule (p : Profile) : Registered.sameTrace (model p) := by
  intro s t a b key sa sb
  obtain ⟨as',hs,rfl⟩ := sa
  obtain ⟨bs',ht,rfl⟩ := sb
  exact congrArg (List.map Registered.embed) (nativeSchedule key hs ht)

local macro "length_bound" : tactic =>
  `(tactic|
    repeat first
      | simp (config := {failIfUnchanged := true}) only [List.length_append,List.length_map,List.length_cons,List.length_nil,
          Nat.reduceAdd, Nat.reduceLe]
      | split
      | exact of_decide_eq_true rfl)

private theorem localLength (base : Word) (s : Cpu) : (localTrace base s).length ≤ 25 := by
  unfold localTrace callTrace chooseTrace convertTrace saveTrace
  length_bound

private theorem activeLength (base stack clock now idle : Word) (period : Option Word) :
    (activeTrace base stack clock now idle period).length ≤ 18 := by
  unfold activeTrace Timer.clampTrace Timer.capTrace
  cases period <;> length_bound

private theorem pingLength (base stack clock now ms : Word) : (pingTrace base stack clock now ms).length ≤ 13 := by
  unfold pingTrace Timer.clampTrace Timer.capTrace
  length_bound

private theorem returnLength (base conn clock keep stack now ms : Word) :
    (returnTrace base conn clock keep stack now ms).length ≤ 21 := by
  have h := pingLength base (stack+8) clock now ms
  unfold returnTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem leafLength (base : Word) (s : Cpu) :
    (Quic.PTOPeriodUncapped.X86_64.fullTrace base s).length ≤ 30 := by
  open Quic.PTOPeriodUncapped.X86_64 in
  simp only [fullTrace, invalidTrace, varianceTrace, remainingTrace, frontTrace, smoothTrace, failureTail,
    smoothSum, delayedSum, delayPrefix, delayedRoute, delayTrace, countTrace, backoffTrace,
    successTail]
  length_bound

private theorem traceLength {s : Cpu} {trace : List Quic.PTOPeriodUncapped.Event} (h : schedule s trace) :
    trace.length ≤ 110 := by
  have pre := localLength s.rip s
  have tail := returnLength s.rip s.regs.rdi s.regs.rsi s.regs.rdx (frameBase s) (inputs s).clockUs (inputs s).keepAliveMs
  by_cases disables : waitWord s = 0
  · rw [schedule, if_pos disables] at h
    rw [h]
    simp only [disabledTrace, localTail, List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [schedule, if_neg disables] at h
    obtain ⟨leaf,_,rfl⟩ := h
    have nested := leafLength (ptoBase s.rip) leaf
    have post := activeLength s.rip (frameBase s+8) s.regs.rsi (inputs s).clockUs (waitWord s) (ptoResult s)
    simp only [checkedTrace, activeTail, localTail, List.length_append]
    omega

private theorem bounded (p : Profile) (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace, Registered.BoundedAccess p (publicView s) e := by
  intro s trace scheduleBound e he
  obtain ⟨events,sched,rfl⟩ := scheduleBound
  obtain ⟨event,mem,rfl⟩ := List.mem_map.mp he
  let f := frameBase s
  let st := s.regs.rsp-56
  let base := s.rip
  let a := publicView s
  have frame : st = f+8 := by unfold st f frameBase; bv_omega
  have frameRet : st-8 = f := by unfold st f frameBase; bv_omega
  have atSlot (n : Nat) : st + BitVec.ofNat 64 n = f + BitVec.ofNat 64 (8+n) := by
    rw [frame, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have writeStack : Registered.stackWrites p a =
      [(f+8,8),(f+16,8),(f+24,8),(f+32,8),(f+40,8),(f+48,8),(f,8)] := by
    have eq : Registered.stackWrites p a =
        [(st,8),(st+8,8),(st+16,8),(st+24,8),(st+32,8),(st+40,8),(st-8,8)] := by
      rcases kind with rfl|rfl|rfl <;> rfl
    have a8 : st+8 = f+16 := atSlot 8
    have a16 : st+16 = f+24 := atSlot 16
    have a24 : st+24 = f+32 := atSlot 24
    have a32 : st+32 = f+40 := atSlot 32
    have a40 : st+40 = f+48 := atSlot 40
    rw [eq, a8, a16, a24, a32, a40, frameRet, frame]
  have readStack : Registered.stackReads p a = (s.regs.rsp,8) ::
      [(f+8,8),(f+16,8),(f+24,8),(f+32,8),(f+40,8),(f+48,8),(f,8)] := by
    rw [show Registered.stackReads p a = (s.regs.rsp,8) :: Registered.stackWrites p a by
      rcases kind with rfl|rfl|rfl <;> rfl, writeStack]
  have returnAddr : f+64 = s.regs.rsp := by unfold f frameBase; bv_omega
  let safe := fun evt => Registered.BoundedAccess p a (Registered.embed evt)
  have cleanup (pc : Word) : safe (pc,none,none) := by
    simp [safe, Registered.BoundedAccess, Registered.embed]
  have readOnly (pc addr : Word) (h : (addr,8) ∈ Registered.timerReads a ++ Registered.stackReads p a) :
      safe (pc,some (addr,8),none) := by
    simpa [safe, Registered.BoundedAccess, Registered.embed] using h
  have writeOnly (pc addr : Word) (h : (addr,8) ∈ Registered.timerWrites a ++ Registered.stackWrites p a) :
      safe (pc,none,some (addr,8)) := by
    simpa [safe, Registered.BoundedAccess, Registered.embed] using h
  have combine {x y : List Quic.PTOPeriodUncapped.Event}
      (hx : ∀ e ∈ x, safe e) (hy : ∀ e ∈ y, safe e) :
      ∀ e ∈ x++y, safe e := fun e h => (List.mem_append.mp h).elim (hx e) (hy e)
  have plainList (xs : List Nat) : ∀ e ∈ xs.map (plain base), safe e := by
    intro e he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
    exact cleanup _
  have rTimer (pc addr : Word) (h : (addr,8) ∈ Registered.timerReads a) : safe (pc,some (addr,8),none) :=
    readOnly pc addr (List.mem_append_left _ h)
  have rStack (pc addr : Word) (h : (addr,8) ∈ Registered.stackReads p a) : safe (pc,some (addr,8),none) :=
    readOnly pc addr (List.mem_append_right _ h)
  have wTimer (pc addr : Word) (h : (addr,8) ∈ Registered.timerWrites a) : safe (pc,none,some (addr,8)) :=
    writeOnly pc addr (List.mem_append_left _ h)
  have wStack (pc addr : Word) (h : (addr,8) ∈ Registered.stackWrites p a) : safe (pc,none,some (addr,8)) :=
    writeOnly pc addr (List.mem_append_right _ h)
  have clamps (timer : Timer) : ∀ e ∈ timer.clampTrace base, safe e := by
    intro e he
    simp only [Timer.clampTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> exact cleanup _
  have caps (timer : Timer) (sum : Word) : ∀ e ∈ timer.capTrace base sum, safe e := by
    unfold Timer.capTrace
    apply combine
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl <;> exact cleanup _
    · split
      · exact clamps timer
      · simp
  have saved : ∀ e ∈ saveTrace base s, safe e := by
    intro e he
    simp only [saveTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cleanup _
    · apply wStack; rw [writeStack]; simp [f]
    · apply wStack; rw [writeStack]; simp [f]
    · apply wStack; rw [writeStack]; simp [f]
    · apply rTimer; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · apply rTimer; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have callAccess : ∀ e ∈ callTrace base s (waitWord s), safe e := by
    unfold callTrace
    dsimp only
    apply combine
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl <;> exact cleanup _
    · split
      · simp
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl
        · apply wStack; rw [writeStack]; simp [f]
        · apply wStack; rw [writeStack]; simp [f]
        · exact cleanup _
        · exact cleanup _
        · apply wStack; rw [writeStack]; simp [f]
  have pre : ∀ e ∈ localTrace base s, safe e :=
    combine (combine (combine saved (plainList _)) (plainList _)) callAccess
  have slot16 : f+8+8 = f+16 := by rw [BitVec.add_assoc]; rfl
  have slot32 : f+8+24 = f+32 := by rw [BitVec.add_assoc]; rfl
  have slot48 : f+8+40 = f+48 := by rw [BitVec.add_assoc]; rfl
  have activeAccess : ∀ e ∈ activeTrace base (f+8) s.regs.rsi (inputs s).clockUs (waitWord s) (ptoResult s), safe e := by
    unfold activeTrace
    apply combine
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl <;> exact cleanup _
    · split
      · exact clamps .idle
      · apply combine
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl|rfl|rfl|rfl
          · apply rStack; rw [slot48, readStack]; simp
          all_goals exact cleanup _
        · split
          · exact clamps .idle
          · apply combine
            · intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl|rfl <;> exact cleanup _
            · split
              · exact clamps .idle
              · apply combine
                · intro e he
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
                  · apply rStack; rw [slot32, readStack]; simp
                  · exact cleanup _
                  · exact cleanup _
                  · apply rStack; rw [slot16, readStack]; simp
                  · apply rTimer; exact List.mem_cons_self
                  · exact cleanup _
                · split
                  · exact clamps .idle
                  · apply caps .idle
  have pingAccess : ∀ e ∈ pingTrace base (f+8) s.regs.rsi (inputs s).clockUs (inputs s).keepAliveMs, safe e := by
    unfold pingTrace
    apply combine (plainList _)
    split
    · intro e he
      rw [List.mem_singleton] at he
      subst e
      exact cleanup _
    · apply combine (plainList _)
      split
      · exact clamps .ping
      · apply combine
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl|rfl|rfl|rfl
          · exact cleanup _
          · apply rStack; rw [slot16, readStack]; simp
          · apply rTimer; exact List.mem_cons_self
          · exact cleanup _
        · split
          · exact clamps .ping
          · apply caps .ping
  have tailHead : ∀ e ∈
      [(address base 183, some (f+8,8), none), (address base 187, none, some (s.regs.rdi+idleOffset,8)),
       (address base 194, some (f+24,8), none), (address base 199, some (s.regs.rdx,8), none)], safe e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · apply rStack; rw [readStack]; simp [f]
    · apply wTimer; exact List.mem_cons_self
    · apply rStack; rw [readStack]; simp [f]
    · apply rTimer; exact List.mem_cons_of_mem _ List.mem_cons_self
  have tailEnd : ∀ e ∈
      [(address base 261, none, some (s.regs.rdi+pingOffset,8)), plain base 268, plain base 270,
       (address base 274, some (f+64,8), none)], safe e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · apply wTimer; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact cleanup _
    · exact cleanup _
    · apply rStack
      rw [returnAddr, readStack]
      exact List.mem_cons_self
  have tail : ∀ e ∈ localTail base s, safe e := combine (combine tailHead pingAccess) tailEnd
  by_cases disabled : waitWord s = 0
  · rw [schedule, if_pos disabled] at sched
    rw [sched] at mem
    exact combine (combine pre (plainList [176])) tail _ mem
  · rw [schedule, if_neg disabled] at sched
    obtain ⟨leaf, ⟨_,conn,space,out,stack⟩,rfl⟩ := sched
    have nested : ∀ e ∈ Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) leaf, safe e := by
      intro e he
      have dec := Quic.PTOPeriodUncapped.X86_64.trace_access _ leaf e he
      rcases dec with access|returns
      · exact Registered.pto_access _ e access conn
          (by change (leaf.regs.rsi,8) ∈ Registered.stackReads p a; rw [space, readStack]; simp [f])
          (by change (leaf.regs.rdx,8) ∈ Registered.stackWrites p a; rw [out, writeStack]; simp [f])
      · change Registered.BoundedAccess p a (Registered.embed e)
        unfold Registered.BoundedAccess Registered.embed
        rw [returns]
        simp [readStack, stack, f]
    exact combine (combine pre nested) (combine activeAccess tail) _ mem

private theorem baselineFor (p : Profile) (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ (sameSchedule p) (bounded p kind) ?_ ?_ ?_
  · intro l s trace t _ run
    exact run.2.2.2.2.2.1
  · intro l s trace t ent run
    exact run.2.2.2.1.trans ent.2.1
  · intro l s trace t _ run
    exact ⟨run.2.2.2.2.2.2.1, run.2.2.2.2.2.2.2.2⟩
  · intro l s ent
    obtain ⟨⟨r,w,x,e⟩,_,_⟩ := ent
    have er : Entry s.rip s r w x := e.ip.symm ▸ e
    obtain ⟨trace,t,sched,fetch,mem,abi⟩ := core_equal s r w x er
    have bound := traceLength sched
    have linkedPTO : ptoBase l.base = l.pto := by
      rcases kind with rfl|rfl|rfl <;> simp only [Registered.Load.base, Registered.Load.pto, Linked.ptoDistance, ptoBase] <;> bv_omega
    have linkedReturn : continuation l.base = l.continuation := by
      rcases kind with rfl|rfl|rfl <;> rfl
    refine ⟨trace.map Registered.embed,t,⟨⟨trace,sched,rfl⟩,⟨trace,fetch,rfl⟩,mem,abi⟩,
      ⟨linkedPTO,linkedReturn,?_⟩, ?_⟩
    · by_cases disables : waitWord s = 0
      · rw [if_pos disables]
        rw [fetchedInvocation, if_pos disables] at fetch
        rw [fetch.2, e.ip]
      · rw [if_neg disables]
        rw [fetchedInvocation, if_neg disables, e.ip] at fetch
        exact ⟨trace,fetch,rfl⟩
    · simpa only [List.length_map] using bound

theorem linux_baseline_equal : LinuxBaseline := baselineFor _ (Or.inl rfl)
theorem macos_baseline_equal : MacosBaseline := baselineFor _ (Or.inr (Or.inl rfl))
theorem windows_baseline_equal : WindowsBaseline := baselineFor _ (Or.inr (Or.inr rfl))

theorem linux_image : byteImage = Linked.byteImage .linuxX86 := rfl
theorem macos_image : byteImage = Linked.byteImage .macosX86 := by decide +kernel
theorem windows_image : byteImage = Linked.byteImage .windowsX86 := by decide +kernel

end Quic.IdleReset.X86_64
