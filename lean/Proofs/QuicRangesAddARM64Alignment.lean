import Proofs.QuicRangesAddARM64Permissions

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Chain Obs Fits)

private def aligned (a : Word) : Prop := a.toNat % 8 = 0

private def registersAligned (site : Nat) (cont : Word) (s : State) : Prop :=
  reg s 30 = cont ∧
  (site ≤ 85 → aligned (reg s 0)) ∧
  (site ≤ 9 → aligned (reg s 1)) ∧
  (13 ≤ site ∧ site ≤ 85 → aligned (reg s 4)) ∧
  (14 ≤ site ∧ site ≤ 85 → aligned (reg s 5)) ∧
  ((29 ≤ site ∧ site ≤ 39 ∨ 44 ≤ site ∧ site ≤ 51 ∨ 68 ≤ site ∧ site ≤ 82) →
    aligned (reg s 6)) ∧
  (69 ≤ site ∧ site ≤ 82 → aligned (reg s 7))

private def alignedEvent (e : Event) : Prop :=
  e.width = 1 ∨ (e.width = 8 ∧ aligned e.address)

private def atSite (base : Word) (site : Nat) (s : State) : Prop :=
  s.pc = base + BitVec.ofNat 64 (4 * site)

private def alignedState (base cont : Word) (s : State) : Prop :=
  s.pc = cont ∨ ∃ site, site < words.length ∧ atSite base site s ∧ registersAligned site cont s

private def SiteCheck (site : Nat) (bound : site < words.length) : Prop :=
  ∀ base cont s inst, decode words[site] = some inst → atSite base site s →
    registersAligned site cont s → ((program base).evalInst inst s).status = .Running →
    (∀ e ∈ (observe inst s).data, alignedEvent e) ∧
      alignedState base cont ((program base).evalInst inst s)

private theorem aligned_add {a b : Word} (ha : aligned a) (hb : aligned b) :
    aligned (a + b) := by
  unfold aligned at *
  bv_omega

private theorem aligned_sub {a b : Word} (ha : aligned a) (hb : aligned b) :
    aligned (a - b) := by
  unfold aligned at *
  bv_omega

private theorem aligned_shift (a : Word) : aligned (a <<< (4 : Nat)) := by
  unfold aligned
  bv_omega

private theorem sum_correct (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64]
  bv_omega

private theorem difference_correct (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64]
  bv_omega

set_option hygiene false in
local macro "at_decoded" site:num ins:term : tactic =>
  `(tactic| (
    intro base cont s inst fetched pc keep live
    have decoded : decode (words.getD $site 0) = some $ins := by decide +kernel
    change decode (words.getD $site 0) = some inst at fetched
    rw [decoded] at fetched
    obtain rfl := Option.some.inj fetched))

set_option hygiene false in
local macro "split_memory_check" : tactic =>
  `(tactic| (
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
      Bool.false_eq_true, if_false] at live ⊢
    split at live <;> rename_i permission
    all_goals first | contradiction | simp only [permission, Bool.false_eq_true, if_false]))

set_option hygiene false in
local macro "solve_events" : tactic =>
  `(tactic| (
    intro e seen
    simp only [observe, List.mem_singleton, List.not_mem_nil] at seen
    all_goals
      subst e
      first
      | exact .inl rfl
      | refine .inr ⟨rfl, aligned_add ?_ (by unfold aligned; decide +kernel)⟩
        simp (config := { decide := true }) only [registersAligned, and_true, true_and,
          true_implies, false_implies, false_or, or_false, and_false, false_and] at keep
        grind [reg]))

set_option hygiene false in
local macro "same_registers" : tactic =>
  `(tactic| (
    simp (config := { decide := true }) only [registersAligned, and_true, true_and,
      true_implies, false_implies, false_or, or_false, and_false, false_and] at keep ⊢
    simp [reg, State.advancePC, State.setPC, State.setStatus, State.setPState, State.setMem,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write] at keep ⊢
    first
    | exact keep
    | have eight : aligned 8#64 := by unfold aligned; decide +kernel
      have sixteen : aligned 16#64 := by unfold aligned; decide +kernel
      grind [aligned_add, aligned_sub, aligned_shift]))

set_option hygiene false in
local macro "next_site" target:num : tactic =>
  `(tactic| (
    refine .inr ⟨$target, by decide +kernel, ?_, ?_⟩
    · simp only [atSite, State.advancePC, State.setPC, State.writeReg, State.writeReg64,
        State.setPState, State.setMem]
      rw [show s.pc = _ from pc, BitVec.add_assoc]
      rfl
    · same_registers))

set_option hygiene false in
local macro "check_step" site:num ins:term "=>" next:num : tactic =>
  `(tactic| (
    at_decoded $site $ins
    constructor
    · solve_events
    · simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
        execLogicalShift, execCondSelect, execBitfield, execMoveWide, evalAddSub, evalLogical,
        shiftVal, shift64, State.readReg, State.writeReg, sum_correct, difference_correct,
        Bool.false_eq_true, Bool.true_eq, if_true, if_false, BitVec.shiftLeft_zero,
        BitVec.zero_or]
      next_site $next))

set_option hygiene false in
local macro "check_memory" site:num ins:term "=>" next:num : tactic =>
  `(tactic| (
    at_decoded $site $ins
    constructor
    · solve_events
    · split_memory_check
      next_site $next))

set_option hygiene false in
local macro "check_branch" site:num ins:term "=>" next:num : tactic =>
  `(tactic| (
    at_decoded $site $ins
    constructor
    · solve_events
    · simp only [Program.evalInst, execInstWithSvc]
      next_site $next))

set_option hygiene false in
local macro "check_conditional" site:num ins:term "=>" taken:num fallthrough:num : tactic =>
  `(tactic| (
    at_decoded $site $ins
    constructor
    · solve_events
    · simp only [Program.evalInst, execInstWithSvc]
      split
      · next_site $taken
      · next_site $fallthrough))

set_option hygiene false in
local macro "check_return" site:num ins:term : tactic =>
  `(tactic| (
    at_decoded $site $ins
    constructor
    · solve_events
    · exact .inl keep.1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
private theorem linked_site_check (n : Nat) (bound : n < words.length) : SiteCheck n bound :=
  match n, bound with
  | 0, _ => by check_memory 0 (.ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 1) 16)) => 1
  | 1, _ => by check_step 1 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) => 2
  | 2, _ => by check_conditional 2 (.bCond .EQ 12) => 5 3
  | 3, _ => by check_step 3 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 6 false) => 4
  | 4, _ => by check_conditional 4 (.bCond .NE 336) => 88 5
  | 5, _ => by check_memory 5 (.ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0)) => 6
  | 6, _ => by check_step 6 (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 6) .LSL 0) => 7
  | 7, _ => by check_conditional 7 (.bCond .HI 324) => 88 8
  | 8, _ => by check_memory 8 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 1) 8)) => 9
  | 9, _ => by check_memory 9 (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) => 10
  | 10, _ => by check_step 10 (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 2) .LSL 0) => 11
  | 11, _ => by check_conditional 11 (.bCond .HI 308) => 88 12
  | 12, _ => by check_step 12 (.addSubImm .W64 .ADD (.gpr 4) (.gpr 0) 8 false) => 13
  | 13, _ => by check_step 13 (.addSubShift .W64 .ADD (.gpr 5) (.gpr 4) (.gpr 3) .LSL 4) => 14
  | 14, _ => by check_step 14 (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0) => 15
  | 15, _ => by check_conditional 15 (.bCond .EQ 100) => 40 16
  | 16, _ => by check_memory 16 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 4) 8)) => 17
  | 17, _ => by check_step 17 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 1) .LSL 0) => 18
  | 18, _ => by check_conditional 18 (.bCond .CS 12) => 21 19
  | 19, _ => by check_step 19 (.addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 16 false) => 20
  | 20, _ => by check_branch 20 (.b (-24)) => 14
  | 21, _ => by check_memory 21 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 4) 0)) => 22
  | 22, _ => by check_step 22 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 2) .LSL 0) => 23
  | 23, _ => by check_conditional 23 (.bCond .HI 68) => 40 24
  | 24, _ => by check_step 24 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) => 25
  | 25, _ => by check_step 25 (.condSelect .W64 .CSEL (.gpr 1) (.gpr 7) (.gpr 1) .CC) => 26
  | 26, _ => by check_step 26 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 27
  | 27, _ => by check_step 27 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 28
  | 28, _ => by check_step 28 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 4) 16 false) => 29
  | 29, _ => by check_step 29 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 5) .LSL 0) => 30
  | 30, _ => by check_conditional 30 (.bCond .EQ 152) => 68 31
  | 31, _ => by check_memory 31 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 6) 0)) => 32
  | 32, _ => by check_step 32 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 2) .LSL 0) => 33
  | 33, _ => by check_conditional 33 (.bCond .HI 140) => 68 34
  | 34, _ => by check_memory 34 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) => 35
  | 35, _ => by check_step 35 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 36
  | 36, _ => by check_step 36 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 37
  | 37, _ => by check_step 37 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 16 false) => 38
  | 38, _ => by check_step 38 (.addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false) => 39
  | 39, _ => by check_branch 39 (.b (-40)) => 29
  | 40, _ => by check_step 40 (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 6) .LSL 0) => 41
  | 41, _ => by check_conditional 41 (.bCond .EQ 44) => 52 42
  | 42, _ => by check_step 42 (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) => 43
  | 43, _ => by check_step 43 (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 5) .LSL 0) => 44
  | 44, _ => by check_step 44 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0) => 45
  | 45, _ => by check_conditional 45 (.bCond .EQ 152) => 83 46
  | 46, _ => by check_step 46 (.addSubImm .W64 .SUB (.gpr 6) (.gpr 6) 16 false) => 47
  | 47, _ => by check_memory 47 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 6) 0)) => 48
  | 48, _ => by check_memory 48 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) => 49
  | 49, _ => by check_memory 49 (.str .X64 (.gpr 7) (.Offset (.gpr 6) 16)) => 50
  | 50, _ => by check_memory 50 (.str .X64 (.gpr 8) (.Offset (.gpr 6) 24)) => 51
  | 51, _ => by check_branch 51 (.b (-28)) => 44
  | 52, _ => by check_step 52 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) => 53
  | 53, _ => by check_conditional 53 (.bCond .NE 148) => 90 54
  | 54, _ => by check_step 54 (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0) => 55
  | 55, _ => by check_conditional 55 (.bCond .NE 8) => 57 56
  | 56, _ => by check_step 56 (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 16 false) => 57
  | 57, _ => by check_memory 57 (.ldr .W64 .X64 false (.gpr 7) (.UnscaledOffset (.gpr 5) (-16))) => 58
  | 58, _ => by check_step 58 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) => 59
  | 59, _ => by check_step 59 (.condSelect .W64 .CSEL (.gpr 1) (.gpr 7) (.gpr 1) .CC) => 60
  | 60, _ => by check_memory 60 (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 5) (-8))) => 61
  | 61, _ => by check_step 61 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 62
  | 62, _ => by check_step 62 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 63
  | 63, _ => by check_step 63 (.addSubImm .W64 .SUB (.gpr 3) (.gpr 4) 8 false) => 64
  | 64, _ => by check_step 64 (.addSubShift .W64 .SUB (.gpr 3) (.gpr 3) (.gpr 0) .LSL 0) => 65
  | 65, _ => by check_step 65 (.bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 4 63) => 66
  | 66, _ => by check_step 66 (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) => 67
  | 67, _ => by check_step 67 (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 5) .LSL 0) => 68
  | 68, _ => by check_step 68 (.addSubImm .W64 .ADD (.gpr 7) (.gpr 4) 16 false) => 69
  | 69, _ => by check_step 69 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0) => 70
  | 70, _ => by check_conditional 70 (.bCond .EQ 52) => 83 71
  | 71, _ => by check_step 71 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 5) .LSL 0) => 72
  | 72, _ => by check_conditional 72 (.bCond .EQ 44) => 83 73
  | 73, _ => by check_step 73 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 5) .LSL 0) => 74
  | 74, _ => by check_conditional 74 (.bCond .NE 8) => 76 75
  | 75, _ => by check_step 75 (.addSubImm .W64 .SUB (.gpr 6) (.gpr 6) 16 false) => 76
  | 76, _ => by check_memory 76 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 0)) => 77
  | 77, _ => by check_memory 77 (.str .X64 (.gpr 8) (.Offset (.gpr 7) 0)) => 78
  | 78, _ => by check_memory 78 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) => 79
  | 79, _ => by check_memory 79 (.str .X64 (.gpr 8) (.Offset (.gpr 7) 8)) => 80
  | 80, _ => by check_step 80 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 16 false) => 81
  | 81, _ => by check_step 81 (.addSubImm .W64 .ADD (.gpr 7) (.gpr 7) 16 false) => 82
  | 82, _ => by check_branch 82 (.b (-44)) => 71
  | 83, _ => by check_memory 83 (.str .X64 (.gpr 1) (.Offset (.gpr 4) 0)) => 84
  | 84, _ => by check_memory 84 (.str .X64 (.gpr 2) (.Offset (.gpr 4) 8)) => 85
  | 85, _ => by check_memory 85 (.str .B8 (.gpr 3) (.Offset (.gpr 0) 0)) => 86
  | 86, _ => by check_step 86 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) => 87
  | 87, _ => by check_return 87 (.ret (.gpr (-2)))
  | 88, _ => by check_step 88 (.moveWide .W64 .MOVZ (.gpr 0) 2 0) => 89
  | 89, _ => by check_return 89 (.ret (.gpr (-2)))
  | 90, _ => by check_step 90 (.moveWide .W64 .MOVZ (.gpr 0) 1 0) => 91
  | 91, _ => by check_return 91 (.ret (.gpr (-2)))
  | n + 92, bounded => by
    have size : words.length = 92 := by decide +kernel
    omega

private theorem atSite_unique {base : Word} {s : State} {left right : Nat}
    (leftBound : left < words.length) (rightBound : right < words.length)
    (first : atSite base left s) (second : atSite base right s) : left = right := by
  have size : words.length = 92 := by decide +kernel
  unfold atSite at first second
  have same : BitVec.ofNat 64 (4 * left) = BitVec.ofNat 64 (4 * right) := by
    have eq := first.symm.trans second
    bv_omega
  have leftSmall : 4 * left < 2^64 := by omega
  have rightSmall : 4 * right < 2^64 := by omega
  have natSame := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftSmall, Nat.mod_eq_of_lt rightSmall] at natSame
  omega

private theorem located_data_aligned {base cont : Word} {s t : State} {trace : List Obs}
    (run : Chain (locatedTransition base cont) s trace t) (final : t.status = .Running)
    (initial : alignedState base cont s) :
    ∀ o ∈ trace, ∀ e ∈ o.data, alignedEvent e := by
  induction run with
  | nil => simp
  | @next state mid last obs rest head tail ih =>
    obtain ⟨next, _, inst, fetched, observed, evaluated⟩ := head.1
    obtain ⟨site, pc, decoded⟩ := head.2.2.2
    obtain done | ⟨n, bound, sitePC, regs⟩ := initial
    · exact (next done).elim
    have same := atSite_unique bound site.isLt sitePC pc
    subst n
    have running : ((program base).evalInst inst state).status = .Running := by
      rw [← evaluated]
      cases tail with
      | nil => exact final
      | next nextStep _ => exact nextStep.1.2.1
    obtain ⟨alignedData, alignedNext⟩ :=
      linked_site_check site.val site.isLt base cont state inst (decoded.trans fetched) pc regs running
    intro o seen e event
    rcases List.mem_cons.mp seen with here | later
    · subst o
      exact alignedData e (observed ▸ event)
    · exact ih final (evaluated.symm ▸ alignedNext) o later e event

private theorem registered_data_alignment (os : OS) :
    AllRuns (registered os) fun _ _ trace _ =>
      ∀ o ∈ trace, ∀ e ∈ o.data, alignedEvent e := by
  intro load s trace t entered candidate o obs e event
  obtain ⟨final, canonical, path, _, finish, abi, _, _⟩ := registered_execution os load s entered
  obtain ⟨tail, traceEq, _⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) (located_runs path) finish candidate
  have initial : alignedState load.actualEntry (layout load s).continuation s := by
    refine .inr ⟨0, by decide +kernel, ?_, ?_⟩
    · simpa [atSite] using entered.1.pc
    · exact ⟨entered.1.continuation, fun _ => entered.2.listAlignment,
        fun _ => entered.2.requestAlignment, by omega, by omega, by omega, by omega⟩
  have occurs : o ∈ canonical := by rw [traceEq]; exact List.mem_append_left tail obs
  exact located_data_aligned path abi.2.2.1 initial o occurs e event

private theorem fit_of_aligned (r : Region) (e : Event)
    (endAligned : (r.base.toNat + r.size) % 8 = 0)
    (start : r.Contains e.address) (access : alignedEvent e) : Fits r e := by
  change r.base.toNat ≤ e.address.toNat ∧ e.address.toNat < r.base.toNat + r.size at start
  refine ⟨start.1, ?_⟩
  obtain one | ⟨eight, boundary⟩ := access
  · omega
  · unfold aligned at boundary
    omega

private theorem list_end_aligned (memory : ByteMemory) (l : Layout)
    (base : l.list.toNat % 8 = 0) :
    ((listLoan memory l).base.toNat + (listLoan memory l).size) % 8 = 0 := by
  unfold listLoan listBytes
  dsimp only
  split
  · simp only [RangesRemove.listSize]
    omega
  · omega

private theorem request_end_aligned (l : Layout) (base : l.request.toNat % 8 = 0) :
    ((requestLoan l).base.toNat + (requestLoan l).size) % 8 = 0 := by
  change (l.request.toNat + 24) % 8 = 0
  omega

set_option maxHeartbeats 400000 in
/-- Every actual ARM64 fetch, read and write fits entirely in its borrowed region. -/
theorem registered_trace_safe (os : OS) :
    AllRuns (registered os) fun load s trace _ =>
      ∀ o ∈ trace, safe os.profile image (memoryBytes s.mem) (layout load s) o.fetch ∧
        ∀ e ∈ o.data, safe os.profile image (memoryBytes s.mem) (layout load s) e := by
  intro load s trace t entered run o obs
  refine ⟨registered_fetch_safe os load s trace t entered run o obs, ?_⟩
  intro e event
  have access := registered_data_alignment os load s trace t entered run o obs e event
  have positive : 0 < e.width := by rcases access with one | ⟨eight, _⟩ <;> omega
  have firstAddress : e.address + BitVec.ofNat 64 0 = e.address := BitVec.add_zero _
  have first := registered_data_bytes os load s trace t entered run o obs e event 0 positive
  have listAligned := list_end_aligned (memoryBytes s.mem) (layout load s) entered.2.listAlignment
  have requestAligned := request_end_aligned (layout load s) entered.2.requestAlignment
  refine ⟨positive, ?_⟩
  cases k : e.kind with
  | fetch => simp [k] at first
  | read =>
    simp only [k, firstAddress] at first
    rcases first with inList | inRequest
    · exact .inl (fit_of_aligned _ e listAligned inList access)
    · exact .inr (.inl (fit_of_aligned _ e requestAligned inRequest access))
  | write =>
    simp only [k, firstAddress] at first
    exact fit_of_aligned _ e listAligned first access

end Quic.RangesAdd.ARM64
