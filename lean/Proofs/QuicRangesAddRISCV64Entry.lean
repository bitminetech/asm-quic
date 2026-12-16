import Proofs.RISCV64ResidentWord
import Proofs.QuicRangesAddRISCV64Retire

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

theorem chain_join {step : RAMMachine → Obs → RAMMachine → Prop}
    {s t u : RAMMachine} {p q : List Obs} (first : Chain step s p t) (next : Chain step t q u) :
    Chain step s (p ++ q) u := by
  induction first with
  | nil => exact next
  | next hop _ ih => exact .next hop (ih next)

private theorem request_capacity_address {load : Load .linuxRV} {c : Invocation}
    (loans : Loans .linuxRV image (bytes c c.state) (layout load c)) :
    (c.request+16#64).toNat = c.request.toNat + 16 ∧ (c.request+16#64).toNat+8 ≤ 2^64 := by
  have extent := loans.request
  change c.request.toNat + 24 ≤ 2^64 at extent
  have address : (c.request+16#64).toNat = c.request.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : c.request.toNat + 16 < 2^64)]
  exact ⟨address, by rw [address]; omega⟩

theorem reject_at_238 (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 238)) :
    ∃ t, Chain (transition load) s [siteObs load 238 2, siteObs load 240 2] t ∧
      registered.complete load c t ∧ Tracked c t ∧ registered.status t = 2 ∧ bytes c t = bytes c s := by
  let u := advance load s 238 2 .a0 2
  let t := returnState load u 240 2
  have first : transition load s (siteObs load 238 2) u := by
    exact step_addi input.1 input.2 live (by decide +kernel) pc 2 (.Regidx 0) .a0 0 rfl
      (read_zero _)
  have uLive : Tracked c u := advance_live live 238 2 .a0 2
  have second := step_ret input.1 input.2 uLive (by decide +kernel : 240 ∈ offsets)
    (advance_pc load s 238 2 .a0 2) rfl
  refine ⟨t, .next first (.next second (.nil _)), return_pc _ _ _ _, return_live uLive _ _, ?_, ?_⟩
  · change (ScratchGPR.get t .a0).getD 0 = 2
    rw [return_reg, advance_reg]
    rfl
  · rw [return_bytes, advance_data]

def capacityTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  [siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩], siteObs load 4 2, siteObs load 6 4] ++
    if readWord (bytes c c.state) (c.request.toNat+16) = 4 then [] else [siteObs load 10 2, siteObs load 12 4]

set_option maxHeartbeats 1200000 in
/-- The first five possible instructions choose the supported list mode. -/
theorem select_capacity (load : Load .linuxRV) (c : Invocation)
    (input : Entered registered load c) :
    let capacity := readWord (bytes c c.state) (c.request.toNat + 16)
    let valid := capacity = 4 ∨ capacity = 6
    ∃ trace t, Runs registered load c trace t ∧ trace.length ≤ 5 ∧ Tracked c t ∧
      t.regs.get? .PC = some (atOffset load.actualEntry (if valid then 16 else 238)) ∧
      ScratchGPR.get t .a6 = some capacity ∧ ScratchGPR.get t .a0 = some c.list ∧
      ScratchGPR.get t .a1 = some c.request ∧ bytes c t = bytes c c.state ∧ trace = capacityTrace load c := by
  let s := c.state
  let capacity := readWord (bytes c s) (c.request.toNat + 16)
  have initialLive : Tracked c s := ⟨resident_refl _ _,fun _ h => h⟩
  have initialPC : s.regs.get? .PC = some (atOffset load.actualEntry 0) := by
    simpa [atOffset] using input.1.pc
  let u := advance load s 0 4 .a6 capacity
  have entry : transition load s (siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩]) u := by
    have staged := stage_live (load := load) initialLive 0 4
    have grant : readGrant c (stage load s 0 4) (c.request+16#64) 8 :=
      input.1.requestReads _ 16 staged.1 (by decide)
    have access := request_capacity_address input.2
    have step := step_load_word input.1 input.2 initialLive (by decide +kernel : 0 ∈ offsets)
      initialPC 16 .a1 .a6 c.request rfl input.1.args.2 grant access.2
    change transition load s (siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩])
      (advance load s 0 4 .a6 (readWord (bytes c s) (c.request+16#64).toNat)) at step
    rw [access.1] at step
    exact step
  let v := advance load u 4 2 .a7 4
  have uLive : Tracked c u := advance_live initialLive 0 4 .a6 capacity
  have li4 : transition load u (siteObs load 4 2) v :=
    step_addi input.1 input.2 uLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      4 (.Regidx 0) .a7 0 rfl (read_zero _)
  have vLive : Tracked c v := advance_live uLive 4 2 .a7 4
  have vCap : ScratchGPR.get v .a6 = some capacity := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), advance_reg]
  have vList : ScratchGPR.get v .a0 = some c.list := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), advance_other _ _ _ _ _ _ _ (by decide)]
    exact input.1.args.1
  have vRequest : ScratchGPR.get v .a1 = some c.request := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), advance_other _ _ _ _ _ _ _ (by decide)]
    exact input.1.args.2
  have vBytes : bytes c v = bytes c s := by rw [advance_data, advance_data]
  let taken := branchCond capacity 4 .BEQ
  let w := branchState load v 6 4 16 taken
  have br4 : transition load v (siteObs load 6 4) w :=
    step_branch (dest := 16) input.1 input.2 vLive (by decide +kernel : 6 ∈ offsets)
      (advance_pc load u 4 2 .a7 4) 10 .a6 .a7 capacity 4 .BEQ (by simp) rfl vCap
      (advance_reg load u 4 2 .a7 4) (by decide) (by decide)
  have wLive : Tracked c w := branch_live vLive 6 4 16 taken
  have wPC := branch_pc load v 6 4 16 taken
  have start : Chain (transition load) s
      [siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩], siteObs load 4 2, siteObs load 6 4] w :=
    .next entry (.next li4 (.next br4 (.nil _)))
  by_cases four : capacity = 4
  · have flag : taken = true := by simp [taken, branchCond, four]
    rw [show (if taken then 16 else 6+4) = 16 by rw [flag]; rfl] at wPC
    have valid : capacity = 4 ∨ capacity = 6 := .inl four
    refine ⟨_, w, start, by change 3 ≤ 5; decide, wLive, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change w.regs.get? .PC = some (atOffset load.actualEntry (if capacity = 4 ∨ capacity = 6 then 16 else 238))
      rw [if_pos valid]
      exact wPC
    · exact (branch_reg _ _ _ _ _ _ _).trans vCap
    · exact (branch_reg _ _ _ _ _ _ _).trans vList
    · exact (branch_reg _ _ _ _ _ _ _).trans vRequest
    · exact (branch_bytes _ _ _ _ _ _ _).trans vBytes
    · have h : readWord (bytes c c.state) (c.request.toNat+16) = 4 := four
      simp only [capacityTrace, if_pos h, List.append_nil]
  have flag : taken = false := by simpa [taken, branchCond] using four
  rw [show (if taken then 16 else 6+4) = 10 by rw [flag]; rfl] at wPC
  let x := advance load w 10 2 .a7 6
  have li6 : transition load w (siteObs load 10 2) x :=
    step_addi input.1 input.2 wLive (by decide +kernel) wPC 6 (.Regidx 0) .a7 0 rfl (read_zero _)
  have xLive : Tracked c x := advance_live wLive 10 2 .a7 6
  have xCap : ScratchGPR.get x .a6 = some capacity := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
    exact vCap
  let reject := branchCond capacity 6 .BNE
  let y := branchState load x 12 4 238 reject
  have br6 : transition load x (siteObs load 12 4) y :=
    step_branch (dest := 238) input.1 input.2 xLive (by decide +kernel : 12 ∈ offsets)
      (advance_pc load w 10 2 .a7 6) 226 .a6 .a7 capacity 6 .BNE (by simp) rfl xCap
      (advance_reg load w 10 2 .a7 6) (by decide) (by decide)
  have yLive : Tracked c y := branch_live xLive 12 4 238 reject
  have yPC := branch_pc load x 12 4 238 reject
  refine ⟨_, y, chain_join start (.next li6 (.next br6 (.nil _))), by change 5 ≤ 5; decide, yLive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change y.regs.get? .PC = some (atOffset load.actualEntry (if capacity = 4 ∨ capacity = 6 then 16 else 238))
    by_cases six : capacity = 6
    · have noReject : reject = false := by simp [reject, branchCond, six]
      rw [show (if reject then 238 else 12+4) = 16 by rw [noReject]; rfl] at yPC
      rw [if_pos (.inr six)]
      exact yPC
    · have doesReject : reject = true := by simpa [reject, branchCond] using six
      rw [show (if reject then 238 else 12+4) = 238 by rw [doesReject]; rfl] at yPC
      rw [if_neg (fun h => h.elim four six)]
      exact yPC
  · exact (branch_reg _ _ _ _ _ _ _).trans xCap
  · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
    exact vList
  · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
    exact vRequest
  · rw [branch_bytes, advance_data, branch_bytes]
    exact vBytes
  · have h : ¬ readWord (bytes c c.state) (c.request.toNat+16) = 4 := four
    simp only [capacityTrace, if_neg h]

/-- A capacity outside the two supported fixed lists rejects through the linked return. -/
theorem unsupported_capacity (load : Load .linuxRV) (c : Invocation)
    (input : Entered registered load c)
    (unsupported : ¬ RangesRemove.supportedCapacity
      (requestAt (bytes c c.state) c.request.toNat).capacity) :
    ∃ trace t, Runs registered load c trace t ∧ registered.complete load c t ∧
      TrackedABI load c t ∧ registered.status t = 2 ∧
      registered.after c t = registered.before c ∧ trace.length ≤ 7 := by
  obtain ⟨trace, s, prefixRun, len, live, pc, _, _, _, memory, _⟩ := select_capacity load c input
  have invalid : ¬ (readWord (bytes c c.state) (c.request.toNat+16) = 4 ∨
      readWord (bytes c c.state) (c.request.toNat+16) = 6) := fun h =>
    unsupported (h.imp (congrArg BitVec.toNat) (congrArg BitVec.toNat))
  rw [if_neg invalid] at pc
  obtain ⟨t, tail, done, tLive, status, unchanged⟩ := reject_at_238 load c s input live pc
  refine ⟨_, t, chain_join prefixRun tail, done, ⟨done, tLive⟩, status, unchanged.trans memory, ?_⟩
  rw [List.length_append]
  change trace.length + 2 ≤ 7
  omega

def entryCursor (c : Invocation) : Address := c.list + 8

def activeCount (c : Invocation) : Nat :=
  RangesRemove.count (bytes c c.state) c.list.toNat

def requestWord (c : Invocation) (off : Nat) : Address :=
  readWord (bytes c c.state) (c.request.toNat + off)

private theorem request_address {load : Load .linuxRV} {c : Invocation} (off : Nat)
    (loans : Loans .linuxRV image (bytes c c.state) (layout load c)) (fits : off+8 ≤ 24) :
    (c.request + BitVec.ofNat 64 off).toNat = c.request.toNat + off ∧
      (c.request + BitVec.ofNat 64 off).toNat + 8 ≤ 2^64 := by
  have extent := loans.request
  change c.request.toNat + 24 ≤ 2^64 at extent
  have address : (c.request + BitVec.ofNat 64 off).toNat = c.request.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : c.request.toNat + off < 2^64)]
  exact ⟨address, by rw [address]; omega⟩

theorem read_count (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 16))
    (list : ScratchGPR.get s .a0 = some c.list) (sameBytes : bytes c s = bytes c c.state) :
    transition load s (siteObs load 16 4 [⟨.read, c.list, 1⟩])
      (advance load s 16 4 .a3 (BitVec.ofNat 64 (activeCount c))) := by
  have footprint : 0+1 ≤ listBytes (bytes c c.state) (layout load c) := by
    unfold listBytes RangesRemove.listSize
    dsimp only
    split <;> omega
  have staged := stage_live (load := load) live 16 4
  have grant : readGrant c (stage load s 16 4) c.list 1 := by
    simpa using input.1.listReads _ 0 1 staged.1 (.inl rfl) footprint (by decide)
  have ready : readGrant c (stage load s 16 4) (c.list + (0#12).signExtend 64) 1 := by
    rw [show (0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact grant
  have step := step_load_byte input.1 input.2 live (by decide +kernel : 16 ∈ offsets)
    pc 0 .a0 .a3 c.list rfl list ready
  rw [show (0 : BitVec 12).signExtend 64 = (0 : Address) from rfl, show c.list + (0 : Address) = c.list from BitVec.add_zero _, sameBytes] at step
  have count : ((bytes c c.state c.list.toNat).toBitVec.zeroExtend 64) = BitVec.ofNat 64 (activeCount c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, activeCount,
      RangesRemove.count, UInt8.toNat_toBitVec]
  rw [count] at step
  exact step

theorem read_end (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 24))
    (request : ScratchGPR.get s .a1 = some c.request) (sameBytes : bytes c s = bytes c c.state) :
    transition load s (siteObs load 24 2 [⟨.read, c.request+8#64, 8⟩])
      (advance load s 24 2 .a2 (requestWord c 8)) := by
  have staged := stage_live (load := load) live 24 2
  have grant : readGrant c (stage load s 24 2) (c.request + 8#64) 8 :=
    input.1.requestReads _ 8 staged.1 (by decide)
  have access := request_address 8 input.2 (by decide)
  have step := step_load_word input.1 input.2 live (by decide +kernel : 24 ∈ offsets)
    pc 8 .a1 .a2 c.request rfl request grant access.2
  change transition load s (siteObs load 24 2 [⟨.read, c.request+8#64, 8⟩])
    (advance load s 24 2 .a2 (readWord (bytes c s) (c.request+8#64).toNat)) at step
  rw [access.1, sameBytes] at step
  exact step

theorem read_start (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 26))
    (request : ScratchGPR.get s .a1 = some c.request) (sameBytes : bytes c s = bytes c c.state) :
    transition load s (siteObs load 26 2 [⟨.read, c.request, 8⟩])
      (advance load s 26 2 .a1 (requestWord c 0)) := by
  have staged := stage_live (load := load) live 26 2
  have grant : readGrant c (stage load s 26 2) (c.request + BitVec.ofNat 64 0) 8 :=
    input.1.requestReads _ 0 staged.1 (by decide)
  have access := request_address 0 input.2 (by decide)
  have step := step_load_word input.1 input.2 live (by decide +kernel : 26 ∈ offsets)
    pc 0 .a1 .a1 c.request rfl request grant access.2
  rw [show (0 : BitVec 12).signExtend 64 = (0 : Address) from rfl, show c.request + (0 : Address) = c.request from BitVec.add_zero _, sameBytes] at step
  exact step

structure Validated (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 32)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some (requestWord c 0)
  stop : ScratchGPR.get s .a2 = some (requestWord c 8)
  count : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 (activeCount c))
  capacity : ScratchGPR.get s .a6 = some (requestWord c 16)
  memory : bytes c s = bytes c c.state

def validRequest (c : Invocation) : Prop :=
  RangesRemove.supportedCapacity (requestWord c 16).toNat ∧
    activeCount c ≤ (requestWord c 16).toNat ∧
    (requestWord c 0).toNat ≤ (requestWord c 8).toNat

def countCheckTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  [siteObs load 16 4 [⟨.read, c.list, 1⟩], siteObs load 20 4]

def orderCheckTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  [siteObs load 24 2 [⟨.read, c.request+8#64, 8⟩],
    siteObs load 26 2 [⟨.read, c.request, 8⟩], siteObs load 28 4]

def validateTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  capacityTrace load c ++ countCheckTrace load c ++ orderCheckTrace load c

open Classical in
def invalidTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  (if ¬ RangesRemove.supportedCapacity (requestWord c 16).toNat then capacityTrace load c
  else if (requestWord c 16).toNat < activeCount c then capacityTrace load c ++ countCheckTrace load c
  else validateTrace load c) ++ [siteObs load 238 2, siteObs load 240 2]

set_option maxHeartbeats 1600000 in
/-- The linked checks either reject without writes or reach the validated scan arguments. -/
theorem validate_request (load : Load .linuxRV) (c : Invocation)
    (input : Entered registered load c) :
    (validRequest c → ∃ t, Runs registered load c (validateTrace load c) t ∧ (validateTrace load c).length ≤ 10 ∧ Validated load c t) ∧
    (¬ validRequest c → ∃ t, Runs registered load c (invalidTrace load c) t ∧ (invalidTrace load c).length ≤ 12 ∧
      registered.complete load c t ∧ TrackedABI load c t ∧ registered.status t = 2 ∧
      registered.after c t = registered.before c) := by
  have invalidEnd {trace : List Obs} {s : RAMMachine} (run : Runs registered load c trace s)
      (len : trace.length ≤ 10) (live : Tracked c s)
      (pc : s.regs.get? .PC = some (atOffset load.actualEntry 238)) (memory : bytes c s = bytes c c.state) :
      ∃ t, Runs registered load c (trace ++ [siteObs load 238 2, siteObs load 240 2]) t ∧
        (trace ++ [siteObs load 238 2, siteObs load 240 2]).length ≤ 12 ∧
        registered.complete load c t ∧ TrackedABI load c t ∧ registered.status t = 2 ∧
        registered.after c t = registered.before c := by
    obtain ⟨t, tail, done, tLive, status, unchanged⟩ := reject_at_238 load c s input live pc
    refine ⟨t, chain_join run tail, ?_, done, ⟨done, tLive⟩, status, unchanged.trans memory⟩
    rw [List.length_append]
    change trace.length + 2 ≤ 12
    omega
  obtain ⟨head, s, entered, len, live, pc, cap, list, request, memory, shape⟩ := select_capacity load c input
  subst head
  by_cases supported : RangesRemove.supportedCapacity (requestWord c 16).toNat
  · have mode : requestWord c 16 = 4 ∨ requestWord c 16 = 6 :=
      supported.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
    change s.regs.get? .PC = some (atOffset load.actualEntry
      (if requestWord c 16 = 4 ∨ requestWord c 16 = 6 then 16 else 238)) at pc
    rw [if_pos mode] at pc
    let count := BitVec.ofNat 64 (activeCount c)
    let u := advance load s 16 4 .a3 count
    have loadCount := read_count load c s input live pc list memory
    have uLive : Tracked c u := advance_live live 16 4 .a3 count
    have uCap : ScratchGPR.get u .a6 = some (requestWord c 16) :=
      (advance_other _ _ _ _ _ _ _ (by decide)).trans cap
    have countNat : count.toNat = activeCount c := by
      unfold count
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      exact Nat.lt_trans (bytes c c.state c.list.toNat).toBitVec.isLt (by decide : 2^8 < 2^64)
    let taken := branchCond (requestWord c 16) count .BLTU
    let v := branchState load u 20 4 238 taken
    have branch := step_branch (dest := 238) input.1 input.2 uLive (by decide +kernel : 20 ∈ offsets)
      (advance_pc load s 16 4 .a3 count) 218 .a6 .a3 (requestWord c 16) count .BLTU
      (by simp) rfl uCap (advance_reg load s 16 4 .a3 count) (by decide) (by decide)
    have vLive : Tracked c v := branch_live uLive 20 4 238 taken
    have vPC := branch_pc load u 20 4 238 taken
    have vBytes : bytes c v = bytes c c.state := by rw [branch_bytes, advance_data, memory]
    have vRun : Runs registered load c
        (capacityTrace load c ++ countCheckTrace load c) v :=
      chain_join entered (.next loadCount (.next branch (.nil _)))
    by_cases large : (requestWord c 16).toNat < activeCount c
    · have flag : taken = true := by simp [taken, branchCond, countNat, large]
      rw [show (if taken then 238 else 20+4) = 238 by rw [flag]; rfl] at vPC
      have invalid : ¬ validRequest c := fun valid => Nat.not_lt_of_ge valid.2.1 large
      refine ⟨fun valid => (invalid valid).elim, fun _ => ?_⟩
      simp only [invalidTrace, if_neg (not_not_intro supported), if_pos large]
      exact invalidEnd vRun (by rw [List.length_append]; change (capacityTrace load c).length + 2 ≤ 10; omega)
        vLive vPC vBytes
    have flag : taken = false := by simp [taken, branchCond, countNat, large]
    rw [show (if taken then 238 else 20+4) = 24 by rw [flag]; rfl] at vPC
    have vRequest : ScratchGPR.get v .a1 = some c.request := by
      rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide)]
      exact request
    let w := advance load v 24 2 .a2 (requestWord c 8)
    have fetchedEnd := read_end load c v input vLive vPC vRequest vBytes
    have wLive : Tracked c w := advance_live vLive 24 2 .a2 (requestWord c 8)
    have wRequest : ScratchGPR.get w .a1 = some c.request :=
      (advance_other _ _ _ _ _ _ _ (by decide)).trans vRequest
    have wBytes : bytes c w = bytes c c.state := (advance_data _ _ _ _ _ _ _).trans vBytes
    let x := advance load w 26 2 .a1 (requestWord c 0)
    have fetchedStart := read_start load c w input wLive (advance_pc load v 24 2 .a2 (requestWord c 8))
      wRequest wBytes
    have xLive : Tracked c x := advance_live wLive 26 2 .a1 (requestWord c 0)
    have xEnd : ScratchGPR.get x .a2 = some (requestWord c 8) :=
      (advance_other _ _ _ _ _ _ _ (by decide)).trans (advance_reg _ _ _ _ _ _)
    let reversed := branchCond (requestWord c 8) (requestWord c 0) .BLTU
    let y := branchState load x 28 4 238 reversed
    have orderCheck := step_branch (dest := 238) input.1 input.2 xLive (by decide +kernel : 28 ∈ offsets)
      (advance_pc load w 26 2 .a1 (requestWord c 0)) 210 .a2 .a1 (requestWord c 8) (requestWord c 0)
      .BLTU (by simp) rfl xEnd (advance_reg _ _ _ _ _ _) (by decide) (by decide)
    have yLive : Tracked c y := branch_live xLive 28 4 238 reversed
    have yPC := branch_pc load x 28 4 238 reversed
    have yMemory : bytes c y = bytes c c.state := by rw [branch_bytes, advance_data, advance_data, vBytes]
    have yRun : Runs registered load c (validateTrace load c) y :=
      chain_join vRun (.next fetchedEnd (.next fetchedStart (.next orderCheck (.nil _))))
    have yLen : (validateTrace load c).length ≤ 10 := by
      unfold validateTrace
      simp only [List.length_append]
      change (capacityTrace load c).length + 2 + 3 ≤ 10
      omega
    by_cases reverse : (requestWord c 8).toNat < (requestWord c 0).toNat
    · have flag₂ : reversed = true := by simp [reversed, branchCond, reverse]
      rw [show (if reversed then 238 else 28+4) = 238 by rw [flag₂]; rfl] at yPC
      refine ⟨fun valid => (Nat.not_lt_of_ge valid.2.2 reverse).elim, fun _ => ?_⟩
      simp only [invalidTrace, if_neg (not_not_intro supported), if_neg large]
      exact invalidEnd yRun yLen yLive yPC yMemory
    have flag₂ : reversed = false := by simp [reversed, branchCond, reverse]
    rw [show (if reversed then 238 else 28+4) = 32 by rw [flag₂]; rfl] at yPC
    have valid : validRequest c := ⟨supported, Nat.le_of_not_gt large, Nat.le_of_not_gt reverse⟩
    constructor
    · intro _
      refine ⟨y, yRun, yLen, ⟨yLive, yPC, ?_, ?_, ?_, ?_, ?_, yMemory⟩⟩
      · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), advance_other _ _ _ _ _ _ _ (by decide),
          branch_reg, advance_other _ _ _ _ _ _ _ (by decide)]
        exact list
      · rw [branch_reg, advance_reg]
      · exact (branch_reg _ _ _ _ _ _ _).trans xEnd
      · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), advance_other _ _ _ _ _ _ _ (by decide),
          branch_reg, advance_reg]
      · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), advance_other _ _ _ _ _ _ _ (by decide),
          branch_reg]
        exact uCap
    · exact fun no => (no valid).elim
  · have invalid : ¬ (requestWord c 16 = 4 ∨ requestWord c 16 = 6) :=
      fun h => supported (h.imp (congrArg BitVec.toNat) (congrArg BitVec.toNat))
    change s.regs.get? .PC = some (atOffset load.actualEntry
      (if requestWord c 16 = 4 ∨ requestWord c 16 = 6 then 16 else 238)) at pc
    rw [if_neg invalid] at pc
    refine ⟨fun valid => (supported valid.1).elim, fun _ => ?_⟩
    simp only [invalidTrace, if_pos supported]
    exact invalidEnd entered (by omega) live pc memory

end Quic.RangesAdd.RISCV64
