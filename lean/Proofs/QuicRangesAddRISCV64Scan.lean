import Proofs.QuicRangesAddRISCV64Entry

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

def slotPtr (c : Invocation) (i : Nat) : Address := c.list + BitVec.ofNat 64 (8 + 16 * i)

theorem slot_advance (c : Invocation) (i : Nat) : slotPtr c i + 16#64 = slotPtr c (i+1) := by
  unfold slotPtr
  change c.list + BitVec.ofNat 64 (8 + 16 * i) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 16 * i + 16 = 8 + 16 * (i + 1) by omega]

theorem slot_word (c : Invocation) (i : Nat) : slotPtr c i =
    BitVec.ofNat 64 (RangesRemove.slotAddress c.list.toNat i) := by
  simp [slotPtr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem count_small (c : Invocation) : activeCount c < 256 :=
  (bytes c c.state c.list.toNat).toBitVec.isLt

private theorem shifted_count (c : Invocation) :
    (BitVec.ofNat 64 (activeCount c) <<< (4 : Nat)) = BitVec.ofNat 64 (16 * activeCount c) := by
  apply BitVec.eq_of_toNat_eq
  have small := count_small c
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow,
    Nat.mod_eq_of_lt (by omega : activeCount c < 2^64),
    Nat.mod_eq_of_lt (by omega : activeCount c * 16 < 2^64),
    Nat.mod_eq_of_lt (by omega : 16 * activeCount c < 2^64)]
  omega

structure ScanRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 42)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some (requestWord c 0)
  stop : ScratchGPR.get s .a2 = some (requestWord c 8)
  count : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 (activeCount c))
  cursor : ScratchGPR.get s .a4 = some (slotPtr c i)
  past : ScratchGPR.get s .a5 = some (slotPtr c (activeCount c))
  capacity : ScratchGPR.get s .a6 = some (requestWord c 16)
  memory : bytes c s = bytes c c.state

theorem initialize_scan (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (validated : Validated load c s) :
    ∃ t, Chain (transition load) s [siteObs load 32 4, siteObs load 36 4, siteObs load 40 2] t ∧
      ScanRegisters load c t 0 := by
  let first := slotPtr c 0
  let u := advance load s 32 4 .a4 first
  have step32 : transition load s (siteObs load 32 4) u :=
    step_addi input.1 input.2 validated.live (by decide +kernel) validated.pc 8 (.Regidx 10) .a4 c.list
      rfl (stage_read _ _ _ _ .a0 _ validated.list)
  have uLive : Tracked c u := advance_live validated.live 32 4 .a4 first
  let count := BitVec.ofNat 64 (activeCount c)
  let displacement := BitVec.ofNat 64 (16 * activeCount c)
  let v := advance load u 36 4 .a5 displacement
  have uCount : ScratchGPR.get u .a3 = some count :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans validated.count
  have step36 : transition load u (siteObs load 36 4) v := by
    have fetched := step_slli input.1 input.2 uLive (by decide +kernel : 36 ∈ offsets)
      (advance_pc load s 32 4 .a4 first) 4 (.Regidx 13) .a5 count rfl
      (stage_read _ _ _ _ .a3 _ uCount)
    change transition load u (siteObs load 36 4) (advance load u 36 4 .a5
      (BitVec.ofNat 64 (activeCount c) <<< (4 : Nat))) at fetched
    rw [shifted_count c] at fetched
    exact fetched
  have vLive : Tracked c v := advance_live uLive 36 4 .a5 displacement
  let t := advance load v 40 2 .a5 (slotPtr c (activeCount c))
  have vFirst : ScratchGPR.get v .a4 = some first :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans (advance_reg _ _ _ _ _ _)
  have step40 : transition load v (siteObs load 40 2) t := by
    have fetched := step_add input.1 input.2 vLive (by decide +kernel : 40 ∈ offsets)
      (advance_pc load u 36 4 .a5 displacement) (.Regidx 15) (.Regidx 14) .a5 displacement first rfl
      (stage_read _ _ _ _ .a5 _ (advance_reg _ _ _ _ _ _)) (stage_read _ _ _ _ .a4 _ vFirst)
    have cursor : displacement + first = slotPtr c (activeCount c) := by
      rw [BitVec.add_comm displacement first]
      simp [displacement, first, slotPtr, BitVec.ofNat_add, BitVec.add_assoc]
    rw [cursor] at fetched
    exact fetched
  have preserved (r : ScratchGPR) (not4 : r ≠ .a4) (not5 : r ≠ .a5) :
      ScratchGPR.get t r = ScratchGPR.get s r := by
    rw [advance_other _ _ _ _ _ _ _ not5, advance_other _ _ _ _ _ _ _ not5,
      advance_other _ _ _ _ _ _ _ not4]
  refine ⟨t, .next step32 (.next step36 (.next step40 (.nil _))),
    ⟨advance_live vLive 40 2 .a5 _, advance_pc _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_,
      advance_reg _ _ _ _ _ _, ?_, ?_⟩⟩
  · exact (preserved .a0 (by decide) (by decide)).trans validated.list
  · exact (preserved .a1 (by decide) (by decide)).trans validated.start
  · exact (preserved .a2 (by decide) (by decide)).trans validated.stop
  · exact (preserved .a3 (by decide) (by decide)).trans validated.count
  · exact (advance_other _ _ _ _ _ _ _ (by decide)).trans vFirst
  · exact (preserved .a6 (by decide) (by decide)).trans validated.capacity
  · rw [advance_data, advance_data, advance_data]
    exact validated.memory

theorem slot_distinct (c : Invocation) (i j : Nat) (iSmall : i ≤ activeCount c)
    (jSmall : j ≤ activeCount c) (ne : i ≠ j) : slotPtr c i ≠ slotPtr c j := by
  intro same
  unfold slotPtr at same
  have offsets : BitVec.ofNat 64 (8 + 16 * i) = BitVec.ofNat 64 (8 + 16 * j) := by bv_omega
  have vals := congrArg BitVec.toNat offsets
  have small := count_small c
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 16 * i < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 + 16 * j < 2^64)] at vals
  omega

theorem capacity_size (load : Load .linuxRV) (c : Invocation) (valid : validRequest c) :
    listBytes (bytes c c.state) (layout load c) = RangesRemove.listSize (requestWord c 16).toNat := by
  change (if (requestWord c 16).toNat = 4 ∨ (requestWord c 16).toNat = 6 then
    RangesRemove.listSize (requestWord c 16).toNat else 8) = _
  exact if_pos valid.1

attribute [local irreducible] bytes listBytes

theorem read_list_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (input : Entered registered load c) (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src dst : ScratchGPR) (base : Address) (offset : Nat)
    (listed : expandedAt off = some (width, .LOAD (imm, src.index, dst.index, false, 8)))
    (known : ScratchGPR.get s src = some base)
    (address : base + imm.signExtend 64 = c.list + BitVec.ofNat 64 offset)
    (within : offset+8 ≤ listBytes (bytes c c.state) (layout load c)) (aligned : offset % 8 = 0) :
    transition load s (siteObs load off width [⟨.read, c.list + BitVec.ofNat 64 offset, 8⟩])
      (advance load s off width dst (readWord (bytes c s) (c.list.toNat+offset))) := by
  have limit := input.2.list
  change c.list.toNat + listBytes (bytes c c.state) (layout load c) ≤ 2^64 at limit
  have loc : (c.list + BitVec.ofNat 64 offset).toNat = c.list.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : c.list.toNat+offset < 2^64)]
  have grant := input.1.listReads (stage load s off width) offset 8 (stage_live live off width).1
    (.inr rfl) within aligned
  rw [← address] at grant
  have fits : (base + imm.signExtend 64).toNat + 8 ≤ 2^64 := by rw [address, loc]; omega
  have fetched := step_load_word input.1 input.2 live member pc imm src dst base listed known grant fits
  rw [address, loc] at fetched
  exact fetched

theorem read_slot_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (input : Entered registered load c) (live : Tracked c s) (valid : validRequest c)
    (member : off ∈ offsets) (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src dst : ScratchGPR) (base : Address) (i part : Nat)
    (listed : expandedAt off = some (width, .LOAD (imm, src.index, dst.index, false, 8)))
    (known : ScratchGPR.get s src = some base)
    (address : base + imm.signExtend 64 = slotPtr c i + BitVec.ofNat 64 part)
    (inside : i < (requestWord c 16).toNat) (half : part = 0 ∨ part = 8) :
    transition load s (siteObs load off width [⟨.read, slotPtr c i + BitVec.ofNat 64 part, 8⟩])
      (advance load s off width dst
        (readWord (bytes c s) (RangesRemove.slotAddress c.list.toNat i + part))) := by
  have loc : slotPtr c i + BitVec.ofNat 64 part = c.list + BitVec.ofNat 64 (8 + 16 * i + part) := by
    simp [slotPtr, BitVec.ofNat_add, BitVec.add_assoc]
  have within : 8 + 16 * i + part + 8 ≤ listBytes (bytes c c.state) (layout load c) := by
    rw [capacity_size load c valid, RangesRemove.listSize]
    omega
  have aligned : (8 + 16 * i + part) % 8 = 0 := by omega
  have fetched := read_list_word input live member pc imm src dst base (8 + 16 * i + part)
    listed known (address.trans loc) within aligned
  rw [loc]
  have natLoc : RangesRemove.slotAddress c.list.toNat i + part = c.list.toNat+(8 + 16 * i + part) := by
    unfold RangesRemove.slotAddress
    omega
  rw [natLoc]
  exact fetched

def row (c : Invocation) (i : Nat) : Interval :=
  entryAt (bytes c c.state) (RangesRemove.slotAddress c.list.toNat i)

def scanTestTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) (atEnd : Bool) : List Obs :=
  [siteObs load 42 4] ++ if atEnd then []
    else [siteObs load 46 4 [⟨.read, slotPtr c i + 8#64, 8⟩], siteObs load 50 4]

structure ScanSelected (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (next : Nat) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry next)
  regs : ∀ r, r ≠ .t0 → ScratchGPR.get s r = match r with
    | .a0 => some c.list
    | .a1 => some (requestWord c 0)
    | .a2 => some (requestWord c 8)
    | .a3 => some (BitVec.ofNat 64 (activeCount c))
    | .a4 => some (slotPtr c i)
    | .a5 => some (slotPtr c (activeCount c))
    | .a6 => some (requestWord c 16)
    | .a7 => ScratchGPR.get s .a7
    | .t0 => ScratchGPR.get s .t0
  memory : bytes c s = bytes c c.state

private theorem known_scan (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (regs : ScanRegisters load c s i) (r : ScratchGPR) :
    ScratchGPR.get s r = match r with
    | .a0 => some c.list
    | .a1 => some (requestWord c 0)
    | .a2 => some (requestWord c 8)
    | .a3 => some (BitVec.ofNat 64 (activeCount c))
    | .a4 => some (slotPtr c i)
    | .a5 => some (slotPtr c (activeCount c))
    | .a6 => some (requestWord c 16)
    | .a7 => ScratchGPR.get s .a7
    | .t0 => ScratchGPR.get s .t0 := by
  cases r
  · rfl
  · exact regs.list
  · exact regs.start
  · exact regs.stop
  · exact regs.count
  · exact regs.cursor
  · exact regs.past
  · exact regs.capacity
  · rfl

theorem scan_end (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (regs : ScanRegisters load c s (activeCount c)) :
    ∃ t, Chain (transition load) s (scanTestTrace load c (activeCount c) true) t ∧
      ScanSelected load c t (activeCount c) 110 := by
  let t := branchState load s 42 4 110 true
  have step : transition load s (siteObs load 42 4) t := by
    have fetched := step_branch (dest := 110) input.1 input.2 regs.live (by decide +kernel : 42 ∈ offsets)
      regs.pc 68 .a4 .a5 (slotPtr c (activeCount c)) (slotPtr c (activeCount c)) .BEQ
      (by simp) rfl regs.cursor regs.past (by decide) (by decide)
    rw [show branchCond (slotPtr c (activeCount c)) (slotPtr c (activeCount c)) .BEQ = true by
      simp [branchCond]] at fetched
    exact fetched
  refine ⟨t, .next step (.nil _), ⟨branch_live regs.live 42 4 110 true, branch_pc _ _ _ _ _ _, ?_, ?_⟩⟩
  · intro r _
    cases r <;> try rw [branch_reg] <;> exact known_scan _ _ _ _ regs _
  · rw [branch_bytes]
    exact regs.memory

set_option maxHeartbeats 1100000 in
theorem scan_test (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c)
    (inside : i < activeCount c) (regs : ScanRegisters load c s i) :
    ∃ t, Chain (transition load) s (scanTestTrace load c i false) t ∧
      ScanSelected load c t i (if (requestWord c 0).toNat ≤ (row c i).stop.toNat then 58 else 54) ∧
      ScratchGPR.get t .t0 = some (row c i).stop := by
  let u := branchState load s 42 4 110 false
  have step42 : transition load s (siteObs load 42 4) u := by
    have fetched := step_branch (dest := 110) input.1 input.2 regs.live (by decide +kernel : 42 ∈ offsets)
      regs.pc 68 .a4 .a5 (slotPtr c i) (slotPtr c (activeCount c)) .BEQ
      (by simp) rfl regs.cursor regs.past (by decide) (by decide)
    have different := slot_distinct c i (activeCount c) (by omega) (by omega) (by omega)
    have flag : branchCond (slotPtr c i) (slotPtr c (activeCount c)) .BEQ = false := by
      simpa [branchCond] using different
    rw [flag] at fetched
    exact fetched
  have uLive : Tracked c u := branch_live regs.live 42 4 110 false
  have uCursor : ScratchGPR.get u .a4 = some (slotPtr c i) :=
    (branch_reg _ _ _ _ _ _ _).trans regs.cursor
  have uBytes : bytes c u = bytes c c.state :=
    (branch_bytes _ _ _ _ _ _ _).trans regs.memory
  let v := advance load u 46 4 .t0 (row c i).stop
  have step46 : transition load u (siteObs load 46 4 [⟨.read, slotPtr c i + 8#64, 8⟩]) v := by
    have cap := valid.2.1
    have fetched := read_slot_word input uLive valid (by decide +kernel : 46 ∈ offsets)
      (branch_pc load s 42 4 110 false) 8 .a4 .t0 (slotPtr c i) i 8 rfl uCursor rfl (by omega) (.inr rfl)
    rw [uBytes] at fetched
    exact fetched
  have vLive : Tracked c v := advance_live uLive 46 4 .t0 (row c i).stop
  have vStart : ScratchGPR.get v .a1 = some (requestWord c 0) := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
    exact regs.start
  let taken := branchCond (row c i).stop (requestWord c 0) .BGEU
  let t := branchState load v 50 4 58 taken
  have step50 : transition load v (siteObs load 50 4) t :=
    step_branch (dest := 58) input.1 input.2 vLive (by decide +kernel : 50 ∈ offsets)
      (advance_pc load u 46 4 .t0 (row c i).stop) 8 .t0 .a1 (row c i).stop (requestWord c 0)
      .BGEU (by simp) rfl (advance_reg _ _ _ _ _ _) vStart (by decide) (by decide)
  refine ⟨t, .next step42 (.next step46 (.next step50 (.nil _))),
    ⟨branch_live vLive 50 4 58 taken, ?_, ?_, ?_⟩, ?_⟩
  · have nextPC := branch_pc load v 50 4 58 taken
    have target : (if taken then 58 else 50+4) =
        (if (requestWord c 0).toNat ≤ (row c i).stop.toNat then 58 else 54) := by
      simp [taken, branchCond]
    rw [target] at nextPC
    exact nextPC
  · intro r notT0
    cases r
    case t0 => exact (notT0 rfl).elim
    case a7 => rfl
    all_goals
      rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
      exact known_scan _ _ _ _ regs _
  · rw [branch_bytes, advance_data, uBytes]
  · rw [branch_reg, advance_reg]

def scanSkipTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) : List Obs :=
  scanTestTrace load c i false ++ [siteObs load 54 2, siteObs load 56 2]

theorem scan_skip (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c)
    (inside : i < activeCount c) (regs : ScanRegisters load c s i)
    (before : (row c i).stop.toNat < (requestWord c 0).toNat) :
    ∃ t, Chain (transition load) s (scanSkipTrace load c i) t ∧ ScanRegisters load c t (i+1) := by
  obtain ⟨u, tested, selected, _⟩ := scan_test load c s i input valid inside regs
  have pc := selected.pc
  rw [if_neg (Nat.not_le_of_gt before)] at pc
  let v := advance load u 54 2 .a4 (slotPtr c (i+1))
  have step54 : transition load u (siteObs load 54 2) v := by
    have fetched := step_addi input.1 input.2 selected.live (by decide +kernel : 54 ∈ offsets)
      pc 16 (.Regidx 14) .a4 (slotPtr c i) rfl (stage_read _ _ _ _ .a4 _ (selected.regs .a4 (by decide)))
    change transition load u (siteObs load 54 2) (advance load u 54 2 .a4 (slotPtr c i + 16#64)) at fetched
    rw [slot_advance] at fetched
    exact fetched
  have vLive : Tracked c v := advance_live selected.live 54 2 .a4 (slotPtr c (i+1))
  let t := branchState load v 56 2 42 true
  have step56 : transition load v (siteObs load 56 2) t :=
    step_jump (dest := 42) input.1 input.2 vLive (by decide +kernel)
      (advance_pc load u 54 2 .a4 _) (-14) rfl (by decide) (by decide)
  have other (r : ScratchGPR) (different : r ≠ .a4) :
      ScratchGPR.get t r = ScratchGPR.get u r := by
    rw [branch_reg, advance_other _ _ _ _ _ _ _ different]
  refine ⟨t, chain_join tested (.next step54 (.next step56 (.nil _))),
    ⟨branch_live vLive 56 2 42 true, branch_pc _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (other .a0 (by decide)).trans (selected.regs .a0 (by decide))
  · exact (other .a1 (by decide)).trans (selected.regs .a1 (by decide))
  · exact (other .a2 (by decide)).trans (selected.regs .a2 (by decide))
  · exact (other .a3 (by decide)).trans (selected.regs .a3 (by decide))
  · rw [branch_reg, advance_reg]
  · exact (other .a5 (by decide)).trans (selected.regs .a5 (by decide))
  · exact (other .a6 (by decide)).trans (selected.regs .a6 (by decide))
  · rw [branch_bytes, advance_data]
    exact selected.memory

def scanPrefixTrace (load : Load .linuxRV) (c : Invocation) : Nat → Nat → List Obs
  | _, 0 => []
  | i, n+1 => scanSkipTrace load c i ++ scanPrefixTrace load c (i+1) n

theorem scan_prefix_length (load : Load .linuxRV) (c : Invocation) (i n : Nat) :
    (scanPrefixTrace load c i n).length = 5*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scanPrefixTrace, List.length_append, ih]
    change 5 + 5*n = 5*(n+1)
    omega

theorem scan_prefix (load : Load .linuxRV) (c : Invocation) (i n : Nat) (s : RAMMachine)
    (input : Entered registered load c) (valid : validRequest c)
    (inside : i+n ≤ activeCount c) (regs : ScanRegisters load c s i)
    (earlier : ∀ j, i ≤ j → j < i+n → (row c j).stop.toNat < (requestWord c 0).toNat) :
    ∃ t, Chain (transition load) s (scanPrefixTrace load c i n) t ∧ ScanRegisters load c t (i+n) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .nil _, regs⟩
  | succ n ih =>
    obtain ⟨u, skipped, next⟩ := scan_skip load c s i input valid (by omega) regs (earlier i (by omega) (by omega))
    obtain ⟨t, scanned, final⟩ := ih (i+1) u (by omega) next (fun j hi hj => earlier j (by omega) (by omega))
    exact ⟨t, chain_join skipped scanned, (show i+1+n = i+(n+1) by omega) ▸ final⟩

theorem classify_gap (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c)
    (inside : i < activeCount c) (selected : ScanSelected load c s i 58) :
    ∃ t, Chain (transition load) s
      [siteObs load 58 4 [⟨.read, slotPtr c i, 8⟩], siteObs load 62 4] t ∧
      ScanSelected load c t i (if (requestWord c 8).toNat < (row c i).start.toNat then 110 else 66) ∧
      ScratchGPR.get t .a7 = some (row c i).start ∧ ScratchGPR.get t .t0 = ScratchGPR.get s .t0 := by
  let u := advance load s 58 4 .a7 (row c i).start
  have step58 : transition load s (siteObs load 58 4 [⟨.read, slotPtr c i, 8⟩]) u := by
    have cap := valid.2.1
    have fetched := read_slot_word input selected.live valid (by decide +kernel : 58 ∈ offsets) selected.pc
      0 .a4 .a7 (slotPtr c i) i 0 rfl (selected.regs .a4 (by decide)) rfl (by omega) (.inl rfl)
    rw [selected.memory] at fetched
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] using fetched
  have uLive : Tracked c u := advance_live selected.live 58 4 .a7 (row c i).start
  have rhs : ScratchGPR.get u .a2 = some (requestWord c 8) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans (selected.regs .a2 (by decide))
  let taken := branchCond (requestWord c 8) (row c i).start .BLTU
  let t := branchState load u 62 4 110 taken
  have step62 : transition load u (siteObs load 62 4) t :=
    step_branch (dest := 110) input.1 input.2 uLive (by decide +kernel)
      (advance_pc load s 58 4 .a7 _) 48 .a2 .a7 (requestWord c 8) (row c i).start .BLTU
      (by simp) rfl rhs (advance_reg _ _ _ _ _ _) (by decide) (by decide)
  refine ⟨t, .next step58 (.next step62 (.nil _)),
    ⟨branch_live uLive 62 4 110 taken, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have atPC := branch_pc load u 62 4 110 taken
    have target : (if taken then 110 else 62+4) =
        (if (requestWord c 8).toNat < (row c i).start.toNat then 110 else 66) := by
      simp [taken, branchCond]
    rw [target] at atPC
    exact atPC
  · intro r different
    cases r
    case t0 => exact (different rfl).elim
    case a7 => rfl
    all_goals
      rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide)]
      exact selected.regs _ (by decide)
  · rw [branch_bytes, advance_data]
    exact selected.memory
  · rw [branch_reg, advance_reg]
  · rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide)]

end Quic.RangesAdd.RISCV64
