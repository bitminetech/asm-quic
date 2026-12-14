import Models.RISCV64Dispatch
import Requirements.QuicCCAckedRFCRISCV64
import Proofs.QuicCCAckedRISCV64
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CCAckedRFC.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.CCAcked
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx

private def instructionAt : Nat → instruction
  | 0 => .LOAD (0, r 13, r 13, false, 8)
  | 4 => .BTYPE (12, r 0, r 13, .BEQ)
  | 8 => .ITYPE (0, r 0, r 10, .ADDI)
  | _ => .JALR (0, r 1, r 0)

/-- The pinned Sail dispatcher reduced at each decoded PC, with the Linux
ordinary-memory interpretation applied only to the selected handler. -/
private def selectedHandlers : List (SailM ExecutionResult) :=
  [rvDispatch[instructionAt 0], rvDispatch[instructionAt 4],
   rvDispatch[instructionAt 8], rvDispatch[instructionAt 12]]

theorem executeGate_agrees (off : Nat) (inImage : off ∈ offsets) :
    CCAcked.RISCV64.executeSite (instructionAt off) = selectedHandlers[off / 4]?.getD (pure (.Illegal_Instruction ())) := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl <;> rfl

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decodeAt (s : RAMMachine) (i : Nat) (hi : i ∈ offsets)
    (disabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (instructionAt i) s := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  all_goals
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, disabled, ↓reduceIte]
    rfl

private theorem continuationRegs (c : Context) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (a3 : reg ≠ .x13) :
    c.body.p.entry.regs.get? reg = c.entry.regs.get? reg := by
  rw [c.bodyEntryEq]
  simp only [continued, loaded, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next,
    read_put_other _ _ _ _ a3]

private theorem bodyFrame (c : Context) :
    ProtectedFrame c.body.footprint c.body.p.entry c.entry := by
  refine ⟨?_, ?_⟩
  · intro reg keeps
    apply continuationRegs c reg <;> intro eq <;> subst reg <;> simp [ScratchRegister] at keeps
  · rw [c.bodyEntryEq]
    exact fun _ _ => rfl

private theorem framePut (c : Context) {s : RAMMachine}
    (h : ProtectedFrame c.body.footprint c.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.body.footprint c.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem initialFrame (c : Context) : ProtectedFrame c.body.footprint c.entry c.entry :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private def stage (c : Context) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (relativeAddress c.base (off + 4))

private theorem stageFrame (c : Context) (off : Nat) {s : RAMMachine}
    (frame : ProtectedFrame c.body.footprint c.entry s) :
    ProtectedFrame c.body.footprint c.entry (stage c off s) :=
  framePut c frame _ _ (by simp [ScratchRegister])

private theorem originalMisa (c : Context) :
    c.entry.regs.get? .misa = some 0x800000000014112d#64 :=
  (bodyFrame c).1 .misa (by simp [ScratchRegister]) ▸ c.body.misa

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.body.footprint c.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame (frame_trans (bodyFrame c) frame) c.body.misa
    c.body.supervisor c.body.machine c.body.privilege

private theorem basePlus (c : Context) (off : Nat) (neq : off ≠ 0) (bound : off < 2^64) :
    relativeAddress c.base off ≠ c.base := by
  intro h
  have z : BitVec.ofNat 64 off = 0 := by
    have eq := congrArg (fun x => x - c.base) h
    change (c.base + BitVec.ofNat 64 off) - c.base = c.base - c.base at eq
    rw [BitVec.add_comm c.base, BitVec.add_sub_cancel, BitVec.sub_self] at eq
    exact eq
  have eq := congrArg BitVec.toNat z
  simp [Nat.mod_eq_of_lt bound, neq] at eq

private theorem pureEvent (c : Context) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.base off))
    (neq : off ≠ 0) (bound : off < 2^64) :
    observeGate c.base s = some (relativeAddress c.base off, none, none) := by
  simp [observeGate, pc, basePlus c off neq bound]

private theorem fetched (c : Context) (s after : RAMMachine) (off : Nat) (next : Address)
    (hi : off ∈ offsets) (frame : ProtectedFrame c.body.footprint c.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base off))
    (full : isRVC (halfword off) = false)
    (event : observeGate c.base s = some ev)
    (effect : (CCAcked.RISCV64.executeSite (instructionAt off)).run (stage c off s) =
      .ok (.Retire_Success ()) after)
    (dest : after.regs.get? .nextPC = some next) {u : RAMMachine} {trace : List TraceEvent}
    (tail : Fetched c.base (put after .PC next) trace u) :
    Fetched c.base s (ev :: trace) u := by
  have loaded := fetch_from_mapping _ _ _ pc (c.gateAligned off hi)
    (zca_of_frame frame (originalMisa c))
    (initialFetchGranules_to_fetchGranules (c.fetch s frame off hi))
  simp only [full, Bool.false_eq_true, if_false] at loaded
  have decoded := decodeAt s off hi (landingDisabled c frame)
  have advance : relativeAddress c.base (off + 4) = relativeAddress c.base off + 4#64 := by
    simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]
  rw [stage, advance] at effect
  exact .next event (retire_base CCAcked.RISCV64.executeSite _ _ _ _ pc loaded decoded effect dest) tail

private theorem readMapped (c : Context) (s : RAMMachine)
    (frame : ProtectedFrame c.body.footprint c.entry s)
    (memory : s.mem = c.entry.mem)
    (source : (rX_bits (r 13)).run s = .ok c.flagPtr s) :
    (vmem_read (r 13) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (underused c)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.body.mstatus
  have total := frame_trans (bodyFrame c) frame
  obtain ⟨mode, modeRun⟩ := c.body.mode s total.1
  have atStatus' : s.regs.get? .mstatus = some status :=
    (total.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (total.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.body.privilege
  have grant := c.load s frame (fun _ _ => by rw [memory])
  have ram : OrdinaryRead c.body.map s c.flagPtr 8 (.Load .Data) :=
    ⟨c.physicalFlag, grant.translated, grant.data⟩
  have unm := grant.unmasked
  have equal : c.flagPtr + 0#64 = c.flagPtr := BitVec.add_zero _
  rw [← equal] at ram unm
  have read := registerWordRead (r 13) source unm status mode atStatus' mprv user modeRun ram
    (show (c.flagPtr + 0#64).toNat % 8 = 0 by simpa only [equal] using c.flagExtent.1)
  simpa only [equal, underused] using read

private theorem executeLoad (s t : RAMMachine) (value : Word)
    (read : (vmem_read (r 13) 0 8 (.Load .Data) false false false).run s = .ok (.Ok value) s)
    (write : (wX_bits (r 13) value).run s = .ok () t) :
    (execute_LOAD 0 (r 13) (r 13) false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits (r 13) (extend_value false value) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  have sign : extend_value (k_n := 64) false value = value := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rw [sign]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

private theorem loadFlag (c : Context) {u : RAMMachine} {trace : List TraceEvent}
    (tail : Fetched c.base (loaded c.entry c.base (underused c)) trace u) :
    Fetched c.base c.entry ((c.base, some (c.flagPtr, 8), none) :: trace) u := by
  let s := stage c 0 c.entry
  have ptr : s.regs.get? .x13 = some c.flagPtr :=
    (read_put_other _ _ _ _ (by decide)).trans c.flagReg
  have source : (rX_bits (r 13)).run s = .ok c.flagPtr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ ptr]
  have pc : c.entry.regs.get? .PC = some (relativeAddress c.base 0) := by
    simpa [relativeAddress] using c.pc
  have event : observeGate c.base c.entry = some (c.base, some (c.flagPtr, 8), none) := by
    simp [observeGate, c.pc, c.flagReg]
  exact fetched c c.entry (put s .x13 (underused c)) 0 _ (by decide)
    (initialFrame c) pc (by decide +kernel) event
    (executeLoad s _ _ (readMapped c s (stageFrame c 0 (initialFrame c)) rfl source) rfl)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) tail

private def stopped (c : Context) : RAMMachine :=
  put (stage c 4 (loaded c.entry c.base (underused c))) .PC (relativeAddress c.base 8)

private theorem loadedFrame (c : Context) :
    ProtectedFrame c.body.footprint c.entry (loaded c.entry c.base (underused c)) :=
  framePut c (framePut c (stageFrame c 0 (initialFrame c)) .x13 _ (by simp [ScratchRegister]))
    .PC _ (by simp [ScratchRegister])

private theorem stoppedFrame (c : Context) :
    ProtectedFrame c.body.footprint c.entry (stopped c) :=
  framePut c (stageFrame c 4 (loadedFrame c)) .PC _ (by simp [ScratchRegister])

private theorem branchFlag (c : Context) {u : RAMMachine} {trace : List TraceEvent}
    (tail : Fetched c.base (if underused c = 0#64 then c.body.p.entry else stopped c) trace u) :
    Fetched c.base (loaded c.entry c.base (underused c))
      ((relativeAddress c.base 4, none, none) :: trace) u := by
  let s := loaded c.entry c.base (underused c)
  let a := stage c 4 s
  have af := stageFrame c 4 (loadedFrame c)
  have pc : s.regs.get? .PC = some (relativeAddress c.base 4) := read_put _ _ _
  have ac : a.regs.get? .PC = some (relativeAddress c.base 4) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have flag : a.regs.get? .x13 = some (underused c) := by
    dsimp only [a, s, stage, loaded]
    simp only [read_put_other _ _ _ _ (show Register.x13 ≠ .PC by decide),
      read_put_other _ _ _ _ (show Register.x13 ≠ .nextPC by decide), read_put]
  have left : (rX_bits (r 13)).run a = .ok (underused c) a := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ flag]
  have right : (rX_bits (r 0)).run a = .ok 0 a := rfl
  have delta : relativeAddress c.base 4 + sign_extend (m := 64) (12#13) = bodyBase c.base := by
    change (c.base + 4#64) + 12#64 = c.base + 16#64
    simp [BitVec.add_assoc]
  have align : Sail.BitVec.access (bodyBase c.base) 0 = 0#1 := by
    rw [← c.bodyBaseEq]
    simpa [relativeAddress] using c.body.codeAligned 0 (by decide)
  have jump := permit_jump a (relativeAddress c.base 4 + sign_extend (m := 64) (12#13)) (by rwa [delta])
    (zca_of_frame af (originalMisa c))
  rw [delta] at jump
  have effect : (execute_BTYPE 12 (r 0) (r 13) .BEQ).run a =
      .ok (.Retire_Success ()) (if underused c = 0#64 then put a .nextPC (bodyBase c.base) else a) := by
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt]
    by_cases flag : underused c = 0#64 <;>
      simp [flag, run_pure, run_bind, run_read a .PC _ ac, jump, RETIRE_SUCCESS, delta]
  by_cases flag : underused c = 0#64
  · rw [if_pos flag, c.bodyEntryEq] at tail
    exact fetched c s (put a .nextPC (bodyBase c.base)) 4 (bodyBase c.base) (by decide)
      (loadedFrame c) pc (by decide +kernel) (pureEvent c s 4 pc (by decide) (by decide))
      (by simpa only [instructionAt, CCAcked.RISCV64.executeSite, if_pos flag] using effect)
      (read_put _ _ _) tail
  · rw [if_neg flag] at tail
    exact fetched c s a 4 (relativeAddress c.base 8) (by decide)
      (loadedFrame c) pc (by decide +kernel) (pureEvent c s 4 pc (by decide) (by decide))
      (by simpa only [instructionAt, CCAcked.RISCV64.executeSite, if_neg flag] using effect)
      (read_put _ _ _) tail

private def cleared (c : Context) : RAMMachine :=
  put (put (stage c 8 (stopped c)) .x10 0) .PC (relativeAddress c.base 12)

private def returned (c : Context) : RAMMachine :=
  put (put (stage c 12 (cleared c)) .nextPC c.body.p.target) .PC c.body.p.target

private theorem clearStatus (c : Context) {u : RAMMachine} {trace : List TraceEvent}
    (tail : Fetched c.base (cleared c) trace u) :
    Fetched c.base (stopped c) ((relativeAddress c.base 8, none, none) :: trace) u := by
  have pc : (stopped c).regs.get? .PC = some (relativeAddress c.base 8) := read_put _ _ _
  exact fetched c (stopped c) (put (stage c 8 (stopped c)) .x10 0) 8 _ (by decide)
    (stoppedFrame c) pc (by decide +kernel) (pureEvent c _ _ pc (by decide) (by decide))
    rfl ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) tail

private theorem ret (c : Context) :
    Fetched c.base (cleared c) [(relativeAddress c.base 12, none, none)] (returned c) := by
  have cf : ProtectedFrame c.body.footprint c.entry (cleared c) :=
    framePut c (framePut c (stageFrame c 8 (stoppedFrame c)) .x10 _ (by simp [ScratchRegister]))
      .PC _ (by simp [ScratchRegister])
  let a := stage c 12 (cleared c)
  let b := put a .nextPC c.body.p.target
  have af := stageFrame c 12 cf
  have link : a.regs.get? .x1 = some c.body.p.target :=
    ((frame_trans (bodyFrame c) af).1 .x1 (by simp [ScratchRegister])).symm.trans c.body.ra
  have effect := run_link_return a c.body.p.target (relativeAddress c.base 16) link
    (read_put _ _ _) c.body.target (zca_of_frame af (originalMisa c)) (landingDisabled c af)
  have pc : (cleared c).regs.get? .PC = some (relativeAddress c.base 12) := read_put _ _ _
  exact fetched c (cleared c) b 12 c.body.p.target (by decide) cf pc (by decide +kernel)
    (pureEvent c _ _ pc (by decide) (by decide)) effect (read_put _ _ _) (.done _)

private theorem contract : Contract := by
  intro c
  by_cases flag : underused c = 0#64
  · have regular : underused c = 0 := flag
    obtain ⟨t, steps, mem, normal, bound⟩ := CCAcked.RISCV64.quic_cc_acked.equal.callingConvention c.body
    rw [c.bodyBaseEq] at steps
    have atBody : c.body.p.entry.regs.get? .PC = some (bodyBase c.base) :=
      c.body.pc.trans (congrArg some c.bodyBaseEq)
    have tail : Fetched c.base (if underused c = 0#64 then c.body.p.entry else stopped c)
        (CCAcked.RISCV64.expectedTrace c.body) t := by
      rw [if_pos flag]
      exact .body atBody steps
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simpa only [expectedTrace, if_pos flag, List.cons_append, List.nil_append] using
        loadFlag c (branchFlag c tail)
    · simpa only [referenceMemory, if_pos flag] using mem
    · obtain ⟨pc, status, regs⟩ := normal
      refine ⟨pc, ?_, ?_⟩
      · simpa only [transition, if_pos regular] using status
      · intro reg a b f g i j k l m
        exact (regs reg a b f g i j k l m).trans (continuationRegs c reg a b j)
    · simp [expectedTrace, flag]; omega
  · have suppressed : underused c ≠ 0 := flag
    have tail : Fetched c.base (if underused c = 0#64 then c.body.p.entry else stopped c)
        [(relativeAddress c.base 8, none, none), (relativeAddress c.base 12, none, none)] (returned c) := by
      rw [if_neg flag]
      exact clearStatus c (ret c)
    refine ⟨returned c, ?_, ?_, ?_, by simp [expectedTrace, flag]⟩
    · simpa only [expectedTrace, if_neg flag, List.cons_append, List.nil_append] using
        loadFlag c (branchFlag c tail)
    · simp only [referenceMemory, if_neg flag]; rfl
    · refine ⟨read_put _ _ _, ?_, ?_⟩
      · simp only [transition, if_neg suppressed]
        simp only [returned, cleared, stage, read_put_other _ _ _ _ (show Register.x10 ≠ .PC by decide),
          read_put_other _ _ _ _ (show Register.x10 ≠ .nextPC by decide), read_put]
      · intro reg a b f g i j k l m
        simp only [returned, cleared, stopped, stage, loaded,
          read_put_other _ _ _ _ a, read_put_other _ _ _ _ b, read_put_other _ _ _ _ f,
          read_put_other _ _ _ _ j]

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact contract

#print axioms quic_cc_acked.equal

end Quic.CCAckedRFC.RISCV64
