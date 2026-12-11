import Expected.QuicOnAckRVCallerExecution
import Proofs.QuicOnAckRVCaller
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.OnAck.RISCV64.Caller

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (wordRegs wordMem add_immediate jump_link run_store_word)

set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem doLoad (s : RAMMachine) (word : Address)
    (read : (vmem_read (r 26) 88 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 88 (r 26) (r 5) false 8).run s = .ok (.Retire_Success ()) (put s .x5 word) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false word = word from BitVec.signExtend_eq word]
  rfl

private theorem gap_width (a : Arguments) (i k : Nat) (step : gaps (i + 1) = gaps i + k) :
    bodyPC a i + BitVec.ofNat 64 k = bodyPC a (i + 1) := by
  rw [bodyPC, bodyPC, step, BitVec.ofNat_add, BitVec.add_assoc]

private theorem fetchedAt (mapping : LinuxMapping) (a : Arguments) (link : Link) (s : RAMMachine)
    (grants : CallerGrants mapping a link s) (i : Fin 10)
    (entry : (machineAt a s i.val).regs.get? .PC = some (bodyPC a i.val)) :
    (fetch ()).run (machineAt a s i.val) =
      .ok (if isRVC (loadedHalves link i.val).1 then .F_RVC (loadedHalves link i.val).1
        else .F_Base ((loadedHalves link i.val).2 ++ (loadedHalves link i.val).1)) (machineAt a s i.val) :=
  fetch_from_mapping (bodyPC a i.val) (loadedHalves link i.val).1 (loadedHalves link i.val).2
    entry (grants.pcAligned i) (grants.compressed i)
    (initialFetchGranules_to_fetchGranules (grants.image i))

private theorem atEntry (a : Arguments) (s : RAMMachine) (i : Nat) (positive : 0 < i) (within : i < 10) :
    (machineAt a s i).regs.get? .PC = some (bodyPC a i) := by
  cases i with
  | zero => omega
  | succ i =>
    have same : i ≠ 9 := by omega
    simpa only [machineAt, read_put, if_neg same]

private theorem nextField (a : Arguments) (s : RAMMachine) (i : Nat) (hi : i < 9) :
    (writePayload a i (stage a s i)).regs.get? .nextPC = some (bodyPC a (i + 1)) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [writePayload, stage, wordRegs, read_put_other, read_put]

private theorem regRead0 (s : RAMMachine) (value : Address) (read : s.regs.get? .x2 = some value) :
    (rX_bits (r 2)).run s = .ok value s := by
  simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x2 value read

theorem fetched_caller : CallerExecutionExpected := by
  intro mapping a link s grants
  have pc0 : (machineAt a s 0).regs.get? .PC = some (bodyPC a 0) := by
    simpa [machineAt, bodyPC, gaps] using grants.entry
  let ins0 : instruction := .C_ADDI4SPN (.Cregidx 3, 48)
  let raw0 : BitVec 16 := 0x018c
  have got0 := fetchedAt mapping a link s grants ⟨0, by decide⟩ pc0
  have fetch0 : (fetch ()).run (machineAt a s 0) = .ok (.F_RVC raw0) (machineAt a s 0) := by
    cases link <;> exact got0
  have decode0 : (encdec_compressed_backwards raw0).run (machineAt a s 0) = .ok ins0 (machineAt a s 0) := by
    have check := (caller_decode link (machineAt a s 0)
      (grants.compressed ⟨0, by decide⟩) (grants.landing ⟨0, by decide⟩)).1
    exact Option.some.inj (congrArg (fun xs => xs[0]?) check)
  have reg0_2 : (stage a s 0).regs.get? .x2 = some (a.stack) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.stack
  have read0_2 : (rX_bits (r 2)).run (stage a s 0) = .ok (a.stack) (stage a s 0) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 0) .x2 (a.stack) reg0_2
  have action0 : (executeCaller ins0).run (stage a s 0) =
      .ok (.Retire_Success ()) (writePayload a 0 (stage a s 0)) := by
    change (execute_ITYPE 192 (r 2) (r 11) .ADDI).run (stage a s 0) = _
    exact add_immediate 192 _ _ a.stack read0_2 rfl
  have step0 : (retireFetched executeCaller).run (machineAt a s 0) = .ok true (machineAt a s 1) := by
    refine retire_compressed executeCaller raw0 ins0 (bodyPC a 0) (bodyPC a 1)
      pc0 fetch0 decode0 ?_ (nextField a s 0 (by decide))
    rw [gap_width a 0 2 (by decide)]
    exact action0
  let ins1 : instruction := .RTYPE (r 25, r 9, r 5, .SUB)
  let raw1 : BitVec 32 := 0x419482b3
  have pc1 := atEntry a s 1 (by decide) (by decide)
  have got1 := fetchedAt mapping a link s grants ⟨1, by decide⟩ pc1
  have fetch1 : (fetch ()).run (machineAt a s 1) = .ok (.F_Base raw1) (machineAt a s 1) := by
    cases link <;> exact got1
  have decode1 : (encdec_backwards raw1).run (machineAt a s 1) = .ok ins1 (machineAt a s 1) := by
    have check := (caller_decode link (machineAt a s 1)
      (grants.compressed ⟨1, by decide⟩) (grants.landing ⟨1, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[0]?) check)
  have reg1_9 : (stage a s 1).regs.get? .x9 = some (a.connection) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.connection
  have read1_9 : (rX_bits (r 9)).run (stage a s 1) = .ok (a.connection) (stage a s 1) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 1) .x9 (a.connection) reg1_9
  have reg1_25 : (stage a s 1).regs.get? .x25 = some (a.state) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.state
  have read1_25 : (rX_bits (r 25)).run (stage a s 1) = .ok (a.state) (stage a s 1) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 1) .x25 (a.state) reg1_25
  have action1 : (executeCaller ins1).run (stage a s 1) =
      .ok (.Retire_Success ()) (writePayload a 1 (stage a s 1)) := by
    change (execute_RTYPE (r 25) (r 9) (r 5) .SUB).run (stage a s 1) = _
    simp only [execute_RTYPE, run_bind, read1_9, read1_25]
    rfl
  have step1 : (retireFetched executeCaller).run (machineAt a s 1) = .ok true (machineAt a s 2) := by
    refine retire_base executeCaller raw1 ins1 (bodyPC a 1) (bodyPC a 2)
      pc1 fetch1 decode1 ?_ (nextField a s 1 (by decide))
    rw [gap_width a 1 4 (by decide)]
    exact action1
  let ins2 : instruction := .STORE (0, r 5, r 11, 8)
  let raw2 : BitVec 32 := 0x0055b023
  have pc2 := atEntry a s 2 (by decide) (by decide)
  have got2 := fetchedAt mapping a link s grants ⟨2, by decide⟩ pc2
  have fetch2 : (fetch ()).run (machineAt a s 2) = .ok (.F_Base raw2) (machineAt a s 2) := by
    cases link <;> exact got2
  have decode2 : (encdec_backwards raw2).run (machineAt a s 2) = .ok ins2 (machineAt a s 2) := by
    have check := (caller_decode link (machineAt a s 2)
      (grants.compressed ⟨2, by decide⟩) (grants.landing ⟨2, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[1]?) check)
  have reg2_5 : (stage a s 2).regs.get? .x5 = some (a.connection - a.state) := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read2_5 : (rX_bits (r 5)).run (stage a s 2) = .ok (a.connection - a.state) (stage a s 2) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 2) .x5 (a.connection - a.state) reg2_5
  have reg2_11 : (stage a s 2).regs.get? .x11 = some a.request := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read2_11 : (rX_bits (r 11)).run (stage a s 2) = .ok a.request (stage a s 2) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 2) .x11 a.request reg2_11
  have action2 : (executeCaller ins2).run (stage a s 2) =
      .ok (.Retire_Success ()) (writePayload a 2 (stage a s 2)) := by
    change (execute_STORE 0 (r 5) (r 11) 8).run (stage a s 2) = _
    exact run_store_word (r 5) 0 grants.write0 (by simpa using grants.writeAligned ⟨0, by decide⟩)
      (r 11) read2_11 (by change a.request + 0#64 = a.request; exact BitVec.add_zero _) read2_5
  have step2 : (retireFetched executeCaller).run (machineAt a s 2) = .ok true (machineAt a s 3) := by
    refine retire_base executeCaller raw2 ins2 (bodyPC a 2) (bodyPC a 3)
      pc2 fetch2 decode2 ?_ (nextField a s 2 (by decide))
    rw [gap_width a 2 4 (by decide)]
    exact action2
  let ins3 : instruction := .STORE (8, r 20, r 11, 8)
  let raw3 : BitVec 32 := 0x0145b423
  have pc3 := atEntry a s 3 (by decide) (by decide)
  have got3 := fetchedAt mapping a link s grants ⟨3, by decide⟩ pc3
  have fetch3 : (fetch ()).run (machineAt a s 3) = .ok (.F_Base raw3) (machineAt a s 3) := by
    cases link <;> exact got3
  have decode3 : (encdec_backwards raw3).run (machineAt a s 3) = .ok ins3 (machineAt a s 3) := by
    have check := (caller_decode link (machineAt a s 3)
      (grants.compressed ⟨3, by decide⟩) (grants.landing ⟨3, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[2]?) check)
  have reg3_20 : (stage a s 3).regs.get? .x20 = some (a.space) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.space
  have read3_20 : (rX_bits (r 20)).run (stage a s 3) = .ok (a.space) (stage a s 3) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 3) .x20 (a.space) reg3_20
  have reg3_11 : (stage a s 3).regs.get? .x11 = some a.request := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read3_11 : (rX_bits (r 11)).run (stage a s 3) = .ok a.request (stage a s 3) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 3) .x11 a.request reg3_11
  have action3 : (executeCaller ins3).run (stage a s 3) =
      .ok (.Retire_Success ()) (writePayload a 3 (stage a s 3)) := by
    change (execute_STORE 8 (r 20) (r 11) 8).run (stage a s 3) = _
    exact run_store_word (r 20) 8 grants.write1 (by simpa using grants.writeAligned ⟨1, by decide⟩)
      (r 11) read3_11 rfl read3_20
  have step3 : (retireFetched executeCaller).run (machineAt a s 3) = .ok true (machineAt a s 4) := by
    refine retire_base executeCaller raw3 ins3 (bodyPC a 3) (bodyPC a 4)
      pc3 fetch3 decode3 ?_ (nextField a s 3 (by decide))
    rw [gap_width a 3 4 (by decide)]
    exact action3
  let ins4 : instruction := .STORE (16, r 24, r 11, 8)
  let raw4 : BitVec 32 := 0x0185b823
  have pc4 := atEntry a s 4 (by decide) (by decide)
  have got4 := fetchedAt mapping a link s grants ⟨4, by decide⟩ pc4
  have fetch4 : (fetch ()).run (machineAt a s 4) = .ok (.F_Base raw4) (machineAt a s 4) := by
    cases link <;> exact got4
  have decode4 : (encdec_backwards raw4).run (machineAt a s 4) = .ok ins4 (machineAt a s 4) := by
    have check := (caller_decode link (machineAt a s 4)
      (grants.compressed ⟨4, by decide⟩) (grants.landing ⟨4, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[3]?) check)
  have reg4_24 : (stage a s 4).regs.get? .x24 = some (a.count) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.count
  have read4_24 : (rX_bits (r 24)).run (stage a s 4) = .ok (a.count) (stage a s 4) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 4) .x24 (a.count) reg4_24
  have reg4_11 : (stage a s 4).regs.get? .x11 = some a.request := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read4_11 : (rX_bits (r 11)).run (stage a s 4) = .ok a.request (stage a s 4) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 4) .x11 a.request reg4_11
  have action4 : (executeCaller ins4).run (stage a s 4) =
      .ok (.Retire_Success ()) (writePayload a 4 (stage a s 4)) := by
    change (execute_STORE 16 (r 24) (r 11) 8).run (stage a s 4) = _
    exact run_store_word (r 24) 16 grants.write2 (by simpa using grants.writeAligned ⟨2, by decide⟩)
      (r 11) read4_11 rfl read4_24
  have step4 : (retireFetched executeCaller).run (machineAt a s 4) = .ok true (machineAt a s 5) := by
    refine retire_base executeCaller raw4 ins4 (bodyPC a 4) (bodyPC a 5)
      pc4 fetch4 decode4 ?_ (nextField a s 4 (by decide))
    rw [gap_width a 4 4 (by decide)]
    exact action4
  let ins5 : instruction := .LOAD (88, r 26, r 5, false, 8)
  let raw5 : BitVec 32 := 0x058d3283
  have pc5 := atEntry a s 5 (by decide) (by decide)
  have got5 := fetchedAt mapping a link s grants ⟨5, by decide⟩ pc5
  have fetch5 : (fetch ()).run (machineAt a s 5) = .ok (.F_Base raw5) (machineAt a s 5) := by
    cases link <;> exact got5
  have decode5 : (encdec_backwards raw5).run (machineAt a s 5) = .ok ins5 (machineAt a s 5) := by
    have check := (caller_decode link (machineAt a s 5)
      (grants.compressed ⟨5, by decide⟩) (grants.landing ⟨5, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[4]?) check)
  have reg5_26 : (stage a s 5).regs.get? .x26 = some (a.clockNode) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.clockNode
  have read5_26 : (rX_bits (r 26)).run (stage a s 5) = .ok (a.clockNode) (stage a s 5) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 5) .x26 (a.clockNode) reg5_26
  have action5 : (executeCaller ins5).run (stage a s 5) =
      .ok (.Retire_Success ()) (writePayload a 5 (stage a s 5)) := by
    obtain ⟨status, bits, mprv⟩ := grants.delayRead.status
    obtain ⟨mode, translation⟩ := grants.delayRead.mode
    have load := registerWordRead (r 26) read5_26 grants.delayRead.unm status mode bits mprv
      grants.delayRead.user translation grants.delayRead.ram grants.delayRead.aligned
    rw [grants.delayValue] at load
    exact doLoad _ _ load
  have step5 : (retireFetched executeCaller).run (machineAt a s 5) = .ok true (machineAt a s 6) := by
    refine retire_base executeCaller raw5 ins5 (bodyPC a 5) (bodyPC a 6)
      pc5 fetch5 decode5 ?_ (nextField a s 5 (by decide))
    rw [gap_width a 5 4 (by decide)]
    exact action5
  let ins6 : instruction := .STORE (24, r 5, r 11, 8)
  let raw6 : BitVec 32 := 0x0055bc23
  have pc6 := atEntry a s 6 (by decide) (by decide)
  have got6 := fetchedAt mapping a link s grants ⟨6, by decide⟩ pc6
  have fetch6 : (fetch ()).run (machineAt a s 6) = .ok (.F_Base raw6) (machineAt a s 6) := by
    cases link <;> exact got6
  have decode6 : (encdec_backwards raw6).run (machineAt a s 6) = .ok ins6 (machineAt a s 6) := by
    have check := (caller_decode link (machineAt a s 6)
      (grants.compressed ⟨6, by decide⟩) (grants.landing ⟨6, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[5]?) check)
  have reg6_5 : (stage a s 6).regs.get? .x5 = some (a.delay) := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read6_5 : (rX_bits (r 5)).run (stage a s 6) = .ok (a.delay) (stage a s 6) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 6) .x5 (a.delay) reg6_5
  have reg6_11 : (stage a s 6).regs.get? .x11 = some a.request := by
    simp (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other]
  have read6_11 : (rX_bits (r 11)).run (stage a s 6) = .ok a.request (stage a s 6) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 6) .x11 a.request reg6_11
  have action6 : (executeCaller ins6).run (stage a s 6) =
      .ok (.Retire_Success ()) (writePayload a 6 (stage a s 6)) := by
    change (execute_STORE 24 (r 5) (r 11) 8).run (stage a s 6) = _
    exact run_store_word (r 5) 24 grants.write3 (by simpa using grants.writeAligned ⟨3, by decide⟩)
      (r 11) read6_11 rfl read6_5
  have step6 : (retireFetched executeCaller).run (machineAt a s 6) = .ok true (machineAt a s 7) := by
    refine retire_base executeCaller raw6 ins6 (bodyPC a 6) (bodyPC a 7)
      pc6 fetch6 decode6 ?_ (nextField a s 6 (by decide))
    rw [gap_width a 6 4 (by decide)]
    exact action6
  let ins7 : instruction := .C_MV (r 10, r 25)
  let raw7 : BitVec 16 := 0x8566
  have pc7 := atEntry a s 7 (by decide) (by decide)
  have got7 := fetchedAt mapping a link s grants ⟨7, by decide⟩ pc7
  have fetch7 : (fetch ()).run (machineAt a s 7) = .ok (.F_RVC raw7) (machineAt a s 7) := by
    cases link <;> exact got7
  have decode7 : (encdec_compressed_backwards raw7).run (machineAt a s 7) = .ok ins7 (machineAt a s 7) := by
    have check := (caller_decode link (machineAt a s 7)
      (grants.compressed ⟨7, by decide⟩) (grants.landing ⟨7, by decide⟩)).1
    exact Option.some.inj (congrArg (fun xs => xs[1]?) check)
  have reg7_25 : (stage a s 7).regs.get? .x25 = some (a.state) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.state
  have read7_25 : (rX_bits (r 25)).run (stage a s 7) = .ok (a.state) (stage a s 7) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 7) .x25 (a.state) reg7_25
  have action7 : (executeCaller ins7).run (stage a s 7) =
      .ok (.Retire_Success ()) (writePayload a 7 (stage a s 7)) := by
    have zero : (rX_bits (r 0)).run (stage a s 7) = .ok 0#64 (stage a s 7) := rfl
    change (execute_RTYPE (r 25) (r 0) (r 10) .ADD).run (stage a s 7) = _
    simp only [execute_RTYPE, run_bind, read7_25, zero]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put (stage a s 7) .x10 (0#64 + a.state)) = _
    simp only [BitVec.zero_add, writePayload]
  have step7 : (retireFetched executeCaller).run (machineAt a s 7) = .ok true (machineAt a s 8) := by
    refine retire_compressed executeCaller raw7 ins7 (bodyPC a 7) (bodyPC a 8)
      pc7 fetch7 decode7 ?_ (nextField a s 7 (by decide))
    rw [gap_width a 7 2 (by decide)]
    exact action7
  let ins8 : instruction := .C_MV (r 12, r 21)
  let raw8 : BitVec 16 := 0x8656
  have pc8 := atEntry a s 8 (by decide) (by decide)
  have got8 := fetchedAt mapping a link s grants ⟨8, by decide⟩ pc8
  have fetch8 : (fetch ()).run (machineAt a s 8) = .ok (.F_RVC raw8) (machineAt a s 8) := by
    cases link <;> exact got8
  have decode8 : (encdec_compressed_backwards raw8).run (machineAt a s 8) = .ok ins8 (machineAt a s 8) := by
    have check := (caller_decode link (machineAt a s 8)
      (grants.compressed ⟨8, by decide⟩) (grants.landing ⟨8, by decide⟩)).1
    exact Option.some.inj (congrArg (fun xs => xs[2]?) check)
  have reg8_21 : (stage a s 8).regs.get? .x21 = some (a.ranges) := by
    simpa (disch := decide) only [stage, machineAt, writePayload, wordRegs, read_put, read_put_other] using grants.ranges
  have read8_21 : (rX_bits (r 21)).run (stage a s 8) = .ok (a.ranges) (stage a s 8) := by
    simpa [rX_bits, rX, r, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stage a s 8) .x21 (a.ranges) reg8_21
  have action8 : (executeCaller ins8).run (stage a s 8) =
      .ok (.Retire_Success ()) (writePayload a 8 (stage a s 8)) := by
    have zero : (rX_bits (r 0)).run (stage a s 8) = .ok 0#64 (stage a s 8) := rfl
    change (execute_RTYPE (r 21) (r 0) (r 12) .ADD).run (stage a s 8) = _
    simp only [execute_RTYPE, run_bind, read8_21, zero]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put (stage a s 8) .x12 (0#64 + a.ranges)) = _
    simp only [BitVec.zero_add, writePayload]
  have step8 : (retireFetched executeCaller).run (machineAt a s 8) = .ok true (machineAt a s 9) := by
    refine retire_compressed executeCaller raw8 ins8 (bodyPC a 8) (bodyPC a 9)
      pc8 fetch8 decode8 ?_ (nextField a s 8 (by decide))
    rw [gap_width a 8 2 (by decide)]
    exact action8
  let ins9 : instruction := .JAL (link.displacement, r 1)
  let raw9 : BitVec 32 := link.callWord
  have pc9 := atEntry a s 9 (by decide) (by decide)
  have got9 := fetchedAt mapping a link s grants ⟨9, by decide⟩ pc9
  have fetch9 : (fetch ()).run (machineAt a s 9) = .ok (.F_Base raw9) (machineAt a s 9) := by
    cases link <;> exact got9
  have decode9 : (encdec_backwards raw9).run (machineAt a s 9) = .ok ins9 (machineAt a s 9) := by
    have check := (caller_decode link (machineAt a s 9)
      (grants.compressed ⟨9, by decide⟩) (grants.landing ⟨9, by decide⟩)).2
    exact Option.some.inj (congrArg (fun xs => xs[6]?) check)
  have action9 : (executeCaller ins9).run (stage a s 9) =
      .ok (.Retire_Success ()) (writePayload a 9 (stage a s 9)) := by
    change (execute_JAL link.displacement (r 1)).run (stage a s 9) = _
    have pc : (stage a s 9).regs.get? .PC = some (bodyPC a 9) :=
      (read_put_other _ _ _ _ (by decide)).trans pc9
    have fall : (stage a s 9).regs.get? .nextPC = some (bodyPC a 10) := read_put _ _ _
    have run := jump_link link.displacement (bodyPC a 9) (bodyPC a 10) pc fall
      (by rw [grants.placed]; exact grants.targetAligned) grants.jumpCompressed
    rwa [grants.placed] at run
  have step9 : (retireFetched executeCaller).run (machineAt a s 9) = .ok true (machineAt a s 10) := by
    refine retire_base executeCaller raw9 ins9 (bodyPC a 9) a.target
      pc9 fetch9 decode9 ?_ (by simp (disch := decide) only [writePayload, read_put_other, read_put])
    rw [gap_width a 9 4 (by decide)]
    exact action9
  refine ⟨machineAt a s 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (.next pc0 step0 (.next pc1 step1 (.next pc2 step2 (.next pc3 step3 (.next pc4 step4 (.next pc5 step5 (.next pc6 step6 (.next pc7 step7 (.next pc8 step8 (.next pc9 step9 .done))))))))))
  · simp only [machineAt, read_put, if_pos rfl, if_true]
  · simp (disch := decide) only [machineAt, writePayload, read_put_other, read_put]
  · simpa (disch := decide) only [machineAt, writePayload, wordRegs, read_put_other] using grants.stack
  · simp (disch := decide) only [machineAt, writePayload, wordRegs, read_put_other, read_put]
  · simp (disch := decide) only [machineAt, writePayload, wordRegs, read_put_other, read_put]
  · simp (disch := decide) only [machineAt, writePayload, wordRegs, read_put_other, read_put]
  · unfold machineAt writePayload
    simp only [put]
    repeat' (apply wordMem <;> first | rfl | skip)

end Quic.OnAck.RISCV64.Caller
