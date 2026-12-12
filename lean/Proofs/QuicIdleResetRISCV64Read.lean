import Expected.QuicIdleResetRISCV64Read
import Proofs.QuicIdleResetRISCV64Entry

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Word)
    (read : (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) (write : (wX_bits rd data).run s = .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits rd (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

theorem readGranted (c : Invocation) (s : RAMMachine) (reg : regidx) (ptr a : Word)
    (imm : BitVec 12) (source : (rX_bits reg).run s = .ok ptr s)
    (aEq : ptr + sign_extend (m := 64) imm = a) (lease : DataRead c s a) :
    (vmem_read reg (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (liveMap c s) a 8)) s := by
  obtain ⟨m,hm,hp⟩ := lease.mstatus
  obtain ⟨mode,hm'⟩ := lease.mode
  have unmasked := lease.unmasked
  have ordinary := lease.ordinary
  have align := lease.aligned
  rw [← aEq] at unmasked ordinary align ⊢
  exact registerWordRead reg source unmasked m mode hm hp lease.user hm' ordinary align

private theorem mappedCongr (a b : LinuxMapping) (loc : Word) (n : Nat)
    (h : ∀ i < n, a.byteAt (address loc i) = b.byteAt (address loc i)) :
    mappedBytes a loc n = mappedBytes b loc n := by
  induction n generalizing loc with
  | zero => rfl
  | succ n ih =>
    have head : a.byteAt loc = b.byteAt loc := by
      simpa only [address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h 0 (by omega)
    have tail : ∀ i < n, a.byteAt (address (loc + 1) i) = b.byteAt (address (loc + 1) i) := by
      intro i hi
      change a.byteAt (address loc 1 + BitVec.ofNat 64 i) = b.byteAt (address loc 1 + BitVec.ofNat 64 i)
      rw [addressAdd]
      exact h (1 + i) (by omega)
    cases n with
    | zero => exact head
    | succ n =>
      change mappedBytes a (loc + 1) (n+1) +++ a.byteAt loc = mappedBytes b (loc + 1) (n+1) +++ b.byteAt loc
      rw [ih _ tail, head]

theorem inputStable (c : Invocation) (s : RAMMachine) (e : Entry c) (frame : Frame c s)
    (a : Word) (input : a ∈ inputsLocations c) :
    mappedBytes (liveMap c s) a 8 = mappedBytes (liveMap c c.initial) a 8 := by
  apply mappedCongr
  intro i hi
  have h := inputUnchanged e frame input i hi
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) h

private def staged (c : Invocation) (s : RAMMachine) (j : Nat) : RAMMachine :=
  put s .nextPC (address c.base (4 * j + 4))

private def doneReg (c : Invocation) (s : RAMMachine) (j : Nat) (reg : Register)
    (v : RegisterType reg) : RAMMachine :=
  put (put (staged c s j) reg v) .PC (address c.base (4 * j + 4))

private theorem dataAt (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (imm : BitVec 12) (src dst : regidx) (rd : Register)
    (value : RegisterType rd) (a ptr : Word)
    (catalog : words[j]? = some (word,.LOAD (imm,src,dst,false,8)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (loc : ptr + sign_extend (m := 64) imm = a)
    (atSrc : (rX_bits src).run s = .ok ptr s)
    (atStaged : (rX_bits src).run (staged c s j) = .ok ptr (staged c s j))
    (grant : DataRead c (staged c s j) a)
    (write : (wX_bits dst (mappedBytes (liveMap c (staged c s j)) a 8)).run (staged c s j) =
      .ok () (put (staged c s j) rd value))
    (notNext : .nextPC ≠ rd) (changed : ¬preserved rd) :
    Fetched s [(address c.base (4 * j),some (a,8),none)] (doneReg c s j rd value) ∧
      Frame c (doneReg c s j rd value) := by
  let z := staged c s j
  let after := put z rd value
  have cpu := e.cpu s frame
  have effect : (execute (.LOAD (imm,src,dst,false,8))).run z = .ok (.Retire_Success ()) after :=
    executeLoad z after src dst imm _ (readGranted c z src ptr a imm atStaged loc grant) write
  have next : after.regs.get? .nextPC = some (address c.base (4 * j + 4)) :=
    (read_put_other _ _ _ _ notNext).trans (read_put _ _ _)
  have info : observe s (.LOAD (imm,src,dst,false,8)) = some (address c.base (4 * j),some (a,8),none) := by
    simp only [observe, pc, bind, Option.bind_some, regAddress, atSrc]
    change some (address c.base (4 * j), some (ptr + imm.signExtend 64,8), none) = _
    exact congrArg (fun addr => some (address c.base (4 * j), some (addr,8), none)) loc
  refine ⟨fetched_word c.mapping s after c.base j _ _ _ catalog pc (codeEven c e j)
    (e.fetch s frame j _ catalog) cpu.1 cpu.2 info effect next, ?_⟩
  exact frameReg (frameReg (frameReg frame .nextPC _ (by simp [preserved, ScratchRegister])) rd value changed)
    .PC _ (by simp [preserved, ScratchRegister])

theorem read_inputs_equal : ReadExpected := by
  intro c e s frame pc conn
  let bump := c.conn + 2047
  let localUs := (inputs c).localUs
  let peerMs := (inputs c).peerMs
  let y := doneReg c s 5 .x13 bump
  let q := doneReg c y 6 .x5 localUs
  let t := doneReg c q 7 .x6 peerMs
  have readConn : (rX_bits (r 10)).run (staged c s 5) = .ok c.conn (staged c s 5) := by
    have hd : (staged c s 5).regs.get? .x10 = some c.conn :=
      (read_put_other _ _ _ _ (by decide)).trans conn
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read (staged c s 5) .x10 c.conn hd
  have step20 : Fetched s [(address c.base 20,none,none)] y := by
    let z := staged c s 5
    let after := put z .x13 bump
    have hw : words[5]? = some (0x7ff50693,.ITYPE (2047,r 10,r 13,.ADDI)) := rfl
    have effect : (execute (.ITYPE (2047,r 10,r 13,.ADDI))).run z = .ok (.Retire_Success ()) after :=
      add_immediate 2047 (r 10) (r 13) c.conn readConn rfl
    have next : after.regs.get? .nextPC = some (address c.base 24) :=
      (read_put_other _ _ _ _ (by decide : .nextPC ≠ Register.x13)).trans (read_put _ _ _)
    have obs : observe s (.ITYPE (2047,r 10,r 13,.ADDI)) = some (address c.base 20,none,none) := by
      simp [observe, pc]
    have cpu := e.cpu s frame
    exact fetched_word c.mapping s after c.base 5 _ _ _ hw pc (codeEven c e 5)
      (e.fetch s frame _ _ hw) cpu.1 cpu.2 obs effect next
  have yframe : Frame c y :=
    frameReg (frameReg (frameReg frame .nextPC _ (by simp [preserved, ScratchRegister])) .x13 _
      (by simp [preserved, ScratchRegister])) .PC _ (by simp [preserved, ScratchRegister])
  have bumpY : y.regs.get? .x13 = some bump := by
    simp (disch := decide) only [y, doneReg, read_put_other, read_put]
  have bumpZ : (staged c y 6).regs.get? .x13 = some bump :=
    (read_put_other _ _ _ _ (by decide)).trans bumpY
  have py : (rX_bits (r 13)).run y = .ok bump y := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read y .x13 bump bumpY
  have pz : (rX_bits (r 13)).run (staged c y 6) = .ok bump (staged c y 6) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read (staged c y 6) .x13 bump bumpZ
  have inputL : c.conn + localOffset ∈ inputsLocations c := by simp [inputsLocations]
  have fz := frameReg yframe .nextPC (address c.base 28) (by simp [preserved, ScratchRegister])
  have grantZ := e.inputRead (staged c y 6) fz _ inputL (inputUnchanged e fz inputL)
  have locL : bump + sign_extend (m := 64) (273 : BitVec 12) = c.conn + localOffset := by
    change (c.conn + 2047) + 273 = c.conn + localOffset
    unfold localOffset
    bv_omega
  have writeL : (wX_bits (r 5) (mappedBytes (liveMap c (staged c y 6)) (c.conn + localOffset) 8)).run
      (staged c y 6) = .ok () (put (staged c y 6) .x5 localUs) := by
    rw [inputStable c (staged c y 6) e fz _ inputL]
    rfl
  obtain ⟨loadL, qframe⟩ := dataAt c e y yframe 6 0x1116b283 273 (r 13) (r 5) .x5 localUs
    (c.conn + localOffset) bump rfl (read_put _ _ _) locL py pz grantZ writeL (by decide)
    (by simp [preserved, ScratchRegister])
  have connQ : q.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [q, y, doneReg, staged, read_put_other, conn]
  have connZ : (staged c q 7).regs.get? .x10 = some c.conn :=
    (read_put_other _ _ _ _ (by decide)).trans connQ
  have pq : (rX_bits (r 10)).run q = .ok c.conn q := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read q .x10 c.conn connQ
  have pz' : (rX_bits (r 10)).run (staged c q 7) = .ok c.conn (staged c q 7) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read (staged c q 7) .x10 c.conn connZ
  have inputP : c.conn + peerOffset ∈ inputsLocations c := by simp [inputsLocations]
  have fz' := frameReg qframe .nextPC (address c.base 32) (by simp [preserved, ScratchRegister])
  have grantZ' := e.inputRead (staged c q 7) fz' _ inputP (inputUnchanged e fz' inputP)
  have writeP : (wX_bits (r 6) (mappedBytes (liveMap c (staged c q 7)) (c.conn + peerOffset) 8)).run
      (staged c q 7) = .ok () (put (staged c q 7) .x6 peerMs) := by
    rw [inputStable c (staged c q 7) e fz' _ inputP]
    rfl
  obtain ⟨loadP, tframe⟩ := dataAt c e q qframe 7 0x7f853303 2040 (r 10) (r 6) .x6 peerMs
    (c.conn + peerOffset) c.conn rfl (read_put _ _ _) rfl pq pz' grantZ' writeP (by decide)
    (by simp [preserved, ScratchRegister])
  have result := join step20 (join loadL loadP)
  refine ⟨t, result, tframe, rfl, read_put _ _ _, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [t, q, doneReg, staged, read_put_other, read_put] <;> rfl
  · simp (disch := decide) only [t, doneReg, read_put_other, read_put] <;> rfl
  · simp (disch := decide) only [t, doneReg, staged, read_put_other, connQ]
  · simp (disch := decide) only [t, q, y, doneReg, staged, read_put_other]

end Quic.IdleReset.RISCV64
