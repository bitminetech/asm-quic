import Proofs.QuicNonceRISCV64Store

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev r : BitVec 5 → regidx := .Regidx
def outputAt (c : Context) (d : Nat) := c.p.output + BitVec.ofNat 64 d
def physicalAt (c : Context) (d : Nat) := c.p.physical + BitVec.ofNat 64 d
def currentByte (c : Context) (s : RAMMachine) (d : Nat) :=
  s.mem[(physicalAt c d).toNat]?.getD 0

theorem retire_readByte (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 30))
    (d : Nat) (lower : 4 ≤ d) (upper : d < 12)
    (pointer : s.regs.get? .x15 = some (outputAt c d)) :
    (retireFetched executeSite).run s = .ok true
      (advance s (pcAt c 34) .x16 ((currentByte c s d).zeroExtend 64)) := by
  let u := staging c s 30 4
  have stage := stageFrame c frame 30 4
  obtain ⟨ordinary, address⟩ := c.readByte u d lower upper stage
  obtain ⟨status, mode, hs, mprv, user, hm⟩ := dataControl c stage
  have known : u.regs.get? .x15 = some (outputAt c d) := by
    simpa [u, staging, read_put_other] using pointer
  have addrZero : outputAt c d + (0 : Address) = outputAt c d := BitVec.add_zero _
  let view := outputByteView u (outputAt c d) (physicalAt c d)
  have proper : OrdinaryRead view u (outputAt c d + (0 : Address)) 1 (.Load .Data) := by
    rw [addrZero]
    exact ordinary
  have transformed : (transform_effective_address (.Virtaddr (outputAt c d + (0 : Address))) (.Load .Data)).run u =
      .ok (.Virtaddr (outputAt c d + (0 : Address))) u := by
    rw [addrZero]
    exact address
  have ram := registerWidth1Read (mapping := view) (off := (0 : Address)) (r 15)
    (read15 u _ known) transformed status mode hs mprv user hm proper (Nat.mod_one _)
  have value : mappedBytes (outputByteView u (outputAt c d) (physicalAt c d))
      (outputAt c d) 1 = currentByte c s d := by
    simp [mappedBytes, outputByteView, currentByte, u, staging, register_update_preserves_ram]
  have effect := effect_readByte u (currentByte c s d) (by
    change (vmem_read (r 15) 0 1 (.Load .Data) false false false).run u =
      .ok (.Ok (currentByte c s d)) u
    change (vmem_read (r 15) 0 1 (.Load .Data) false false false).run u =
      .ok (.Ok (mappedBytes view (outputAt c d + (0 : Address)) 1)) u at ram
    rw [addrZero, show mappedBytes view (outputAt c d) 1 = currentByte c s d from value] at ram
    exact ram)
  have next : (put u .x16 ((currentByte c s d).zeroExtend 64)).regs.get? .nextPC =
      some (pcAt c 34) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 30 4 34 rfl]
  have step := retireBase c 30 (by decide) 0x0007c803 _ _
    (by simp [highHalf, halfword, bytes]) rfl frame pc (decode_readByte s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 30 4 34 rfl] using step

theorem retire_writeByte (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 42))
    (d : Nat) (lower : 4 ≤ d) (upper : d < 12)
    (pointer : s.regs.get? .x15 = some (outputAt c d))
    (v : Address) (data : s.regs.get? .x16 = some v) :
    (retireFetched executeSite).run s =
      .ok true (afterWrite (patchRAM s (physicalAt c d) (v.setWidth 8)) (pcAt c 46)) := by
  let u := staging c s 42 4
  have stage := stageFrame c frame 42 4
  have ram := c.platform.transportWrite _ _ _ _ stage.1 stage.2 (c.initialByte d lower upper)
  have known : u.regs.get? .x15 = some (outputAt c d) := by
    simpa [u, staging, read_put_other] using pointer
  have addrZero : outputAt c d + (0 : Address) = outputAt c d := BitVec.add_zero _
  have proper : OrdinaryByteWrite u (outputAt c d + (0 : Address)) (physicalAt c d) := by
    rw [addrZero]
    exact ram
  have write := registerByteWrite (off := (0 : Address)) (r 15) (read15 u _ known)
    proper (v.setWidth 8)
  have payload := read16 u v (by simpa [u, staging, read_put_other] using data)
  have effect := effect_writeByte u _ v payload write
  have next : (patchRAM u (physicalAt c d) (v.setWidth 8)).regs.get? .nextPC =
      some (pcAt c 46) := by
    change u.regs.get? .nextPC = _
    simp [u, staging, read_put, pcSucceed c 42 4 46 rfl]
  have step := retireBase c 42 (by decide) 0x01078023 _ _
    (by simp [highHalf, halfword, bytes]) rfl frame pc (decode_writeByte s (noLanding c frame)) effect next
  simpa only [afterWrite, u, staging, pcSucceed c 42 4 46 rfl] using step

private theorem put_put (s : RAMMachine) (r : Register) (a b : RegisterType r) :
    put (put s r a) r b = put s r b := by
  have h : (s.regs.insert r a).insert r b = s.regs.insert r b := by
    apply Std.ExtDHashMap.ext_get?
    intro k
    by_cases eq : k = r
    · subst k
      simp
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm eq]
  unfold put
  simp only [h]

theorem retire_branch (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 50)) (v : Address)
    (data : s.regs.get? .x14 = some v) :
    let next := if v.toInt ≥ 0 then pcAt c 24 else pcAt c 54
    (retireFetched executeSite).run s = .ok true (afterWrite s next) := by
  let u := staging c s 50 4
  have stage := stageFrame c frame 50 4
  have known : u.regs.get? .PC = some (pcAt c 50) := by
    simpa [u, staging, read_put_other] using pc
  have target : pcAt c 50 - 26 = pcAt c 24 := by
    rw [pcAt, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have proper : Sail.BitVec.access (pcAt c 50 - 26) 0 = 0#1 := by
    rw [target]
    exact c.codeAligned 24 (by decide)
  have src := read14 u v (by simpa [u, staging, read_put_other] using data)
  have effect := effect_branch u (pcAt c 50) v src known proper (compressedEnabled c stage)
  have advancePC := pcSucceed c 50 4 54 rfl
  have decoded := decode_loopBranch s (noLanding c frame)
  have image : BitVec.append (highHalf c.mapping c.p.pc 50) (halfword 50) = 0xfe0753e3 := by
    simp [highHalf, halfword, bytes]
  by_cases sign : v.toInt ≥ 0
  · simp only [sign, if_true, target] at effect
    have step := retireBase c 50 (by decide) _ _ _ image rfl frame pc decoded effect (read_put _ _ _)
    simpa [sign, afterWrite, u, staging, put_put] using step
  · simp only [sign, if_false] at effect
    have next : u.regs.get? .nextPC = some (pcAt c 54) := by simp [u, staging, read_put, advancePC]
    have step := retireBase c 50 (by decide) _ _ _ image rfl frame pc decoded effect next
    simpa [sign, afterWrite, u, staging, advancePC] using step

theorem retire_return (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 56)) :
    (retireFetched executeSite).run s = .ok true (afterWrite s c.p.target) := by
  let u := staging c s 56 2
  have stage := stageFrame c frame 56 2
  have link : u.regs.get? .x1 = some c.p.target := by
    rw [← stage.1 .x1 (by simp [ScratchRegister]), c.linkReg]
  have effect := run_link_return u c.p.target _ link (read_put _ _ _) c.targetAligned
    (compressedEnabled c stage) (noLanding c stage)
  have step := retireCompressed c 56 (by decide) 0x8082 _ _ rfl rfl frame pc
    (decode_return s (compressedEnabled c frame)) effect (read_put _ _ _)
  simpa [afterWrite, u, staging, put_put] using step

end Quic.Nonce.RISCV64
