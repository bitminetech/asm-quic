import Proofs.QuicNonceRISCV64Entry

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev r : BitVec 5 → regidx := .Regidx
def lowIV (c : Context) := mappedBytes c.mapping (c.p.keys + 16) 8
def highIV (c : Context) := mappedBytes c.mapping (c.p.keys + 24) 4
def packetNumber (c : Context) := mappedBytes c.mapping c.p.number 8

theorem alignedOffset (a d : Address) (w : Nat) (al : a.toNat % w = 0)
    (off : d.toNat % w = 0) (modulus : 2 ^ 64 % w = 0) :
    (a + d).toNat % w = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero modulus),
    Nat.add_mod, al, off, Nat.zero_add, Nat.zero_mod]

theorem pcSucceed (c : Context) (a w b : Nat) (eq : a + w = b) :
    pcAt c a + BitVec.ofNat 64 w = pcAt c b := by
  rw [pcAt, BitVec.add_assoc, ← BitVec.ofNat_add, eq, pcAt]

theorem executeIVLow (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 0))
    (keys : s.regs.get? .x10 = some c.p.keys) :
    (retireFetched executeSite).run s = .ok true (advance s (pcAt c 2) .x13 (lowIV c)) := by
  let u := staging c s 0 2
  have stage := stageFrame c frame 0 2
  obtain ⟨ordinary, address⟩ := inputReadFacts c stage (c.p.keys + 16) 8 (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨status, mode, hs, mprv, user, hm⟩ := dataControl c stage
  have known : u.regs.get? .x10 = some c.p.keys := by simpa [u, staging, read_put_other] using keys
  have read := registerWordRead (r 10) (read10 u _ known) address status mode hs mprv user hm ordinary
    (alignedOffset _ 16 8 c.keysAligned (by decide) (by decide))
  have effect := effect_loadIVLow u (lowIV c) read
  have next : (put u .x13 (lowIV c)).regs.get? .nextPC = some (pcAt c 2) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 0 2 2 rfl]
  have step := retireCompressed c 0 (by decide) 0x6914 _ _ rfl rfl frame pc
    (decode_loadIVLow s (compressedEnabled c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 0 2 2 rfl] using step

theorem executeIVHigh (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 2))
    (input : s.regs.get? .x10 = some c.p.keys) :
    (retireFetched executeSite).run s = .ok true (advance s (pcAt c 6) .x14 ((highIV c).zeroExtend 64)) := by
  let u := staging c s 2 4
  have stage := stageFrame c frame 2 4
  obtain ⟨ordinary, address⟩ := inputReadFacts c stage (c.p.keys + 24) 4 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨status, mode, hs, mprv, user, hm⟩ := dataControl c stage
  have known : u.regs.get? .x10 = some c.p.keys := by simpa [u, staging, read_put_other] using input
  have read := registerWidth4Read (r 10) (read10 u _ known) address status mode hs mprv user hm ordinary (alignedOffset _ 24 4 (by have h := c.keysAligned; omega) (by decide) (by decide))
  have effect := effect_loadIVHigh u (highIV c) read
  have next : (put u .x14 ((highIV c).zeroExtend 64)).regs.get? .nextPC = some (pcAt c 6) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 2 4 6 rfl]
  have step := retireBase c 2 (by decide) 0x01856703 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_loadIVHigh s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 2 4 6 rfl] using step

theorem executeNumber (c : Context) {s : RAMMachine} (frame : footprint c s)
    (pc : s.regs.get? .PC = some (pcAt c 6))
    (input : s.regs.get? .x11 = some c.p.number) :
    (retireFetched executeSite).run s = .ok true (advance s (pcAt c 10) .x5 (packetNumber c)) := by
  let u := staging c s 6 4
  have stage := stageFrame c frame 6 4
  obtain ⟨ordinary, address⟩ := inputReadFacts c stage (c.p.number + 0) 8 (Or.inr (Or.inr ⟨BitVec.add_zero _,rfl⟩))
  obtain ⟨status, mode, hs, mprv, user, hm⟩ := dataControl c stage
  have known : u.regs.get? .x11 = some c.p.number := by simpa [u, staging, read_put_other] using input
  have read := registerWordRead (r 11) (read11 u _ known) address status mode hs mprv user hm ordinary (alignedOffset _ 0 8 c.numberAligned (by decide) (by decide))
  have arg : c.p.number + (0 : Address) = c.p.number := BitVec.add_zero _
  change (vmem_read (r 11) 0 8 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes c.mapping (c.p.number + (0 : Address)) 8)) u at read
  rw [arg] at read
  have effect := effect_loadNumber u (packetNumber c) read
  have next : (put u .x5 (packetNumber c)).regs.get? .nextPC = some (pcAt c 10) := by
    simp [u, staging, read_put_other, read_put, pcSucceed c 6 4 10 rfl]
  have step := retireBase c 6 (by decide) 0x0005b283 _ _ (by simp [highHalf, halfword, bytes]) rfl frame pc
    (decode_loadNumber s (noLanding c frame)) effect next
  simpa only [advance, u, staging, pcSucceed c 6 4 10 rfl] using step

end Quic.Nonce.RISCV64
