import Proofs.QuicCryptoUnackedARM64Steps

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

@[simp] theorem pc_advanceTo (base : Address) (i : Nat) (s : Machine) :
    (advanceTo base i s).pc = site base i := rfl

@[simp] theorem pc_flags (base : Address) (i : Nat) (s : Machine) (p : PState) :
    (flags base i s p).pc = site base i := rfl

@[simp] theorem mem_advanceTo (base : Address) (i : Nat) (s : Machine) :
    (advanceTo base i s).mem = s.mem := rfl

@[simp] theorem mem_flags (base : Address) (i : Nat) (s : Machine) (p : PState) :
    (flags base i s p).mem = s.mem := rfl

theorem preserved_refl (s : Machine) : preserved s s := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases s
  rfl

theorem preserved_trans {s t u : Machine} (h : preserved s t) (j : preserved t u) : preserved s u := by
  refine ⟨fun i hi => (j.1 i hi).trans (h.1 i hi), ?_⟩
  have h' := congrArg (fun m : Machine => {m with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc}) j.2
  exact h'.trans h.2

theorem preserved_put (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (v : Word)
    (small : r.toNat ≤ 12) : preserved s (put base i s r v) := by
  refine ⟨?_, rfl⟩
  intro n large
  have different : n ≠ r := by
    intro e
    cases e
    omega
  have valid : r ≠ 31#5 := by intro eq; rw [eq] at small; revert small; decide
  simp [put, advanceTo, State.setPC, State.writeReg64, RegFile.read, RegFile.write, different, valid]

theorem preserved_advanceTo (base : Address) (i : Nat) (s : Machine) :
    preserved s (advanceTo base i s) := ⟨fun _ _ => rfl, rfl⟩

theorem preserved_flags (base : Address) (i : Nat) (s : Machine) (p : PState) :
    preserved s (flags base i s p) := ⟨fun _ _ => rfl, rfl⟩

theorem readyEntry {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) : Ready l.actualEntry (returnPC l) s.machine := by
  refine ⟨h.image, h.running, ?_⟩
  intro i eq
  have hi : i.val < 39 := i.isLt
  have inCode : fits ⟨l.actualEntry, armImage.length⟩ (site l.actualEntry i.val) 4 := by
    exact address_fits _ h.geometry.1 _ _ (by decide) (by change 4 * i.val + 4 ≤ 156; omega)
  apply h.geometry.2.2.2.2.2
  change (Region.mk l.actualEntry armImage.length).Contains (returnPC l)
  rw [← eq]
  exact Fits.contains inCode (by decide)

def setupTrace (base : Address) (b : Layout) : List Access :=
  [ readWidth base 0 b.request 16, idle base 1, idle base 2, idle base 3,
    readAt base 4 b.sent, readAt base 5 (address b.conn countOffset), idle base 6 ]

structure StartRegs (s : Machine) (b : Layout) (sent : UInt64) : Prop where
  state : reg s 0 = b.state
  result : reg s 2 = b.result
  conn : reg s 3 = b.conn
  space : reg s 4 = b.space.toBitVec.setWidth 64
  best : reg s 5 = sent.toBitVec
  count : reg s 6 = BitVec.ofNat 64 b.count

theorem setup {os : OS} {l : Load os.profile} {call : Guest} (h : Loaded os l call) :
    ∃ t, Walk l.actualEntry (returnPC l) (setupTrace l.actualEntry call.layout) call.machine t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.pc = site l.actualEntry (if call.layout.count = 0 then 36 else 7) ∧
      t.mem = call.machine.mem ∧ StartRegs t call.layout call.sent ∧ preserved call.machine t := by
  let s := call.machine
  let b := call.layout
  let base := l.actualEntry
  let stop := returnPC l
  let s0 := s.writeReg64 (g 3) (BitVec.ofNat 64 b.connOffset)
  let s1 := put base 1 s0 4 (b.space.toBitVec.setWidth 64)
  let s2 := put base 2 s1 3 b.conn
  let s3 := put base 3 s2 5 496
  let s4 := put base 4 s3 5 (address b.conn (496 * b.space.toNat))
  let s5 := put base 5 s4 5 call.sent.toBitVec
  let s6 := put base 6 s5 6 (BitVec.ofNat 64 b.count)
  let t := advanceTo base (if b.count = 0 then 36 else 7) s6
  have ready : Ready base stop s := readyEntry h
  have stateEq : reg s 0 = b.state := h.argState
  have reqEq : reg s 1 = b.request := h.argRequest
  have outEq : reg s 2 = b.result := h.argResult
  have pc0 : s.pc = site base 0 := by simpa [site, base] using h.pc
  have p0 : Walk base stop [readWidth base 0 b.request 16] s s1 := by
    have first := h.readable (reg s 1) 8 (Or.inr (by
      rw [reqEq]
      simpa using fit_request h.wellFormed (off := 0) (width := 8) (by decide) (by decide)))
    have second := h.readable (reg s 1 + 8) 8 (Or.inr (by
      rw [reqEq]
      exact fit_request h.wellFormed (off := 8) (by decide) (by decide)))
    have w0 : s.mem.read64 b.request = BitVec.ofNat 64 b.connOffset := by
      rw [show s.mem.read64 b.request = readWord s.mem.read8 b.request by
        rw [readWord_concat]; simp [Memory.read64, address]]
      exact h.layout.connection
    have w1 : s.mem.read64 (b.request + 8) = b.space.toBitVec.setWidth 64 := by
      change s.mem.read64 (address b.request 8) = _
      rw [show s.mem.read64 (address b.request 8) = readWord s.mem.read8 (address b.request 8) by
        rw [readWord_concat]; simp [Memory.read64, address]]
      exact h.layout.space
    simpa only [reqEq, w0, w1] using stepPair ready pc0 first second
  have ra : Ready base stop s1 := ⟨h.image, h.running, ready.apart⟩
  have p1 : Walk base stop [idle base 1] s1 s2 := by
    have st : reg s1 0 = b.state := by
      simpa [s1, s0, readReg_writeOther, show (0 : BitVec 5) ≠ 3 by decide] using stateEq
    have co : reg s1 3 = BitVec.ofNat 64 b.connOffset := by
      simp [s1, s0, readReg_writeSame]
    simpa only [st, co] using stepAdd (d := 3) (a := 0) (b := 3) (i := 1) (by decide) rfl ra (pc_put ..)
  have p2 : Walk base stop [idle base 2] s2 s3 :=
    stepImm (i := 2) (d := 5) (v := 496) (by decide) rfl (ra.put ..) (pc_put ..)
  have area : reg s3 4 = b.space.toBitVec.setWidth 64 := by
    simp [s3, s2, s1]
  have size : reg s3 5 = 496 := by simp [s3]
  have conn : reg s3 3 = b.conn := by simp [s3, s2]
  have p3 : Walk base stop [idle base 3] s3 s4 := by
    have mul : (b.space.toBitVec.setWidth 64) * (496 : Word) = BitVec.ofNat 64 (496 * b.space.toNat) := by
      rw [BitVec.toNat_eq]
      simp [BitVec.toNat_mul, Nat.mul_comm]
    simpa only [area, size, conn, mul] using stepMadd (s := s3) (i := 3) (d := 5) (a := 4)
      (b := 5) (c := 3) (by decide) rfl (ra.put .. |>.put ..) (pc_put ..)
  have sentEq : reg s4 5 + 728 = b.sent := by
    simp only [s4, reg_put (by decide : (5 : BitVec 5) ≠ 31#5)]
    change address (address b.conn (496 * b.space.toNat)) 728 = _
    rw [address_add]
    simp [Layout.sent, sentOffset, Nat.add_comm]
  have p4 : Walk base stop [readAt base 4 b.sent] s4 s5 := by
    have rd : s4.mem.canRead (reg s4 5 + 728) 8 = true := by
      rw [sentEq]
      exact h.readable _ 8 (Or.inl (fit_sent h.wellFormed))
    have val : armRead s4 5 728 = call.sent.toBitVec := by
      rw [armRead_codec, sentEq]
      exact h.layout.sent
    simpa only [sentEq, val] using stepLoad (s := s4) (i := 4) (d := 5) (r := 5)
      (off := 728) (by decide) rfl (ra.put .. |>.put .. |>.put ..) (pc_put ..) rd
  have p5 : Walk base stop [readAt base 5 (address b.conn countOffset)] s5 s6 := by
    have addr : reg s5 3 + 2216 = address b.conn countOffset := by
      simp [s5, s4, s3, s2, address, countOffset]
    have rd : s5.mem.canRead (reg s5 3 + 2216) 8 = true := by
      rw [addr]
      exact h.readable _ 8 (Or.inl (fit_conn h.wellFormed (by decide)
        (by change 2216 + 8 ≤ 2520; decide)))
    have val : armRead s5 3 2216 = BitVec.ofNat 64 b.count := by
      rw [armRead_codec, addr]
      exact h.layout.count
    simpa only [addr, val] using stepLoad (s := s5) (i := 5) (d := 6) (r := 3)
      (off := 2216) (by decide) rfl (ra.put .. |>.put .. |>.put .. |>.put ..) (pc_put ..) rd
  have countEq : reg s6 6 = BitVec.ofNat 64 b.count := by simp [s6]
  have iffZero : BitVec.ofNat 64 b.count = 0 ↔ b.count = 0 := by
    have bound : b.count < 2^64 := by
      have less := h.wellFormed.countInRange
      have cap := h.wellFormed.capacityLimit
      change b.count ≤ b.capacity at less
      change b.capacity ≤ 131071 at cap
      omega
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt bound]
  have live6 : Ready base stop s6 := ⟨h.image, h.running, ready.apart⟩
  have p6 : Walk base stop [idle base 6] s6 t := by
    simpa only [countEq, iffZero] using stepCBZ (s := s6) (i := 6) (j := 36) (r := 6)
      (delta := 120) (by decide) rfl rfl live6 (pc_put ..)
  refine ⟨t, p0.append (p1.append (p2.append (p3.append (p4.append (p5.append p6))))),
    live6.advanceTo _, rfl, rfl, ?_, ?_⟩
  · constructor <;>
      simp [t, s6, s5, s4, s3, s2, s1, s0, readReg_writeOther] <;>
      first | exact stateEq | exact outEq | rfl
  · have hs0 : preserved s s0 := by
      refine ⟨?_, rfl⟩
      intro i large
      have different : i ≠ 3#5 := by intro same; rw [same] at large; revert large; decide
      simp [s0, State.writeReg64, RegFile.read, RegFile.write, different]
    apply preserved_trans hs0
    apply preserved_trans (preserved_put base 1 s0 4 _ (by decide))
    apply preserved_trans (preserved_put base 2 s1 3 _ (by decide))
    apply preserved_trans (preserved_put base 3 s2 5 _ (by decide))
    apply preserved_trans (preserved_put base 4 s3 5 _ (by decide))
    apply preserved_trans (preserved_put base 5 s4 5 _ (by decide))
    apply preserved_trans (preserved_put base 6 s5 6 _ (by decide))
    exact preserved_advanceTo _ _ _

end Quic.CryptoUnacked.ARM64
