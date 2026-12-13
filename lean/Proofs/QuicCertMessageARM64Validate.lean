import Proofs.QuicCertMessageARM64Walk

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

private theorem cmpCC (a b : Word) :
    ConditionHolds .CC (compareFlags a b) = decide (a.toNat < b.toNat) := by
  simp only [ConditionHolds, compareCarry]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬ b.toNat ≤ a.toNat by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

private theorem cmpHI (a b : Word) :
    ConditionHolds .HI (compareFlags a b) = decide (b.toNat < a.toNat) := by
  simp only [ConditionHolds, compareCarry, compareZero, ← BitVec.toNat_inj]
  by_cases h : b.toNat < a.toNat
  · simp [h, show b.toNat ≤ a.toNat by omega, show a.toNat ≠ b.toNat by omega]
  · by_cases he : a.toNat = b.toNat
    · simp [he]
    · simp [h, he, show ¬ b.toNat ≤ a.toNat by omega]

def validation (k : Public) : List Row :=
  let bare := bare k.entry
  let read := fun i n => reading k.entry i (atOffset k.args n) 8
  [read 0 0, bare 1] ++
    if k.count = 0 then [] else
    [bare 2, bare 3] ++
    if maxCertificate < k.count then [] else
    [read 4 8, bare 5, bare 6] ++
    if k.sourceExtent < k.count then [] else
    [read 7 16, read 8 24, bare 9, bare 10] ++
    if k.destinationExtent < k.destinationOffset then [] else
    [bare 11, bare 12, bare 13, bare 14]

def validatedSite (k : Public) : Nat :=
  if expectedStatus k = 2 then 45 else if expectedStatus k = 1 then 43 else 15

structure ValidationResult (k : Public) (s t : CPU) : Prop where
  worked : plan k.entry (validation k) s t
  pc : t.pc = site k.entry (validatedSite k)
  memory : t.mem = s.mem
  source : reg t 0 = k.src
  destination : reg t 2 = k.dst
  result : reg t 3 = k.written
  count : (reg t 4).toNat = k.count
  offset : successful k → (reg t 5).toNat = k.destinationOffset
  total : successful k → reg t 7 = BitVec.ofNat 64 (size k)

theorem validate (entry : Loaded os l s) :
    ValidationResult (key l s) s.cpu (along l.actualEntry s.cpu (validation (key l s))) := by
  let n := s.cpu.mem.read64 (reg s.cpu 1)
  let cap := s.cpu.mem.read64 (atOffset (reg s.cpu 1) 8)
  let off := s.cpu.mem.read64 (atOffset (reg s.cpu 1) 16)
  let ext := s.cpu.mem.read64 (atOffset (reg s.cpu 1) 24)
  have source : (key l s).sourceExtent = cap.toNat := by
    change s.sourceExtent = cap.toNat
    unfold cap
    rw [entry.sourceExtentEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show s.sourceExtent < 2^64 from entry.geometry.sourceExtentWord)]
  have dest : (key l s).destinationExtent = ext.toNat := by
    change s.destinationExtent = ext.toNat
    unfold ext
    rw [entry.destinationExtentEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show s.destinationExtent < 2^64 from entry.geometry.destinationExtentWord)]
  have pc : s.cpu.pc = site l.actualEntry 0 := by simpa [site, atOffset] using entry.pc
  have r0 := entry.argsRead 0 (by decide)
  have r8 := entry.argsRead 8 (by decide)
  have r16 := entry.argsRead 16 (by decide)
  have r24 := entry.argsRead 24 (by decide)
  have sn : s.cpu.mem.read64 (reg s.cpu 1 + 0) = n := by simp [n]
  have ss : s.cpu.mem.read64 (reg s.cpu 1 + 8) = cap := rfl
  have so : s.cpu.mem.read64 (reg s.cpu 1 + 16) = off := rfl
  have sd : s.cpu.mem.read64 (reg s.cpu 1 + 24) = ext := rfl
  simp [atOffset, reg, g, State.readReg64, RegFile.read] at r0 r8 r16 r24 sn ss so sd
  have zero : (n == 0) = decide (n.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have adjust (h : n.toNat ≤ 512) : (n + 13#64).toNat = n.toNat + 13 := by
    rw [BitVec.toNat_add, show (13#64).toNat = 13 by decide, Nat.mod_eq_of_lt (by omega)]
  have available (h : off.toNat ≤ ext.toNat) : (ext - off).toNat = ext.toNat - off.toNat := by
    rw [BitVec.toNat_sub_of_le h]
  have resultWord : n + 13#64 = BitVec.ofNat 64 (13 + n.toNat) := by
    rw [BitVec.ofNat_add]
    change n + 13#64 = 13#64 + BitVec.ofNat 64 n.toNat
    rw [show BitVec.ofNat 64 n.toNat = n from BitVec.ofNat_toNat 64 n]
    ac_rfl
  have kn : (key l s).count = n.toNat := rfl
  have ko : (key l s).destinationOffset = off.toNat := rfl
  have ka : (key l s).args = s.cpu.regs.regs 1#5 := rfl
  have ke : (key l s).entry = l.actualEntry := rfl
  have iszero : n = 0#64 ↔ n.toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
  by_cases empty : n.toNat = 0
  all_goals try (have _ : n.toNat ≠ 0 := empty; by_cases big : 512 < n.toNat)
  all_goals try (have _ : ¬ 512 < n.toNat := big; by_cases short : cap.toNat < n.toNat)
  all_goals try (have _ : ¬ cap.toNat < n.toNat := short; by_cases skipped : ext.toNat < off.toNat)
  all_goals try (have _ : ¬ ext.toNat < off.toNat := skipped
                 by_cases room : ext.toNat - off.toNat < 13 + n.toNat)
  all_goals try
    have bound : (13 + n.toNat) % 18446744073709551616 = 13 + n.toNat :=
      Nat.mod_eq_of_lt (by omega)
  all_goals try
    have fits : (ext - off).toNat = ext.toNat - off.toNat := available (by omega)
  all_goals constructor
  all_goals
    simp (config := {decide := true, maxSteps := 1000000}) [validation, validatedSite, along, plan, bare,
      reading, scalar, pc, kn, ko, source, dest, allowed, use, observe, instructions, evalAddrMode,
      plain, readEvent, maxCertificate, size, messageSize, expectedStatus, successful, status, atOffset,
      reg, g, State.readReg64, State.writeReg64, State.setPC, State.setPState, RegFile.read, RegFile.write,
      sn, ss, so, sd, r0, r8, r16, r24, cmpCC, cmpHI, zero, iszero, *, Nat.add_comm, ka, ke]
  all_goals try rfl
  all_goals try omega

end Quic.CertMessage.ARM64
