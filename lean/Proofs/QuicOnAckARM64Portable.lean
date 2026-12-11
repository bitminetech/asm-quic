import Expected.QuicOnAckARM64Portable
import Proofs.QuicOnAckARM64SearchBridge

namespace Quic.OnAck.ARM64.Portable

open Arm64

theorem interior : InteriorExpected := by
  unfold InteriorExpected
  decide +kernel

theorem rebasedAddr (base : Word) (site : Nat) :
    addr (base + 4#64) site = addr base (site + 4) := by
  simp only [addr, BitVec.ofNat_add]
  bv_omega

theorem rebasedCode (base : Word) (m : Memory) (i : Fin 201)
    (valid : 12 ≤ i.val) (notCall : 4 * i.val ∉ legacyCallSites)
    (linked : code base m (4 * i.val + 4)) :
    ARM64.code (base + 4#64) m (4 * i.val) := by
  unfold ARM64.code
  rw [rebasedAddr]
  obtain ⟨aligned, executable, readWord⟩ := linked
  exact ⟨aligned, executable, readWord.trans (interior i valid notCall)⟩

/-- Both pinned program constructors use the same hardware decoder,
memory fetch, and environment. Rebased local runs therefore transport
without replacing any fetched instruction or semantic step. -/
theorem rebasedFetched (base : Word) {s t : Arm64.State} {events : List Event}
    (run : Fetched (ARM64.program (base + 4#64)) s events t) :
    Fetched (program base) s events t := by
  induction run with
  | done => exact .done _
  | next running fetch step rest ih =>
    exact .next running fetch step ih

private theorem one {base : Word} {s t : Arm64.State} {site : Nat} {i : Instr}
    (ready : s.status = .Running) (pc : s.pc = addr base site)
    (image : code base s.mem site) (decoded : decode (word site) = some i)
    (effect : (program base).evalInst i s = t) :
    Fetched (program base) s [observe s i] t := by
  obtain ⟨aligned, enabled, word⟩ := image
  refine .next ready ?_ effect (.done _)
  rw [pc]
  simp only [Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true]
  rfl

private theorem appendFetched {p : Program} {s t u : Arm64.State}
    {left right : List Event} (l : Fetched p s left t) (r : Fetched p t right u) :
    Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready fetch step _ ih => exact .next ready fetch step (ih r)

private theorem nextPC {base : Word} {s : Arm64.State} {site : Nat}
    (pc : s.pc = addr base site) :
    s.advancePC = s.setPC (addr base (site + 4)) := by
  simp [State.advancePC, State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readPC (s : Arm64.State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl

private theorem readWrite (s : Arm64.State) (r dst : BitVec 5) (x : Word) (normal : r ≠ 31#5) :
    reg (s.writeReg64 (.gpr dst) x) r = if r = dst then x else reg s r := by
  unfold reg
  simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal]
  by_cases h : r = dst
  · subst dst
    simp [normal]
  · by_cases dstZero : dst = 31#5 <;> simp_all

private theorem execPair (p : Program) (s : Arm64.State) (dst₁ dst₂ : BitVec 5) (off : Word)
    (read₁ : s.mem.canRead (reg s 1#5 + off) 8 = true)
    (read₂ : s.mem.canRead (reg s 1#5 + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (.gpr dst₁) (.gpr dst₂) (.Offset (.gpr 1) off)) s =
      ((s.writeReg64 (.gpr dst₁) (s.mem.read64 (reg s 1#5 + off))).writeReg64 (.gpr dst₂)
        (s.mem.read64 (reg s 1#5 + off + 8#64))).advancePC := by
  unfold reg at *
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, read₁, read₂, State.writeReg, Memory.readSized]

theorem fetched_entry_arguments : EntryArgumentsExpected := by
  intro base s ready pc image request
  let offset := s.mem.read64 (reg s 1#5)
  let space := s.mem.read64 (reg s 1#5 + 8#64)
  let count := s.mem.read64 (reg s 1#5 + 16#64)
  let delay := s.mem.read64 (reg s 1#5 + 24#64)
  let a := (s.writeReg64 (.gpr 27) (reg s 0#5)).setPC (addr base 0x24)
  let b := ((a.writeReg64 (.gpr 19) offset).writeReg64 (.gpr 20) space).setPC (addr base 0x28)
  let c := (b.writeReg64 (.gpr 19) (reg s 0#5 + offset)).setPC (addr base 0x2c)
  let d := (c.writeReg64 (.gpr 21) (reg s 2#5)).setPC (addr base 0x30)
  let t := ((d.writeReg64 (.gpr 22) count).writeReg64 (.gpr 23) delay).setPC (addr base 0x34)
  have sa := one ready pc (image ⟨0, by decide⟩)
    (i := .logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0)
    (by decide +kernel) (t := a) (by
      have evaluated : (program base).evalInst (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) s =
          (s.writeReg64 (.gpr 27) (reg s 0#5)).advancePC := by
        simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
          evalLogical, shiftVal, shift64, reg]
      rw [evaluated, nextPC (site := 0x20) (pc := show (s.writeReg64 (.gpr 27) _).pc = _ from pc)])
  have reqA : reg a 1#5 = reg s 1#5 := by simp [a, readPC, readWrite]
  have r₀ : a.mem.canRead (reg a 1#5 + 0#64) 8 = true := by
    rw [reqA]
    exact request ⟨0, by decide⟩
  have r₁ : a.mem.canRead (reg a 1#5 + 0#64 + 8#64) 8 = true := by
    rw [reqA, BitVec.add_zero]
    exact request ⟨1, by decide⟩
  have sb := one (show a.status = .Running from ready) (show a.pc = addr base 0x24 from rfl)
    (image ⟨1, by decide⟩) (i := .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset (.gpr 1) 0#64))
    (by decide +kernel) (t := b) (by
      rw [execPair _ _ _ _ _ r₀ r₁, reqA, BitVec.add_zero, nextPC (site := 0x24) rfl]
      rfl)
  have sc := one (show b.status = .Running from ready) (show b.pc = addr base 0x28 from rfl)
    (image ⟨2, by decide⟩) (i := .addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0)
    (by decide +kernel) (t := c) (by
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
        State.writeReg]
      change (b.writeReg64 (.gpr 19) (AddWithCarry64 (reg s 0#5) offset false).1).advancePC = _
      have added (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
        change (0#65 + (y.setWidth 65 + x.setWidth 65)).setWidth 64 = _
        simp [BitVec.setWidth_add, BitVec.add_comm]
      rw [added, nextPC (site := 0x28) rfl])
  have sd := one (show c.status = .Running from ready) (show c.pc = addr base 0x2c from rfl)
    (image ⟨3, by decide⟩) (i := .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0)
    (by decide +kernel) (t := d) (by
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalLogical,
        shiftVal, shift64, State.readReg64]
      rw [nextPC (site := 0x2c) rfl]
      rfl)
  have reqD : reg d 1#5 = reg s 1#5 := by simp [d, c, b, a, readPC, readWrite]
  have r₂ : d.mem.canRead (reg d 1#5 + 16#64) 8 = true := by
    rw [reqD]
    exact request ⟨2, by decide⟩
  have offset24 : reg s 1#5 + 16#64 + 8#64 = reg s 1#5 + 24#64 := by bv_omega
  have r₃ : d.mem.canRead (reg d 1#5 + 16#64 + 8#64) 8 = true := by
    rw [reqD, offset24]
    exact request ⟨3, by decide⟩
  have st := one (show d.status = .Running from ready) (show d.pc = addr base 0x30 from rfl)
    (image ⟨4, by decide⟩) (i := .ldp .W64 false (.gpr 22) (.gpr 23) (.Offset (.gpr 1) 16#64))
    (by decide +kernel) (t := t) (by
      rw [execPair _ _ _ _ _ r₂ r₃, reqD, offset24, nextPC (site := 0x30) rfl]
      rfl)
  refine ⟨t, _, appendFetched sa (appendFetched sb (appendFetched sc (appendFetched sd st))),
    ready, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [t, d, c, b, a, readPC, readWrite, offset, space, count, delay]

private theorem codeAt {base : Word} {m : Memory} {site : Nat}
    (loaded : loadedBody base m) (start : 48 ≤ site) (finish : site < 804)
    (aligned : site % 4 = 0) (ordinary : site ∉ legacyCallSites) :
    ARM64.code (base + 4#64) m site := by
  have equation : 4 * (site / 4) = site := by omega
  let i : Fin 201 := ⟨site / 4, by omega⟩
  have linked := loaded ⟨i.val + 1, by omega⟩
  have siteEq : 4 * i.val = site := equation
  have translated : 4 * (i.val + 1) = site + 4 := by omega
  rw [translated] at linked
  exact siteEq ▸ rebasedCode base m i (by omega) (siteEq.symm ▸ ordinary) (siteEq.symm ▸ linked)

theorem fetched_record : RecordExpected := by
  intro base s ready pc image infoRead numberRead ranges
  have enter : s.pc = addr (base + 4#64) 0x148 := by rwa [rebasedAddr]
  obtain ⟨t, events, ran, done, mem, sp, exit, info, regs, pn, len⟩ :=
    fetched_record_match (base + 4#64) s ready enter
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega))
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega))
      (fun j => codeAt image (by simp [recordSearch]; omega) (by simp [recordSearch]; omega)
        (by simp [recordSearch]) (by simp [legacyCallSites, recordSearch]; omega))
      infoRead numberRead ranges
  refine ⟨t, events, rebasedFetched base ran, done, mem, sp, ?_, info, regs, pn, len⟩
  rw [rebasedAddr] at exit
  cases h : recordMatches s <;> simpa [h] using exit

theorem fetched_rtt : RTTExpected := by
  intro base s ready pc image readable
  have enter : s.pc = addr (base + 4#64) 0x1d8 := by rwa [rebasedAddr]
  obtain ⟨t, events, ran, done, mem, sp, exit, regs, sample, len⟩ :=
    fetched_rtt_guard (base + 4#64) s ready enter
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega)) readable
  refine ⟨t, events, rebasedFetched base ran, done, mem, sp, ?_, regs, sample, len⟩
  rw [rebasedAddr] at exit
  by_cases eligible : rttEligible s <;> simpa [eligible] using exit

theorem fetched_empty : EmptyExpected := by
  intro base s firstHandshake ready pc image batch
  have enter : s.pc = addr (base + 4#64) 0x1d4 := by rwa [rebasedAddr]
  obtain ⟨t, events, ran, done, exit, mem, sp, regs, len⟩ :=
    fetched_empty_batch (base + 4#64) s firstHandshake ready enter batch
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega))
      (codeAt image (by decide) (by decide) (by decide) (by decide))
  refine ⟨t, events, rebasedFetched base ran, done, ?_, mem, sp, regs, len⟩
  rw [rebasedAddr] at exit
  cases firstHandshake <;> exact exit

private theorem rebasedHistoryMemory {base space ranges count row : Word} {fuel : Nat} {m : Memory}
    (memory : HistoryMemory base space ranges count fuel row m) :
    HistorySafe (base + 4#64) space ranges count fuel row m := by
  induction memory with
  | exhausted image =>
    exact .exhausted (codeAt image (by decide) (by decide) (by decide) (by decide))
  | row image infoRead numberRead reads writes _ rest =>
    apply HistorySafe.row
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega))
      (fun j => codeAt image (by simp [historySearch]; omega) (by simp [historySearch]; omega)
        (by simp [historySearch]) (by simp [legacyCallSites, historySearch]; omega))
      (fun j => codeAt image (by omega) (by omega) (by omega) (by simp [legacyCallSites]; omega))
      infoRead numberRead reads ?_ rest
    intro same present
    obtain ⟨write, apart⟩ := writes same present
    refine ⟨write, ?_⟩
    intro j k hₖ l hₗ
    rw [rebasedAddr, show 0x108 + 4 * j.val + 4 = 0x10c + 4 * j.val from by omega]
    exact apart j k hₖ l hₗ

theorem fetched_history : HistoryExpected := by
  intro base s fuel ready pc count memory
  have enter : s.pc = addr (base + 4#64) 0xc0 := by rwa [rebasedAddr]
  obtain ⟨t, events, ran, exit, done, sp, mem, exhausted, rSpace, rRanges, rCount, len⟩ :=
    fetched_history_loop (base + 4#64) s fuel ready enter count (rebasedHistoryMemory memory)
  rw [rebasedAddr] at exit
  exact ⟨t, events, rebasedFetched base ran, exit, done, sp, mem, exhausted, rSpace, rRanges, rCount, len⟩

end Quic.OnAck.ARM64.Portable
