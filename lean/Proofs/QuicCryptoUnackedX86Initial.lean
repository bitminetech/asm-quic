import Proofs.QuicCryptoUnackedX86Setup

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def controlled (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp ∧ t.regs.rdx = s.regs.rdx ∧
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → r ≠ .r8 →
    r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .rbx → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  {t with
    regs := s.regs
    rip := s.rip
    flags := s.flags
    oracle := s.oracle
    mem := s.mem} = s

theorem controlledRefl (s : Cpu) : controlled s s :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

theorem controlledTrans {s t u : Cpu} (st : controlled s t) (tu : controlled t u) :
    controlled s u := by
  obtain ⟨sa, sb, sc, sd, se, sf⟩ := st
  obtain ⟨ta, tb, tc, td, te, tf⟩ := tu
  refine ⟨ta.trans sa, tb.trans sb, ?_, td.trans sd, te.trans se, ?_⟩
  · intro r a b c d e f g h i
    exact (tc r a b c d e f g h i).trans (sc r a b c d e f g h i)
  · exact (congrArg (fun m : Cpu => {m with
      regs := s.regs
      rip := s.rip
      flags := s.flags
      oracle := s.oracle
      mem := s.mem}) tf).trans sf

theorem loadedWord {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Address} (ok : fits s.layout.stateRegion a 8 ∨ fits s.layout.requestRegion a 8)
    {t : Cpu} (frame : t.mem = savedMemory s.machine) :
    t.mem.readSize .q a = readWord s.machine.mem.read a := by
  rw [frame, savedAgreement h ok, readSize_q]

theorem countZero {b : Layout} {slots : Nat → Record} (wf : WellFormed b slots) :
    BitVec.ofNat 64 b.count = 0 ↔ b.count = 0 := by
  have cnt := wf.countInRange
  have cap := wf.capacityLimit
  have bound : b.count < 2^64 := by omega
  rw [BitVec.toNat_eq]
  simp [Nat.mod_eq_of_lt bound]

theorem setupBody {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 4)
    (mem : a.mem = savedMemory s.machine) (conn : a.regs.rax = s.layout.conn)
    (space : a.regs.r8 = s.layout.space.toBitVec.setWidth 64) :
    ∃ t, Walk l.actualEntry (returnPC l)
      [idle l.actualEntry 4 7, readAt l.actualEntry 5 8 s.layout.sent,
        readAt l.actualEntry 6 7 (address s.layout.conn countOffset),
        idle l.actualEntry 7 3, idle l.actualEntry 8 2] a t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry (if s.layout.count = 0 then 40 else 9) ∧
      t.mem = a.mem ∧ t.regs.rax = s.layout.conn ∧ t.regs.r8 = s.layout.space.toBitVec.setWidth 64 ∧
      t.regs.r9 = s.sent.toBitVec ∧ t.regs.r10 = BitVec.ofNat 64 s.layout.count ∧
      t.regs.rdi = a.regs.rdi ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let b := s.layout
  let u := step ⟨.imulr .q .rcx (.reg .r8) (some 496), 7⟩ a
  have uReg : u.regs = a.regs.set .rcx (a.regs.r8 * 496) := by
    simp [u, step, Cpu.stopped, ready.live, Op.lockIllegal, imulrEncodable,
      show (Size.q != Size.b) = true by decide, Cpu.readOperand, Cpu.getReg,
      Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.trunc, Value.writeView, Size.mask,
      allOnes, strideLow, Regs.get]
  have uPC : u.rip = site base 5 := by
    simp [u, step, Cpu.stopped, ready.live, Op.lockIllegal, imulrEncodable,
      show (Size.q != Size.b) = true by decide, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
      Cpu.undefBit, here]
    exact address_add base 11 7
  have uMem : u.mem = a.mem := by
    simp [u, step, Cpu.stopped, ready.live, Op.lockIllegal, imulrEncodable,
      show (Size.q != Size.b) = true by decide, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit]
  have uLive : u.ms = none := by
    simp [u, step, Cpu.stopped, ready.live, Op.lockIllegal, imulrEncodable,
      show (Size.q != Size.b) = true by decide, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit]
  have ru : Ready base stop u := ⟨uMem ▸ ready.loaded, uLive, ready.apart⟩
  have e1 : Walk base stop [idle base 4 7] a u := by
    apply atStep (i := ⟨4, by decide⟩) ready here
    · change Access.mk a.rip 7 none none = _
      rw [here]
      rfl
    · rfl
  let v := set u .r9 s.sent.toBitVec (site base 6)
  have sentAddr : u.regs.rax + u.regs.rcx + 728#64 = b.sent := by
    have mul : (b.space.toBitVec.setWidth 64) * 496 = BitVec.ofNat 64 (496 * b.space.toNat) := by
      rw [BitVec.toNat_eq]
      simp [BitVec.toNat_mul, Nat.mul_comm]
    simp only [uReg, Regs.set, conn, space]
    change b.conn + b.space.toBitVec.setWidth 64 * 496 + 728#64 = b.sent
    rw [mul]
    change address (address b.conn (496 * b.space.toNat)) 728 = _
    rw [address_add]
    simp [Layout.sent, sentOffset, Nat.add_comm]
  have readSent : u.mem.readSize .q b.sent = s.sent.toBitVec :=
    (loadedWord h (.inl (fit_sent h.wellFormed)) (uMem.trans mem)).trans h.layout.sent
  have e2 : Walk base stop [readAt base 5 8 b.sent] u v := by
    apply atStep (i := ⟨5, by decide⟩) ru uPC
    · change observe ⟨.mov .q (.reg .r9) (.mem {base := some .rax, index := some .rcx, disp := 728}), 8⟩ u = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal, uPC, readAt]
      rw [sentAddr]
    · change step ⟨.mov .q (.reg .r9) (.mem {base := some .rax, index := some .rcx, disp := 728}), 8⟩ u = v
      simp [step, Cpu.stopped, uLive, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Value.trunc, Size.mask, Value.writeView, Scale.toVal, Regs.get, allOnes,
        sentAddr, readSent, uPC, v, set]
      have next : site base 5 + 8#64 = site base 6 := address_add base 18 8
      simp only [next, uLive]
  let w := set v .r10 (BitVec.ofNat 64 b.count) (site base 7)
  have countAddr : v.regs.rax + 2216#64 = address b.conn countOffset := by
    simp only [v, set, Regs.set, uReg, conn]
    rfl
  have readCount : v.mem.readSize .q (address b.conn countOffset) = BitVec.ofNat 64 b.count :=
    (loadedWord h (.inl (fit_conn h.wellFormed (by decide)
      (by change 2216 + 8 ≤ 2520; decide))) (uMem.trans mem)).trans h.layout.count
  have rv : Ready base stop v := ⟨ru.loaded, ru.live, ru.apart⟩
  have rw : Ready base stop w := ⟨ru.loaded, ru.live, ru.apart⟩
  have e3 : Walk base stop [readAt base 6 7 (address b.conn countOffset)] v w := by
    apply atStep (i := ⟨6, by decide⟩) rv rfl
    · change observe ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 2216}), 7⟩ v = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, countAddr, readAt, v, set]
    · change step ⟨.mov .q (.reg .r10) (.mem {base := some .rax, disp := 2216}), 7⟩ v = w
      rw [loadQ v .r10 .rax 2216 7 rv.live]
      have next : address v.rip 7 = site base 7 := address_add base 26 7
      change set v .r10 (v.mem.readSize .q (v.regs.rax + 2216#64)) (address v.rip 7) = w
      rw [countAddr, readCount, next]
  let q := step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ w
  have qPC : q.rip = site base 8 := by
    simp [q, step, Cpu.stopped, rw.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    exact address_add base 33 3
  have qMem : q.mem = a.mem := by
    simp [q, step, Cpu.stopped, rw.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    exact uMem
  have qLive : q.ms = none := by
    simp [q, step, Cpu.stopped, rw.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  have qRegs : q.regs = w.regs := by
    simp [q, step, Cpu.stopped, rw.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  have vLive : v.ms = none := uLive
  have qZF : q.flags.zf = decide (b.count = 0) := by
    simp [q, step, Cpu.stopped, rw.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, uLive, Cpu.readOperand, Cpu.getReg, Regs.get,
      Value.trunc, Size.mask, allOnes, Flags.logic, Flags.fromResult, Value.isZero, w, set, Regs.set, vLive, countZero h.wellFormed]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact countZero h.wellFormed
  have rq : Ready base stop q := ⟨qMem ▸ ready.loaded, qLive, ready.apart⟩
  have e4 : Walk base stop [idle base 7 3] w q :=
    atStep (i := ⟨7, by decide⟩) rw rfl rfl rfl
  let t := {q with rip := site base (if b.count = 0 then 40 else 9)}
  have e5 : Walk base stop [idle base 8 2] q t := by
    apply atStep (i := ⟨8, by decide⟩) rq qPC
    · change Access.mk q.rip 2 none none = _
      rw [qPC]
      rfl
    · change step ⟨.jcc .e 113, 2⟩ q = t
      have branch : site base 9 + 113#64 = site base 40 := by
        change address (address base 38) 113 = address base 151
        rw [address_add]
      have next : site base 8 + 2#64 = site base 9 := address_add base 36 2
      have canonical : canonical (site base 40) = true :=
        siteCanonical h ⟨40, by decide⟩
      simp [step, Cpu.stopped, qLive, Op.lockIllegal, Cc.eval, qPC, qZF, branch, next,
        Cpu.setRipChecked, canonical, Cpu.setRip, t]
      split <;> rfl
  refine ⟨t, e1.append (e2.append (e3.append (e4.append e5))), ⟨rq.loaded, rq.live, rq.apart⟩,
    rfl, qMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, qRegs, w, set, v, uReg, Regs.set, conn]
  · simp [t, qRegs, w, set, v, uReg, Regs.set, space]
  · simp [t, qRegs, w, set, v, Regs.set]
  · simp [t, qRegs, w, set, Regs.set, b]
  · simp [t, qRegs, w, set, v, uReg, Regs.set]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [t, qRegs, w, set, v, uReg, Regs.set]
    · simp [t, qRegs, w, set, v, uReg, Regs.set]
    · intro r rax rcx rsi rdi r8 r9 r10 r11 rbx
      cases r <;> first | contradiction | simp [t, qRegs, w, set, v, uReg, Regs.set, Regs.get]
    · simp [t, q, w, v, u, set, step, Cpu.stopped, ready.live, Op.lockIllegal,
        imulrEncodable, show (Size.q != Size.b) = true by decide, wellFormed2,
        Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
        Flags.mulFlags, Flags.logic, Flags.fromResult]
    · simp [t, q, w, v, u, set, step, Cpu.stopped, ready.live, Op.lockIllegal,
        imulrEncodable, show (Size.q != Size.b) = true by decide, wellFormed2,
        Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Oracle.draw]
    · simp [t, q, w, v, u, set, step, Cpu.stopped, ready.live, Op.lockIllegal,
        imulrEncodable, show (Size.q != Size.b) = true by decide, wellFormed2,
        Operand.isMem, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit]
      have live := ready.live
      cases a
      simp_all

end Quic.CryptoUnacked.X86_64
