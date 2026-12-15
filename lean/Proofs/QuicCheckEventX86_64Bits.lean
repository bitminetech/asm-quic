import Proofs.QuicCheckEventX86_64Sizes

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

theorem maskCheck (w : Address) : w &&& 7#64 = 0#64 ↔ w.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod w.toNat 3))

theorem shiftCheck (w : Address) : w >>> (62 : Nat) = 0#64 ↔ w.toNat < 2^62 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change w.toNat / 4611686018427387904 = 0 ↔ _
  omega

open Quic.Vget.X86_64 (allOnes)
theorem checkAligned (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .aligned
      (if (field c 0).toNat % 8 = 0 then (.test .fits) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  let q : Cpu :=
    let (af,u) := s.undefBit
    {u with flags := Flags.logic .q ((field c 0) &&& 7) af u.flags, rip := atByte c.d.a.entry 37}
  have mid : Route c s [ev c.d.a 30] q := by
    refine quiet (i := 7) (op := ⟨.bin .test .q (.reg .r8) (.imm 7),7⟩)
      (by decide) h.pc h.toLive.running h.toLive.kept rfl rfl ?_
    have prev : s.rip = atByte c.d.a.entry 30 := h.pc
    simp [q,X86.step,Cpu.stopped,h.toLive.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Cpu.undefBit,Flags.shiftCount,
      sz,prev,atByte,BitVec.add_assoc]
  have ready : Live c q := by
    refine ⟨h.toLive.kept,h.toLive.running,h.toLive.sp,h.toLive.amb,?_,h.toLive.direction,h.toLive.event,h.toLive.room,h.toLive.output⟩
    intro z hz
    apply Eq.trans _ (h.toLive.saved z hz)
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have pq : q.rip = atByte c.d.a.entry 37 := rfl
  let target := atByte c.d.a.entry (if (field c 0).toNat % 8 = 0 then 43 else 234)
  have last : Route c q [ev c.d.a 37] {q with rip := target} := by
    refine quiet (i := 8) (op := ⟨.jcc .ne 191,6⟩) (by decide)
      pq ready.running ready.kept rfl rfl ?_
    have cf : Cc.eval .ne q.flags = decide (¬ ((field c 0).toNat % 8 = 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp [q,Cc.eval,Flags.logic,Flags.fromResult,Cpu.undefBit,Value.isZero,
        Value.trunc,Size.mask,allOnes,maskCheck]
    by_cases ok : (field c 0).toNat % 8 = 0
    · rw [jccNotTaken q ready.running _ _ _ (by simp [cf,ok]),pq]
      simp [target,ok,atByte,BitVec.add_assoc]
    · have delta : q.rip + 6#64 + 191 = atByte c.d.a.entry 234 := by
        rw [pq];simp [atByte,BitVec.add_assoc]
      rw [jccTaken q ready.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta]
      simp [target,ok]
  have live : Live c {q with rip := target} := ⟨ready.kept,ready.running,ready.sp,ready.amb,
    ready.saved,ready.direction,ready.event,ready.room,ready.output⟩
  refine ⟨_,mid.append last,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat % 8 = 0 <;> simp only [ok,target,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat % 8 = 0
    · simp only [if_pos ok];exact ⟨fit,avail,sz⟩
    · simp only [if_neg ok];exact True.intro

theorem checkBadCode (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .badCode
      (if (field c 24).toNat < 2^62 then (.last .good) else (.last .bad)) := by
  intro s h
  have fit : 32 ≤ c.d.a.count := h.fact
  have first := read217 h.toLive h.pc (by omega)
  let t := set s .rax (field c 24) (atByte c.d.a.entry 221)
  have g : Live c t := h.toLive.setReg .rax (by simp) (field c 24) _
  have here : t.rip = atByte c.d.a.entry 221 := by
    rfl
  have sz : t.regs.rax = (field c 24) := rfl
  let q : Cpu :=
    let (cf,u) := t.undefBit
    let (ofl,u) := u.undefBit
    let (af,u) := u.undefBit
    {u with
      regs := u.regs.set .rax ((field c 24) >>> 62)
      flags := Flags.shiftFlags .shr .q (field c 24) ((field c 24) >>> 62) 62 cf ofl af u.flags
      rip := atByte c.d.a.entry 225}
  have mid : Route c t [ev c.d.a 221] q := by
    refine quiet (i := 64) (op := ⟨.shift .shr .q (.reg .rax) (.imm8 62),4⟩)
      (by decide) here g.running g.kept rfl rfl ?_
    have prev : t.rip = atByte c.d.a.entry 221 := here
    simp [q,X86.step,Cpu.stopped,g.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Cpu.undefBit,Flags.shiftCount,
      sz,prev,atByte,BitVec.add_assoc]
  have ready : Live c q := by
    refine ⟨g.kept,g.running,g.sp,g.amb,?_,g.direction,g.event,g.room,g.output⟩
    intro z hz
    apply Eq.trans _ (g.saved z hz)
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have pq : q.rip = atByte c.d.a.entry 225 := rfl
  let target := atByte c.d.a.entry (if (field c 24).toNat < 2^62 then 227 else 234)
  have last : Route c q [ev c.d.a 225] {q with rip := target} := by
    refine quiet (i := 65) (op := ⟨.jcc .ne 7,2⟩) (by decide)
      pq ready.running ready.kept rfl rfl ?_
    have cf : Cc.eval .ne q.flags = decide (¬ ((field c 24).toNat < 2^62)) := by
      apply Bool.eq_iff_iff.mpr
      unfold q Cc.eval
      dsimp only
      unfold Flags.shiftFlags
      simp [Flags.fromResult,Cpu.undefBit,Value.isZero,Value.trunc,Size.mask,allOnes,shiftCheck]
    by_cases ok : (field c 24).toNat < 2^62
    · rw [jccNotTaken q ready.running _ _ _ (by simp [cf,ok]),pq]
      simp [target,ok,atByte,BitVec.add_assoc]
    · have delta : q.rip + 2#64 + 7 = atByte c.d.a.entry 234 := by
        rw [pq];simp [atByte,BitVec.add_assoc]
      rw [jccTaken q ready.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta]
      simp [target,ok]
  have live : Live c {q with rip := target} := ⟨ready.kept,ready.running,ready.sp,ready.amb,
    ready.saved,ready.direction,ready.event,ready.room,ready.output⟩
  refine ⟨_,first.append (mid.append last),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat < 2^62 <;> simp only [ok,target,if_true,if_false] <;> rfl
  · by_cases ok : (field c 24).toNat < 2^62
    · simp only [if_pos ok];exact True.intro
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.X86_64
