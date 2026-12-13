import Proofs.QuicRecvPNX86Words

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000

private theorem wordMask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem carryBelow (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

theorem zeroEqual (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, wordMask]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    have ha := a.isLt
    have hb := b.isLt
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b f).cf && !(Flags.sub .q a b f).zf) = _
  rw [carryBelow, zeroEqual]
  by_cases lt : a.toNat < b.toNat
  · have nlt : ¬ b.toNat < a.toNat := by omega
    simp [lt, nlt]
  · by_cases eqv : a = b
    · subst a
      simp
    · have nEq : a.toNat ≠ b.toNat := fun e => eqv (BitVec.eq_of_toNat_eq e)
      have gt : b.toNat < a.toNat := by omega
      simp [lt, gt, beq_eq_false_iff_ne.mpr eqv]

theorem notBelow (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  change (!(Flags.sub .q a b f).cf) = _
  rw [carryBelow]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le_of_gt h]
  · simp [h, Nat.le_of_not_gt h]

def bodyStack (g : Guest) : Address := addr (frame g.machine) 8

structure ScanHead {os : OS} (l : Load os.profile) (g : Guest) (i : Nat) (q : Cpu) : Prop where
  live : q.ms = none
  pc : q.rip = addr l.actualEntry 63
  bounded : FrameOnly g.machine q.mem
  saved : SavedWords g q.mem
  stack : q.regs.rsp = bodyStack g
  space : q.regs.r12 = g.layout.space.base
  packet : q.regs.r13 = machinePacket g
  slotBase : q.mem.readSize .q (bodyStack g) = g.layout.space.base + 80
  count : q.mem.readSize .q (addr (bodyStack g) 8) = machineCount g
  index : q.mem.readSize .q (addr (bodyStack g) 16) = BitVec.ofNat 64 i

def countCheck {os : OS} (l : Load os.profile) (g : Guest) (s : Cpu) : Cpu :=
  {s with rip := addr l.actualEntry (if 12 < (machineCount g).toNat then 252 else 49)}

def countEvents (base : Address) (g : Guest) : List Access :=
  entryEvents base g ++ [instruction base 43 6]

theorem checkedCount {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    ∃ es s, Fragment l g.machine es [] s ∧ es.length = 15 ∧
      s.rip = addr l.actualEntry (if 12 < (machineCount g).toNat then 252 else 49) ∧
      s.ms = none ∧ s.regs.rsp = bodyStack g ∧
      s.regs.r12 = g.layout.space.base ∧ s.regs.r13 = machinePacket g ∧ s.regs.rax = machineCount g ∧
      s.mem = localPointers g ∧ es = countEvents l.actualEntry g := by
  obtain ⟨es, q, ran, size, pc, live, rsp, space, packet, count, flags, mem, entryTrace⟩ := entryPrepared loaded
  have dst : addr q.rip 6 + 203#64 = addr l.actualEntry 252 := by
    change addr (addr q.rip 6) 203 = _
    rw [pc, address_add, address_add]
  have validPC := receiverCanonical loaded (off := 252) (by decide)
  have eq : step (row ⟨14, by decide⟩) q = countCheck l g q := by
    change step ⟨.jcc .a 203, 6⟩ q = _
    have branch := jccAt q .a 203 6 live
      ((show canonical (addr q.rip 6 + (203 : Word)) = true by
        change canonical (addr q.rip 6 + 203#64) = true
        rw [dst]; exact validPC))
    have cond : Cc.eval .a q.flags = decide (12 < (machineCount g).toNat) := by
      rw [flags, above]
      rfl
    have dst' : addr q.rip 6 + (203 : Word) = addr l.actualEntry 252 := dst
    rw [branch, cond, dst', pc, address_add]
    by_cases bad : 12 < (machineCount g).toNat <;> simp [countCheck, bad]
  have step := one loaded ⟨14, by decide⟩
    (frameImage loaded (mem.symm ▸ localPointersFrame loaded)) live pc eq
  refine ⟨_, countCheck l g q, ran.append step, by simp [size],
    rfl, live, rsp, space, packet, count, mem, ?_⟩
  unfold countEvents
  rw [entryTrace]
  observe_word
  rw [pc]

def startEvents (base : Address) (g : Guest) : List Access :=
  countEvents base g ++
    [writeWordEvent base 49 5 (addr (bodyStack g) 8),
      writeWordEvent base 54 9 (addr (bodyStack g) 16)]

theorem startScan {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) :
    ∃ es q, Fragment l g.machine es [] q ∧ es.length = 17 ∧ ScanHead l g 0 q ∧
      es = startEvents l.actualEntry g := by
  obtain ⟨es, q, check, size, pc, live, rsp, space, packet, count, memory, countTrace⟩ := checkedCount loaded
  rw [if_neg (Nat.not_lt.mpr legal)] at pc
  let a := storeWord q (addr (bodyStack g) 8) (machineCount g) 5
  let b := storeWord a (addr (bodyStack g) 16) 0 9
  have stepA : Fragment l q [observe (row ⟨15, by decide⟩) q] [] a := by
    have eval : step (row ⟨15, by decide⟩) q = a := by
      change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax),5⟩ q = _
      rw [storeReg _ _ _ _ _ live]
      change storeWord q (addr q.regs.rsp 8) q.regs.rax 5 = _
      rw [rsp, count]
    exact one loaded ⟨15, by decide⟩
      (frameImage loaded (memory.symm ▸ localPointersFrame loaded)) live pc eval
  have aFrame : FrameOnly g.machine a.mem := by
    change FrameOnly g.machine (q.mem.writeSize .q (addr (addr (frame g.machine) 8) 8) _)
    rw [address_add]
    exact frameStore loaded (memory.symm ▸ localPointersFrame loaded) (frameWordAddress loaded 16 (by decide))
  have aPC : a.rip = addr l.actualEntry 54 := by
    change addr q.rip 5 = _
    rw [pc, address_add]
  have stepB : Fragment l a [observe (row ⟨16, by decide⟩) a] [] b := by
    have eval : step (row ⟨16, by decide⟩) a = b := by
      change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0),9⟩ a = _
      rw [storeImm a _ _ _ _ (show a.ms = none from live)]
      change storeWord a (addr q.regs.rsp 16) 0 9 = _
      rw [rsp]
    exact one loaded ⟨16, by decide⟩ (frameImage loaded aFrame) live aPC eval
  have bFrame : FrameOnly g.machine b.mem := by
    change FrameOnly g.machine (a.mem.writeSize .q (addr (addr (frame g.machine) 8) 16) 0)
    rw [address_add]
    exact frameStore loaded aFrame (frameWordAddress loaded 24 (by decide))
  have bPC : b.rip = addr l.actualEntry 63 := by
    change addr a.rip 9 = _
    rw [aPC, address_add]
  have slots : b.mem.readSize .q (bodyStack g) = g.layout.space.base + 80 := by
    change ((q.mem.writeSize .q (addr (bodyStack g) 8) (machineCount g)).writeSize .q
      (addr (bodyStack g) 16) 0).readSize .q (bodyStack g) = _
    rw [show bodyStack g = addr (frame g.machine) 8 from rfl, address_add, address_add,
      wordOutside _ _ _ _ (frameWordsApart loaded (a := 8) (b := 24) (by decide) (by decide) (by decide)),
      wordOutside _ _ _ _ (frameWordsApart loaded (a := 8) (b := 16) (by decide) (by decide) (by decide)),
      memory, localPointers]
    exact wordOn _ _ _
  have countWord : b.mem.readSize .q (addr (bodyStack g) 8) = machineCount g := by
    change ((q.mem.writeSize .q (addr (bodyStack g) 8) (machineCount g)).writeSize .q
      (addr (bodyStack g) 16) 0).readSize .q (addr (bodyStack g) 8) = _
    simp only [bodyStack, address_add]
    rw [wordOutside _ _ _ _ (frameWordsApart loaded (a := 16) (b := 24) (by decide) (by decide) (by decide))]
    exact wordOn _ _ _
  have cursor : b.mem.readSize .q (addr (bodyStack g) 16) = 0#64 := wordOn _ _ _
  have aSaved : SavedWords g a.mem := by
    change SavedWords g (q.mem.writeSize .q (addr (bodyStack g) 8) _)
    rw [bodyStack, address_add]
    exact savedAfterStore loaded (memory.symm ▸ savedAtEntry loaded) (by decide) _
  have bSaved : SavedWords g b.mem := by
    change SavedWords g (a.mem.writeSize .q (addr (bodyStack g) 16) _)
    rw [bodyStack, address_add]
    exact savedAfterStore loaded aSaved (by decide) _
  refine ⟨_, b, (check.append stepA).append stepB, by simp [size],
    ⟨live, bPC, bFrame, bSaved, rsp, space, packet, slots, countWord, cursor⟩, ?_⟩
  have aSP : a.regs.rsp = bodyStack g := rsp
  unfold startEvents
  rw [countTrace]
  observe_word
  rw [pc, aPC, rsp, aSP]
  simp [addr, List.append_assoc]

end Quic.RecvPN.X86_64
