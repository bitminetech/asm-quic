import Expected.QuicSetLossTimerRFCX86_64LossScan

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def publicLookup (base sp : Val) (probe : Bool) : List Event :=
  [(lookupAt base probe 0, none, none), (lookupAt base probe 3, none, some (sp, 8)),
   (lookupAt base probe 7, none, none), (lookupAt base probe 11, none, none),
   (lookupAt base probe 16, none, some (sp - 8, 8))]

def publicLookupLeaf (base sp : Val) : List Event :=
  let leaf := spaceBase base
  [(leaf, some (sp, 8), none), (leaf + 3, none, none), (leaf + 10, none, none),
   (leaf + 16, none, some (sp + 8, 8)), (leaf + 19, none, none),
   (leaf + 21, some (sp - 8, 8), none)]

def publicLossTail (base sp slot previous loss : Val) : List Event :=
  [(base + 48, some (sp + 8, 8), none), (base + 53, none, none),
   (base + 57, some (slot, 8), none)] ++
  ([(base + 61, none, none), (base + 64, none, none)] ++
    (if loss.toNat < previous.toNat then [(base + 66, none, none)] else []) ++
    [(base + 69, none, none), (base + 72, none, none), (base + 76, none, none)])

def publicLossIteration (base sp slot previous loss : Val) : List Event :=
  publicLookup base sp false ++ (publicLookupLeaf base sp ++ publicLossTail base sp slot previous loss)

def publicLossScan (base sp conn first second third : Val) : List Event :=
  publicLossIteration base sp (lossSlot conn 0) unset first ++
    publicLossIteration base sp (lossSlot conn 1) (earlier first unset) second ++
    publicLossIteration base sp (lossSlot conn 2) (earlier second (earlier first unset)) third

def lossScanTrace (base : Val) (s : Cpu) : List Event :=
  let loss := fun i => s.mem.readSize .q (lossSlot s.regs.rbx i)
  publicLossScan base s.regs.rsp s.regs.rbx (loss 0) (loss 1) (loss 2)

def LookupScheduleExpected : Prop :=
  ∀ base probe s, LookupEntry base probe s →
    ∃ u t, Fetched base s (publicLookup base s.regs.rsp probe) u ∧
      Quic.Space.X86_64.Fetched (spaceBase base) u (publicLookupLeaf base s.regs.rsp) t ∧
      t.rip = lookupAt base probe 21 ∧ t.regs.rsp = s.regs.rsp ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ Quic.Space.X86_64.nonvolatile t = Quic.Space.X86_64.nonvolatile s ∧
      t.mem = ((s.mem.writeSize .q s.regs.rsp s.regs.rbp).writeSize .q
        (s.regs.rsp - 8) (lookupAt base probe 21)).writeSize .q
        (s.regs.rsp + 8) (Quic.Space.Registered.result s.regs.rbp) ∧ ambient t = ambient s

def LossTailScheduleExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base false 21 → memoryImage base s.mem = image →
    canonical (base + 69) = true → canonical (base + 27) = true →
    let slot := spaceAddress s + spaceLossOffset
    let loss := s.mem.readSize .q slot
    ∃ (t : Cpu), Fetched base s (publicLossTail base s.regs.rsp slot s.regs.r12 loss) t ∧
      (publicLossTail base s.regs.rsp slot s.regs.r12 loss).length = (if loss.toNat < s.regs.r12.toNat then 9 else 8) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := spaceAddress s
        rcx := loss
        rbp := s.regs.rbp + 1
        r12 := earlier loss s.regs.r12} ∧ t.mem = s.mem ∧ ambient t = ambient s

def LossIterationScheduleExpected : Prop :=
  ∀ base s, LossIterationEntry base s →
    let loss := s.mem.readSize .q (lossAddress s)
    let schedule := publicLossIteration base s.regs.rsp (lossAddress s) s.regs.r12 loss
    ∃ t, LinkedFetched base s schedule t ∧ schedule.length = (if loss.toNat < s.regs.r12.toNat then 20 else 19) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = earlier loss s.regs.r12 ∧ t.mem = afterLookup base s ∧ ambient t = ambient s

def LossScanScheduleExpected : Prop :=
  ∀ base s, LossScanEntry base s →
    let trace := lossScanTrace base s
    ∃ t, LinkedFetched base s trace t ∧ 57 ≤ trace.length ∧ trace.length ≤ 60 ∧
      t.rip = base + 78 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r12 = scanMinimum s ∧
      (∀ a n, apart a n (s.regs.rsp - 8) 24 → ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i)) ∧
      ambient t = ambient s

end Quic.SetLossTimer.RFC9002.X86_64
