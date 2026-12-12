import Expected.QuicIdleResetX86_64Active
import Expected.QuicIdleResetX86_64Return
import Expected.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event PublicWords)
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

def waitWord (s : Cpu) : Word := idleWait (inputs s).localUs (inputs s).peerMs

def ptoInputs (i : Inputs) : PublicWords := ⟨2,i.smoothUs,i.varianceUs,i.ackDelayUs,i.ptoCount⟩

def ptoResult (s : Cpu) : Option Word :=
  (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2

def localTrace (base : Word) (s : Cpu) : List Event :=
  saveTrace base s ++ convertTrace base (inputs s).peerMs ++ chooseTrace base (inputs s).localUs ++
    callTrace base s (waitWord s)

def localTail (base : Word) (s : Cpu) : List Event :=
  returnTrace base s.regs.rdi s.regs.rsi s.regs.rdx (frameBase s) (inputs s).clockUs (inputs s).keepAliveMs

def disabledTrace (base : Word) (s : Cpu) : List Event :=
  localTrace base s ++ [plain base 176] ++ localTail base s

def activeTail (base : Word) (s : Cpu) : List Event :=
  activeTrace base (frameBase s+8) s.regs.rsi (inputs s).clockUs (waitWord s) (ptoResult s) ++ localTail base s

def checkedTrace (base : Word) (s leaf : Cpu) : List Event :=
  localTrace base s ++ Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) leaf ++ activeTail base s

def LeafArgs (s leaf : Cpu) : Prop :=
  Quic.PTOPeriodUncapped.X86_64.inputs leaf = ptoInputs (inputs s) ∧
  leaf.regs.rdi = s.regs.rdi ∧ leaf.regs.rsi = frameBase s+40 ∧
  leaf.regs.rdx = frameBase s+48 ∧ leaf.regs.rsp = frameBase s

def leaves (base : Word) (s : Cpu) (trace : List Event) (t : Cpu) : Prop :=
  ∃ leaf returned, LeafArgs s leaf ∧ Fetched base s (localTrace base s) leaf ∧
    leaf.rip = ptoBase base ∧ leaf.mem.readSize .q leaf.regs.rsp = continuation base ∧
    Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) leaf
      (Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) leaf) returned ∧
    returned.rip = continuation base ∧ Fetched base returned (activeTail base s) t ∧
    trace = checkedTrace base s leaf

def schedule (s : Cpu) (trace : List Event) : Prop :=
  if waitWord s = 0 then trace = disabledTrace s.rip s
  else ∃ leaf, LeafArgs s leaf ∧ trace = checkedTrace s.rip s leaf

def fetchedInvocation (s : Cpu) (trace : List Event) (t : Cpu) : Prop :=
  if waitWord s = 0 then Fetched s.rip s (disabledTrace s.rip s) t ∧ trace = disabledTrace s.rip s
  else leaves s.rip s trace t

def postMemory (base : Word) (s : Cpu) : Mem :=
  if waitWord s = 0 then spilled s else
    let m := callMemory base s (waitWord s)
    match ptoResult s with
    | some period => m.writeSize .q (frameBase s+48) period
    | none => m

def finalMemory (s : Cpu) : Mem :=
  writeDeadlines (postMemory s.rip s) s.regs.rdi (idleDeadline (inputs s)) (pingDeadline (inputs s))

def Abi (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp+8 ∧
  t.regs.rax = 0 ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def CoreExpected : Prop :=
  ∀ s r w x, Entry s.rip s r w x →
    ∃ trace t, schedule s trace ∧ fetchedInvocation s trace t ∧ t.mem = finalMemory s ∧ Abi s t

end Quic.IdleReset.X86_64
