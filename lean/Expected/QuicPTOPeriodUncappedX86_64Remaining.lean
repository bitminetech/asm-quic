import Models.QuicPTOPeriodUncappedX86_64Full

namespace Quic.PTOPeriodUncapped.X86_64
open X86

def frontTrace (base : Word) (s : Cpu) : List Event :=
  [(address base 0, some (s.regs.rsi, 8), none), (address base 3, none, none),
   (address base 7, none, none), (address base 9, some (s.regs.rdi + varianceOffset, 8), none),
   (address base 16, none, none), (address base 19, none, none)]

def smoothTrace (base : Word) (s : Cpu) : List Event :=
  [(address base 23, none, none), (address base 25, none, none), (address base 29, none, none),
   (address base 35, none, none), (address base 38, none, none),
   (address base 42, some (s.regs.rdi + smoothOffset, 8), none)]

def failureTail (base : Word) (s : Cpu) : List Event :=
  [(address base 102, none, none), (address base 107, some (s.regs.rsp, 8), none)]

def smoothSum (s : Cpu) : Word := basePeriod (inputs s).variance + (inputs s).smooth

def delayedSum (s : Cpu) : Word :=
  smoothSum s + if (inputs s).space = 2 then (inputs s).delay else 0

def delayPrefix (base : Word) : List Event :=
  [49, 51, 55].map (fun i => (address base i, none, none))

def delayedRoute (base : Word) (s : Cpu) : List Event :=
  [(address base 57, some (s.regs.rdi + delayOffset, 8), none)]

def delayTrace (base : Word) (s : Cpu) : List Event :=
  delayPrefix base ++ if (inputs s).space = 2 then delayedRoute base s ++ [(address base 64, none, none)]
    else []

def countTrace (base : Word) (s : Cpu) : List Event :=
  [(address base 66, some (s.regs.rdi + countOffset, 8), none), (address base 73, none, none)]

def backoffTrace (base : Word) : List Event :=
  [77, 79, 82, 85, 88, 91].map (fun i => (address base i, none, none))

def outputPeriod (s : Cpu) : Word := delayedSum s <<< backoff (inputs s).count

def successTail (base : Word) (s : Cpu) : List Event :=
  [(address base 94, none, none), (address base 96, none, some (s.regs.rdx, 8)),
   (address base 99, none, none), (address base 101, some (s.regs.rsp, 8), none)]

/-- The public schedule for valid packet spaces whose variance scaling fits. -/
def remainingTrace (base : Word) (s : Cpu) : List Event :=
  frontTrace base s ++ smoothTrace base s ++
    if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat then
      (address base 49, none, none) :: failureTail base s
    else if (delayedSum s).toNat < (smoothSum s).toNat then
      delayPrefix base ++ delayedRoute base s ++ (address base 64, none, none) :: failureTail base s
    else delayTrace base s ++ countTrace base s ++
      if 64 ≤ backoff (inputs s).count then (address base 77, none, none) :: failureTail base s
      else backoffTrace base ++
      if outputPeriod s >>> backoff (inputs s).count ≠ delayedSum s then
        (address base 94, none, none) :: failureTail base s
      else successTail base s

/-- The memory permissions and canonical addresses for connection field reads and the output. -/
def PeriodIO (s : Cpu) (readable : Word → Prop) : Prop :=
  (∀ offset ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (s.regs.rdi + offset) = true ∧
    ∀ i, i < 8 → readable (s.regs.rdi + offset + BitVec.ofNat 64 i)) ∧
  canonical s.regs.rdx = true

/-- Exact fetched execution for all valid packet spaces where variance scaling fits. -/
def ExpectedRemaining : Prop :=
  ∀ base s readable writable executable, Entry base s readable writable executable →
    PeriodIO s readable → (inputs s).space.toNat ≤ 2 → (inputs s).variance >>> (62 : Nat) = 0 →
    ∃ t, FetchedFull base s (remainingTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (remainingTrace base s).length ≤ 30

end Quic.PTOPeriodUncapped.X86_64
