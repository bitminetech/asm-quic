import Expected.QuicSetLossTimerRFCX86_64Decode

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map (fun n => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 n)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

inductive Fetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {trace : List Event}
      (running : s.ms = none) (fetchInstruction : fetch base s = some instruction)
      (remaining : Fetched base (step instruction s) trace t) :
      Fetched base s (observe instruction s :: trace) t

def canProbe (s : Cpu) : Prop :=
  s.regs.r12 = 0xffffffffffffffff#64 ∧
    s.mem.readSize .q (s.regs.r13 + 488) = 0 ∧
    s.mem.readSize .q (s.regs.rbx + 16) = 0 ∧
    (s.mem.readSize .q (s.regs.rbx + 72) &&& 8#64) = 0 ∧
    s.mem.readSize .q (s.regs.rbx + 856) = 0xffffffffffffffff#64

instance (s : Cpu) : Decidable (canProbe s) := by unfold canProbe; infer_instance

def antiEvents (base : Val) (s : Cpu) : List Event :=
  [(base + 308, none, none), (base + 312, none, none)] ++
  if s.regs.r12 ≠ 0xffffffffffffffff#64 then [] else
  [(base + 314, some (s.regs.r13 + 488, 8), none), (base + 322, none, none)] ++
  if s.mem.readSize .q (s.regs.r13 + 488) ≠ 0 then [] else
  [(base + 324, some (s.regs.rbx + 16, 8), none), (base + 329, none, none)] ++
  if s.mem.readSize .q (s.regs.rbx + 16) ≠ 0 then [] else
  [(base + 331, some (s.regs.rbx + 72, 8), none), (base + 339, none, none)] ++
  if (s.mem.readSize .q (s.regs.rbx + 72) &&& 8#64) ≠ 0 then [] else
  [(base + 341, some (s.regs.rbx + 856, 8), none), (base + 349, none, none)]

def AntiGateExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 308 →
    memoryImage base s.mem = image → canonical (base + 422) = true →
    ∃ t, Fetched base s (antiEvents base s) t ∧
      t.rip = base + (if canProbe s then 351 else 422) ∧ t.ms = none ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
