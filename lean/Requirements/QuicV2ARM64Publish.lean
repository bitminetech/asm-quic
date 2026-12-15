import Requirements.QuicV2ARM64Reject

namespace Quic.V2.ARM64
open Arm64

def targetOutput (s : State) : Word := s.readReg64 (.gpr 21)
def firstValue (s : State) : Word := s.readReg64 (.gpr 22)
def secondValue (s : State) : Word := s.mem.read64 (s.sp + 120)
def nextCursor (s : State) : Word := s.mem.read64 (s.sp + 128) + s.mem.read64 (s.sp + 112)
def originalCursor (s : State) : Word := s.readReg64 (.gpr 19)

structure PublishEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 144
  running : s.status = .Running
  successful : s.readReg64 (.gpr 0) = 0
  actualCursor : nextCursor s ≠ 0
  stackAligned : s.spAligned = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  width : s.mem.canRead (s.sp + 112) 8 = true
  value : s.mem.canRead (s.sp + 120) 8 = true
  position : s.mem.canRead (s.sp + 128) 8 = true
  out0 : s.mem.canWrite (targetOutput s) 8 = true
  out8 : s.mem.canWrite (targetOutput s + 8) 8 = true
  out16 : s.mem.canWrite (targetOutput s + 16) 8 = true
  separate : Quic.Vget.Apart base (4 * words.length) (targetOutput s) 24

def publishTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  [(base + 144, none, none), (base + 148, some (s.sp + 112, 16), none),
   (base + 152, some (s.sp + 128, 8), none), (base + 156, none, none),
   (base + 160, none, none), (base + 172, none, none), (base + 176, none, none),
   (base + 180, none, some (targetOutput s, 16)),
   (base + 184, none, some (targetOutput s + 16, 8)), (base + 188, none, none),
   (base + 192, none, none)]

def publishMemory (s : State) : Memory :=
  ((s.mem.write64 (targetOutput s) (firstValue s)).write64
    (targetOutput s + 8) (secondValue s)).write64
    (targetOutput s + 16) (nextCursor s - originalCursor s)

def PublishExpected : Prop :=
  ∀ (base : Word) (s : State), PublishEntry base s →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (publishTrace base s) t ∧
      t.pc = base + 200 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 0) = 0 ∧ t.mem = publishMemory s

end Quic.V2.ARM64
