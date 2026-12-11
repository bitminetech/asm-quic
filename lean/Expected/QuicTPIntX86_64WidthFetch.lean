import Expected.QuicTPIntX86_64Width

namespace Quic.TPInt.X86_64

open X86

def widthFetch (base : Val) (s : Cpu) : Option Instr :=
  Quic.Vlen.X86_64.decode ((widthImage base s.mem).drop ((s.rip - base).toNat))

def widthRun (base : Val) : Nat → Cpu → Option (Cpu × List Val)
  | 0, s => some (s, [])
  | n+1, s => do
    if s.ms.isSome then none else
      let op ← widthFetch base s
      let (t, trace) ← widthRun base n (step op s)
      return (t, s.rip :: trace)

def WidthFetchExpected : Prop :=
  ∀ base s, Quic.Vlen.X86_64.Entry base s →
    widthImage base s.mem = Quic.Vlen.X86_64.bytes →
    widthRun base (Quic.Vlen.X86_64.fuel s) s =
      some (Quic.Vlen.X86_64.final base s, (Quic.Vlen.X86_64.observations base s).1)

end Quic.TPInt.X86_64
