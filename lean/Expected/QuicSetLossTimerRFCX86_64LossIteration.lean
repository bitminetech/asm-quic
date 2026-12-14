import Expected.QuicSetLossTimerRFCX86_64LossRead

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)

inductive LinkedFetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : LinkedFetched base s [] s
  | timer {s u t : Cpu} {head tail : List Event} :
      Fetched base s head u → LinkedFetched base u tail t → LinkedFetched base s (head ++ tail) t
  | space {s u t : Cpu} {head tail : List Event} :
      Quic.Space.X86_64.Fetched (spaceBase base) s head u → LinkedFetched base u tail t →
        LinkedFetched base s (head ++ tail) t

def lookupStores (base : Val) (s : Cpu) : List (Val × Val) :=
  [(s.regs.rsp, s.regs.rbp), (s.regs.rsp - 8, lookupAt base false 21),
   (s.regs.rsp + 8, Quic.Space.Registered.result s.regs.rbp)]

def afterLookup (base : Val) (s : Cpu) : Mem :=
  (lookupStores base s).foldl (fun m (p, v) => m.writeSize .q p v) s.mem

def lossAddress (s : Cpu) : Val :=
  s.regs.rbx + Quic.Space.Registered.result s.regs.rbp + spaceLossOffset

structure LossIterationEntry (base : Val) (s : Cpu) extends LookupEntry base false s where
  lossFrame : apart (lossAddress s) 8 (s.regs.rsp - 8) 24
  branch : canonical (base + 69) = true
  again : canonical (base + 27) = true

def LossIterationExpected : Prop :=
  ∀ base s, LossIterationEntry base s →
    let loss := s.mem.readSize .q (lossAddress s)
    ∃ trace t, LinkedFetched base s trace t ∧
      trace.length = (if loss.toNat < s.regs.r12.toNat then 20 else 19) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = earlier loss s.regs.r12 ∧ t.mem = afterLookup base s

end Quic.SetLossTimer.RFC9002.X86_64
