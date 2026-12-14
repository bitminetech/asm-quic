import Expected.QuicTPIntX86_64Call
import Expected.QuicSetLossTimerRFCPath

namespace Quic.TPInt.X86_64
open X86
open Quic.SetLossTimer.RFC9002 (Prefix First)

def advance (base : Val) (s : Cpu) : Option Cpu := do
  let op ← if (s.rip-base).toNat < 318 then
      (fetch base s).bind fun d => match d with
        | .instruction i => some i
        | .undefined => none
    else if (s.rip-widthBase base).toNat < 64 then widthFetch (widthBase base) s
    else Quic.Vput.X86_64.fetch (writerBase base) s
  return step op s

def Away (base ret : Val) : Prop :=
  318 ≤ (ret-base).toNat ∧ 64 ≤ (ret-widthBase base).toNat ∧ 128 ≤ (ret-writerBase base).toNat

def Returned (base : Val) (s t : Cpu) : Prop :=
  First (advance base) (fun u => u.rip = s.mem.readSize .q s.regs.rsp) s t

end Quic.TPInt.X86_64
