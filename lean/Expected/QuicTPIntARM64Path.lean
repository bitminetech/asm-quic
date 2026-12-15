import Expected.QuicTPIntARM64Bounds
import Expected.QuicSetLossTimerRFCPath

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)
open Quic.SetLossTimer.RFC9002 (Prefix First)

def advance (s : State) : Option State := do
  let i ← (Program.ofWords 0 [] [] noSyscalls).fetchMem s.mem s.pc
  return (Program.ofWords 0 [] [] noSyscalls).evalInst i s

def Away (base ret : Word) : Prop :=
  400 ≤ (ret-base).toNat ∧ 76 ≤ (ret-widthBase base).toNat ∧ 128 ≤ (ret-writerBase base).toNat

def Returned (s t : State) : Prop := First advance (fun u => u.pc = ptr s 30) s t

end Quic.TPInt.ARM64
