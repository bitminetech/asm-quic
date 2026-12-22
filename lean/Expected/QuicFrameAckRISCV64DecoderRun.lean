import Expected.QuicFrameAckRISCV64DecoderLease
import Expected.QuicV3RISCV64State
import Expected.QuicV3RISCV64Targets

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

open Quic.Slot.Registered (Obs)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {j : TripleSite} {i : Nat}

def decoderRun (s t : RAMMachine) :=
  SetLossTimer.RFC9002.First V3.RVBody.advance (fun t => t.regs.get? .PC = s.regs.get? .x1) s t

def decoderWitness (a : Invocation) (s t : RAMMachine) (es : List Obs) :=
  ∃ (j : TripleSite) (i : Nat) (k : V3.RVBody.Call),
    k.g.s = s ∧ k.g.d.a = j.args .linuxRV a.b i ∧
    k.g.d.l = a.calls (j.call.index .linuxRV) ∧
    k.g.physical = a.physical ∧ V3.Witness (V3.RVBody.model) k t es

def decoderChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum (List Obs) rest.Log
  run c s t := match c with
    | .triple => decoderRun s t
    | _ => rest.run c s t
  witness c s t e := match c,e with
    | .triple,.inl es => decoderWitness a s t es
    | .triple,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness c s t es

def decoderTrace (a : Invocation) (j : TripleSite) (i : Nat) (wire : Wire) :=
  V3.trace V3.RVBody.blocks (j.args .linuxRV a.b i) (tags 3 wire)

end Quic.FrameAck.RISCV64
