import Arm64.Trusted.ISA.Semantics
import Expected.QuicShellFcntlPlan

namespace Quic.ShellFcntl.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Load)
open Arm64

def reg (s : State) (i : BitVec 5) := s.regs.read i

def observe (s : State) (i : Instr) : Event :=
  ⟨s.pc,4,match i with
    | .stp .W64 _ _ (.PreIndex r off) => [(.write,s.readReg64 r + off,16)]
    | .ldp .W64 _ _ _ (.PostIndex r _) => [(.read,s.readReg64 r,16)]
    | .ldr _ width _ _ (.Offset r off) => [(.read,s.readReg64 r + off,width.bytes)]
    | .str width _ (.Offset r off) => [(.write,s.readReg64 r + off,width.bytes)]
    | _ => []⟩

def words (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length/4)).map fun i =>
    bs[4*i+3]!.toBitVec ++ bs[4*i+2]!.toBitVec ++
      bs[4*i+1]!.toBitVec ++ bs[4*i]!.toBitVec

def prog (p : Key) := Program.ofWords p.entry (words (image .arm).code)

def engine (p : Key) : Engine State where
  pc := State.pc
  step s :=
    match s.status with
    | .Running => do
      let i ← (prog p).fetchMem s.mem s.pc
      pure (observe s i,(prog p).evalInst i s)
    | _ => none

end Quic.ShellFcntl.ARM64
