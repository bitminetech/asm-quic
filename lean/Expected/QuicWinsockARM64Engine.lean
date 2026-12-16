import Arm64.Trusted.ISA.Semantics
import Expected.QuicWinsockPlan

namespace Quic.Winsock.ARM64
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

def prog (k : Service) (p : Key) := Program.ofWords p.entry (words (image .arm k).code)

def engine (k : Service) (p : Key) : Engine State where
  pc := State.pc
  step s :=
    match s.status with
    | .Running => do
      let i ← (prog k p).fetchMem s.mem s.pc
      pure (observe s i,(prog k p).evalInst i s)
    | _ => none

end Quic.Winsock.ARM64
