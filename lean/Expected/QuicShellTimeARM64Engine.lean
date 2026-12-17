import Expected.QuicShellTimePlan
import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellTime.ARM64
open Arm64
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

def reg (s : State) (i : BitVec 5) := s.regs.read i

def observe (s : State) (i : Instr) : Event :=
  ⟨s.pc,4,match i with
    | .stp .W64 _ _ (.PreIndex r off)
    | .stp .W64 _ _ (.Offset r off) => [(.write,s.readReg64 r + off,16)]
    | .ldp .W64 _ _ _ (.Offset r off) => [(.read,s.readReg64 r + off,16)]
    | .ldp .W64 _ _ _ (.PostIndex r _) => [(.read,s.readReg64 r,16)]
    | .ldr _ width _ _ (.Offset r off) => [(.read,s.readReg64 r + off,width.bytes)]
    | .str width _ (.Offset r off) => [(.write,s.readReg64 r + off,width.bytes)]
    | _ => []⟩

def words (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length/4)).map fun i =>
    bs[4*i+3]!.toBitVec ++ bs[4*i+2]!.toBitVec ++
      bs[4*i+1]!.toBitVec ++ bs[4*i]!.toBitVec

def prog (r : Routine) (a : Profile) (p : Key) := Program.ofWords p.entry (words (image r a).code)

def advance (r : Routine) (a : Profile) (p : Key) (s : State) : Option (Move State) := do
  match s.status with
  | .Running =>
    if platform a != .linux && s.pc == p.api 0 then return .native none .first
    if platform a != .linux && s.pc == p.api 1 then return .native none .second
    if platform a == .windows && s.pc == (image r a).counter + p.slide then
      return .native none .counter
    let i ← (prog r a p).fetchMem s.mem s.pc
    match i with
    | .system false 0 =>
      guard (platform a == .linux)
      return .native (some (observe s i)) .kernel
    | _ => return .cpu (observe s i) ((prog r a p).evalInst i s)
  | _ => none

end Quic.ShellTime.ARM64
