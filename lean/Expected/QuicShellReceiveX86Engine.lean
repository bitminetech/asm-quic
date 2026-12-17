import Expected.QuicShellReceivePlan
import Expected.QuicShellReceiveX86Decoder

namespace Quic.ShellUDP.Receive.X86_64
open X86
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

def width (r : Routine) (a : Profile) (off : Nat) : Nat :=
  let m := image r a
  ((m.offsets ++ [m.code.length]).find? (off < ·) |>.getD off) - off

def fetch (s : Cpu) (n : Nat) : Option Decoded :=
  decode ((List.range n).map fun j => UInt8.ofBitVec (s.mem.read (plus s.rip j)))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := plus s.rip i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .jmp (.indirect (.mem ea)) => [(.read,ea.addr s nr,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

def advance (r : Routine) (a : Profile) (p : Key) (s : Cpu) : Option (Move Cpu) := do
  guard s.ms.isNone
  if platform a != .linux && s.rip == p.api 0 then return .native none .first
  if s.rip == (image r a).adapter + p.slide then
    return .native none .adapter
  let n := if (image r a).imports.any (fun t => t.thunk+p.slide == s.rip) then 6
           else width r a (s.rip-p.entry).toNat
  match ← fetch s n with
  | .ordinary i => return .cpu (observe s i) (X86.step i s)
  | .syscall =>
    guard (platform a == .linux)
    return .native (some ⟨s.rip,2,[]⟩) .kernel

end Quic.ShellUDP.Receive.X86_64
