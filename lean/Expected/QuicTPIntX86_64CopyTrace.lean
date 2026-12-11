import Expected.QuicTPIntX86_64Copy
import Models.QuicVputX86_64

namespace Quic.TPInt.X86_64
open X86

abbrev Observation := Quic.Vput.X86_64.Observation

def observeWrapper (s : Cpu) (i : Instr) : List Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  .fetch s.rip ::
    match i.op with
    | .mov .q _ (.mem a) => [.read (a.addr s next) 8]
    | .mov .q (.mem a) _ => [.write (a.addr s next) 8]
    | .push .q _ | .call _ => [.write (s.regs.rsp-8) 8]
    | .pop .q _ => [.read s.regs.rsp 8]
    | .ret => [.read s.regs.rsp 8,.returnTo (s.mem.readSize .q s.regs.rsp)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [.read s.regs.rsi 1,.write s.regs.rdi 1]
    | _ => []

inductive AddressFetched (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : AddressFetched base s [] s
  | next {s t : Cpu} {i : Instr} {events : List Observation} (live : s.ms = none)
      (decoded : fetch base s = some (.instruction i)) (tail : AddressFetched base (step i s) events t) :
      AddressFetched base s (observeWrapper s i ++ events) t

def copyEvents (pc src dst : Val) : Nat → List Observation
  | 0 => [.fetch pc]
  | n+1 => [.fetch pc,.read src 1,.write dst 1] ++ copyEvents pc (src+1) (dst+1) n

def CopyTraceExpected : Prop :=
  ∀ base off n s, off ∈ byteCopySites →
    s.rip = address base off → s.ms = none → s.flags.df = false →
    memoryImage base s.mem = bytes → n < 2^64 → s.regs.rcx = BitVec.ofNat 64 n →
    apart base 318 s.regs.rdi n →
    ∀ t, Fetched base s (List.replicate (n+1) (address base off)) t →
      AddressFetched base s (copyEvents s.rip s.regs.rsi s.regs.rdi n) t

end Quic.TPInt.X86_64
