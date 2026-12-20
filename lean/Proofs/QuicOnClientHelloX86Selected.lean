import Proofs.QuicOnClientHelloX86SelectionSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)

structure Selected (a : Invocation os) (s : Cpu) (mark : Address) (payload : Wire) (choice : Selection) : Prop where
  exit : ExitAt a s 2419
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  data : ∃ tail, Span a.b (bytes s.mem) mark (payload ++ tail)
  conn : s.regs.rbx = a.b.connection
  tls : s.regs.rbp = a.b.tls
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = keyWord a.b choice
  group : s.regs.r12 = groupWord choice
  length : s.regs.r13 = lengthWord choice
  params : wordAt (bytes s.mem) (cell os.profile a.b 80) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 88) = endOf mark payload

def GroupResult (a : Invocation os) (s : Cpu) (mark : Address) (payload : Wire) : Except Nat Selection → Prop
  | .error code => Rejected a s code
  | .ok choice => Selected a s mark payload choice

end Quic.OnClientHello.X86_64
