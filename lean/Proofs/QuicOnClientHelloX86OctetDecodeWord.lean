import Proofs.QuicOnClientHelloX86OctetBack

namespace Quic.OnClientHello.X86_64.Octet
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

def decodeLog (k : ByteField) (p : Profile) (b : Buffers) (cur : Address) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) (Sum (List Quic.Rd8.TraceEvent) α))) :=
  (prepareLog k p b cur).map Observation.step ++
  (invokeLog k p b).map Observation.step ++ [.nested .rd8 (.inr (.inl (wordLog p b)))]

theorem decodeByte (k : ByteField) (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.ms = none) (sp : s.regs.rsp = a.b.fp os.profile)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : s.regs.rdi = cur)
    (df : s.flags.df = false)
    (input : Span a.b (bytes s.mem) cur (hi::xs))
    {n : Nat} (value : Rd8.reference 1 hi = some n) :
    ∃ t, Route engine os.profile a.b (Quic.OnClientHello.X86_64.decodedChildren a (decodedChildren a rest))
      (decodeLog k os.profile a.b cur rest.Log) s t ∧ Back a k s t cur n := by
  obtain ⟨u,pre,atEntry⟩ :=
    arrive k e z (Quic.OnClientHello.X86_64.decodedChildren a (decodedChildren a rest)) f live sp pc start input
  obtain ⟨t,post,back⟩ := atEntry.execute e z rest df value
  exact ⟨t,pre.append post,back⟩

end Quic.OnClientHello.X86_64.Octet
