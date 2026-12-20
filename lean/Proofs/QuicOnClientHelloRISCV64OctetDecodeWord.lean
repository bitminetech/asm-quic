import Proofs.QuicOnClientHelloRISCV64OctetBack

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

def decodeLog (k : ByteField) (b : Buffers) (cur : Address) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) (Sum (List Quic.Rd8.TraceEvent) α))) :=
  (prepareLog k b cur).map Observation.step ++
  (invokeLog k b).map Observation.step ++ [.nested .rd8 (.inr (.inl (wordLog b)))]

theorem decodeByte (k : ByteField) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur)
    (input : Span a.b (bytes a s) cur (hi::xs))
    {n : Nat} (value : Rd8.reference 1 hi = some n) :
    ∃ t, Route engine .linuxRV a.b (Quic.OnClientHello.RISCV64.decodedChildren a (decodedChildren a rest))
      (decodeLog k a.b cur rest.Log) s t ∧ Back l a k s t cur n := by
  obtain ⟨u,pre,atEntry⟩ :=
    arrive k e (Quic.OnClientHello.RISCV64.decodedChildren a (decodedChildren a rest)) p0 sp start input
  obtain ⟨t,post,back⟩ := atEntry.execute e z rest value
  exact ⟨t,pre.append post,back⟩

end Quic.OnClientHello.RISCV64.Octet
