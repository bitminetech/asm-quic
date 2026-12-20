import Proofs.QuicOnClientHelloRISCV64Reload

noncomputable section
namespace Quic.OnClientHello.RISCV64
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

def fieldLog (k : Field) (b : Buffers) (cur : Address) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) α)) :=
  decodeLog k b cur α ++ (reloadLog k b).map Observation.step

theorem readField (k : Field) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur) (two : HasWord s 13 2)
    (input : Span a.b (bytes a s) cur (hi::lo::xs))
    {n : Nat} (value : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (fieldLog k a.b cur rest.Log) s t ∧ Reloaded l a k s t cur n := by
  obtain ⟨u,pre,back⟩ := decodeWord k e z rest p0 sp start two input value
  obtain ⟨t,post,done⟩ := back.reload e (decodedChildren a rest)
  exact ⟨t,pre.append post,done⟩

theorem keptBank {m t : Bytes} (change : DecoderChange .linuxRV a.b m t)
    (h : Saved .linuxRV a.b m (saved a.initial)) :
    Saved .linuxRV a.b t (saved a.initial) := by
  constructor
  intro i v mem
  have fit : i + 8 ≤ frame .linuxRV ∧ (i + 8 ≤ decoderOffset .linuxRV ∨ decoderEnd .linuxRV ≤ i) := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      decide
  rw [change.word i fit.1 fit.2,h.value i v mem]

theorem Reloaded.exit {origin : RAMMachine} {cur : Address} {n prev : Nat} {k : Field}
    (h : Reloaded l a k origin s cur n) (start : ExitAt l a origin prev) :
    ExitAt l a s (cursorOffset k + 6) := by
  exact ⟨h.pc,h.sp,
    keptBank h.reply.changed start.bank⟩

end Quic.OnClientHello.RISCV64
