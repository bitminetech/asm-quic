import Proofs.QuicTPWriteRISCV64Header

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def sourceLog (b : Buffers) (off : Nat) :=
  headerLog b off ++ copyLog b 6 (b.connection+96) (off+4) 8

theorem sourceLength (b : Buffers) (off : Nat) : (sourceLog b off).length = 59 := by
  rw [sourceLog,List.length_append,copyLength]
  rfl

theorem Cursor.sourceID {m₀ : Bytes} (h : Cursor l a m (limits x) 338 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀) :
    ∃ t, Runs a (sourceLog a.b (limits x).length) s t ∧
      Scoped .linuxRV a.b (sourceLog a.b (limits x).length) ∧
      Cursor l a m (limits x ++ [12,0,15,8] ++ x.source) 386 t := by
  have len := limitsBound x
  have size := input.valid.source
  have fit : (limits x).length + 4 ≤ 88 := by omega
  obtain ⟨u,steps,c,src,count⟩ := h.header e fit
  have wire := FromBytes.borrow (d := 96) e.geometry (initial.compose c.data.stable)
    (by omega) input.source
  have ready : Cursor l a m (limits x ++ [12,0,15,8]) (moveBase 6) u := c
  obtain ⟨t,run,scope,d⟩ := ready.copyID e wire (by simp [size];omega) src (by rw [size];exact count)
  rw [List.length_append,size] at run scope
  exact ⟨t,steps.append run,(headerScope e fit).append scope,d⟩

end Quic.TPWrite.RISCV64
