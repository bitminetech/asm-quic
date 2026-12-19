import Proofs.QuicTPWriteARM64Header

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def sourceLog (b : Buffers) (off : Nat) :=
  headerLog b off ++ copyLog b 6 (b.connection+96) (off+4) 8

theorem sourceLength (b : Buffers) (off : Nat) : (sourceLog b off).length = 42 := by
  rw [sourceLog,List.length_append,copyLength]
  rfl

theorem Cursor.sourceID {m₀ : Bytes} (h : Cursor a m (limits x) 504 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀) :
    ∃ t, Runs a (sourceLog a.b (limits x).length) s t ∧
      Scoped os.profile a.b (sourceLog a.b (limits x).length) ∧
      Cursor a m (limits x ++ [12,0,15,8] ++ x.source) 560 t := by
  have len := limitsBound x
  have size := input.valid.source
  have fit : (limits x).length + 4 ≤ 88 := by omega
  obtain ⟨u,steps,c,src,count⟩ := h.header e fit
  have wire := FromBytes.borrow (d := 96) e.geometry (initial.compose c.data.stable)
    (by omega) input.source
  have ready : Cursor a m (limits x ++ [12,0,15,8]) (moveBase 6) u := c
  obtain ⟨t,run,scope,d⟩ := ready.copyID e wire (by simp [size];omega) src (by rw [size];exact count)
  rw [List.length_append,size] at run scope
  exact ⟨t,steps.append run,(headerScope e fit).append scope,d⟩

end Quic.TPWrite.ARM64
