import Proofs.QuicOnOpenStreamRISCV64Connect
import Proofs.QuicOnOpenStreamData

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def header (a : Invocation) (s : RAMMachine) (off : Address) : Slot.Header :=
  ⟨mappedBytes (mapping a s) (a.b.state + off) 4,
    mappedBytes (mapping a s) (a.b.state + off + 4) 4⟩

theorem dword (a : Invocation) (s : RAMMachine) (v : Address) (fit : v.toNat + 4 ≤ 2^64) :
    mappedBytes (mapping a s) v 4 = BitVec.ofNat 32 (readLE (bytes a s) v.toNat 4) := by
  rw [← mapped_readLE a s v 4 fit]
  simp

theorem lookup_header (e : Loaded load a) (v : View (buffers a) (bytes a s) (original a)) :
    Slot.Registered.Agrees (lookupValues a.x) (inputs a.x (header a s)) := by
  apply (v.transfer e.geometry e.input).headers e.geometry
  intro off fit
  let ptr := a.b.state + off
  have ok : ptr.toNat + 8 ≤ 2^64 := fit
  have four : (ptr + 4).toNat = ptr.toNat + 4 := by
    rw [BitVec.toNat_add,show (4 : Address).toNat = 4 by rfl,Nat.mod_eq_of_lt (by omega)]
  change header a s off = rawHeader (bytes a s) ptr
  unfold header rawHeader
  rw [dword a s ptr (by omega),dword a s (ptr+4) (by omega),four]

theorem lookup_words (e : Loaded load a) (v : View (buffers a) (bytes a s) (original a)) :
    mappedBytes (mapping a s) (a.b.state + 912) 8 = 1480 ∧
    mappedBytes (mapping a s) (a.b.state + 920) 8 = BitVec.ofNat 64 a.x.connections ∧
    mappedBytes (mapping a s) (a.b.event + 16) 8 = a.x.handle := by
  have agree := v.transfer e.geometry e.input
  have total : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
  have size : 1480 + a.x.connections * 2520 < a.b.extent := agree.size
  have fit0 : (a.b.state + 912).toNat + 8 ≤ 2^64 := by
    rw [BitVec.toNat_add,show (912 : Address).toNat = 912 by rfl]
    omega
  have fit1 : (a.b.state + 920).toNat + 8 ≤ 2^64 := by
    rw [BitVec.toNat_add,show (920 : Address).toNat = 920 by rfl]
    omega
  have fit2 : (a.b.event + 16).toNat + 8 ≤ 2^64 := subvalid e.geometry.event e.geometry.handle
  rw [mappedWord (a := a) (s := s) fit0 rfl,
      mappedWord (a := a) (s := s) fit1 rfl,
      mappedWord (a := a) (s := s) fit2 rfl]
  exact ⟨(agree.fields e.geometry).1,(agree.fields e.geometry).2,agree.handle e.geometry⟩

end Quic.OnOpenStream.RISCV64
