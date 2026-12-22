import Proofs.QuicInitialDeriveARM64ExtractChild
import Proofs.QuicInitialDeriveARM64Launch

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)

theorem ExtractCode.area (e : Entry os base s) (r : ExtractCode os base s) :
    Extract.Area (hmacPC (win os) base) (spot s 688) (spot s 1600) := by
  refine ⟨stackSlice e.stack (by decide) (by decide) (by decide),?_,e.stack.mod8 (by decide) (by decide),
    (plus _ 688 912).symm,r.shaExtent,?_⟩
  · change (atByte (bottom s) 1600).toNat + 32 ≤ 2^64
    rw [e.stack.index (by decide)]
    have := e.stack.fits
    omega
  · intro p hit
    have sep := e.off.mp (r.shaFree p hit).1
    exact ⟨fun g => sep (inStack e.stack (by decide) _ g),fun g => sep (inStack e.stack (by decide) _ g)⟩

theorem Entry.index (e : Entry os base s) (hit : within (bottom s) 1904 a) :
    ∃ i, i+1 ≤ 1904 ∧ a = spot s i := by
  unfold within at hit
  refine ⟨a.toNat-(bottom s).toNat,by omega,?_⟩
  rw [← BitVec.toNat_inj]
  unfold spot
  rw [e.stack.index (by omega)]
  omega

theorem Local.access (e : Entry os base s) (h : Local s m) :
    Extract.AccessOK (spot s 688) (spot s 1600) m := by
  constructor
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index (inStack e.stack (by decide) _ ha)
    exact h.read e fit
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index (inStack e.stack (by decide) _ ha)
    exact h.permit e fit
  · intro a ha
    obtain ⟨i,fit,rfl⟩ := e.index (inStack e.stack (by decide) _ ha)
    exact h.permit e fit

theorem Local.loaded (e : ExtractCode os base s) (h : Local s m)
    (r : Crypto.HMACSHA256.Routine) (mem : r ∈ localBodies) :
    (programAt r (routineAddress (hmacPC (win os) base) r)).CodeLoaded m := by
  obtain ⟨_,loaded,sep⟩ := e.crypto r mem
  apply codeLoaded_of_cells loaded
  intro i hi
  simp only [programAt,List.length_map,Array.length_toList] at hi
  exact h.unchanged _ (sep i hi).1

theorem Local.bodies (e : ExtractCode os base s) (h : Local s t.mem) :
    EntryCode (hmacPC (win os) base) t := by
  refine ⟨h.loaded e entry (List.mem_cons_self ..),
    h.loaded e key (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    h.loaded e Crypto.HMACSHA256.ARM64.finish (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),?_⟩
  apply codeLoaded_of_cells e.shaLoaded
  intro i hi
  rw [program_code_length] at hi
  exact h.unchanged _ (e.shaFree _ (inside e.shaExtent hi)).1

theorem prepared (e : Entry os base s) (r : ExtractCode os base s) (h : ForExtract os base s t) :
    Extract.Prepared (hmacPC (win os) base) (spot s 688) (spot s 1600) t
      salt (input (pointers base s) (count s) s.mem.read8) := by
  have loaded := h.fixed.loaded r extract (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  refine ⟨r.area e,h.fixed.access e,h.live,loaded,h.fixed.bodies r,h.pc,?_,?_,?_,?_,h.out,
    by decide,?_,?_,?_,?_⟩
  · exact h.sp.trans ((workSpot s).trans (plus _ 688 816).symm)
  · exact h.key.trans (plus _ 688 816).symm
  · exact h.msg.trans (plus _ 688 864).symm
  · exact h.scratch.trans (plus _ 688 976).symm
  · rw [inputSize];exact e.length
  · rw [show atByte (spot s 688) 816 = spot s 1504 from plus _ _ _]
    exact h.keyBytes.encoded
  · rw [show atByte (spot s 688) 864 = spot s 1552 from plus _ _ _]
    exact h.msgBytes.encoded
  · rw [show atByte (spot s 688) 976 = spot s 1664 from plus _ _ _]
    exact h.size

#print axioms prepared
end Quic.InitialDerive.ARM64
