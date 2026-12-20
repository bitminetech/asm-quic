import Proofs.QuicFramesOutLastSpace
import Proofs.QuicFramesOutRISCV64Clear
import Proofs.QuicFramesOutRISCV64Last
import Proofs.QuicFramesOutRISCV64Returned

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)

theorem Emitted.next {i j : Nat} {t : RAMMachine} (h : Emitted l a s i)
    (mem : t.mem = s.mem) (go : Active l a t j (closeWire a.b (bytes a a.initial)).length) :
    Emitted l a t j := by
  refine ⟨go,h.2.1,?_⟩
  rw [bytes_mem_congr (a := a) mem]
  exact h.2.2

theorem Emitted.word {i : Nat} (e : Loaded l a) (h : Emitted l a s i)
    {v : Address} (hit : inside a.b.state v 8) :
    wordAt (bytes a s) v = wordAt (bytes a a.initial) v := by
  obtain ⟨_,fit,m,bank,wrote⟩ := h
  exact bank.afterWire e.geometry fit wrote hit

def closeExit (b : Buffers) := if finalSpace b then 460 else 970
def clearTrace (b : Buffers) := if finalSpace b then clearLog b else []

theorem clearLast (e : Loaded l a) (c : Children RAMMachine)
    (hp : a.b.phase = 3) (ready : ¬ deferClose a.b)
    (h : Emitted l a s (closeExit a.b)) :
    ∃ t, Route engine .linuxRV a.b c ((clearTrace a.b).map Observation.step) s t ∧
      Live l a t 970 (result a) := by
  have pending : a.b.flags &&& 512 ≠ 0 := fun bad => ready (.inl bad)
  have fit : 24 ≤ 1184 - a.b.start := Nat.le_of_not_lt (fun bad => ready (.inr bad))
  have live := h.live e
  rw [closeExit] at live
  rw [clearTrace,result,lastResult hp pending fit]
  by_cases last : finalSpace a.b = true
  · rw [if_pos last] at live
    rw [if_pos last,if_pos last]
    obtain ⟨go,m,bank,data⟩ := live
    obtain ⟨t,path,step,updated⟩ := clearControl e go bank (flags := a.b.flags) data.flags
    exact ⟨t,.block path (clearScope e),step,_,updated,
      data.store e.geometry .flags (a.b.flags &&& ~~~512) (by simp)⟩
  · rw [if_neg last] at live
    rw [if_neg last,if_neg last]
    exact ⟨s,.block (.nil s) Scoped.empty,live⟩

theorem finalApplication (e : Loaded l a) (c : Children RAMMachine)
    (h : Emitted l a s 384) (app : a.b.space = 2) :
    ∃ t, Route engine .linuxRV a.b c ((final2Log a.b).map Observation.step) s t ∧
      Emitted l a t (closeExit a.b) := by
  obtain ⟨t,path,mem,go⟩ := final2Guard e h.1
  rw [if_pos app] at go
  rw [closeExit,finalApp app,if_pos rfl]
  exact ⟨t,.block path (final2Scope e),h.next mem go⟩

end Quic.FramesOut.RISCV64
