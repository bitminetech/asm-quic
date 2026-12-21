import Proofs.QuicConnTellLookupSlot

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.StreamFree.Registered (written)
variable {i : Nat} {u : Bytes}

theorem arenaDelta (b : Buffers) : b.connection - b.arena = StreamFree.word b.layout.conn := by
  rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]

def pairSlots (p : Profile) (b : Buffers) (i : Nat) (slots : List (Nat × Address)) :=
  (sharedOffset p+16,StreamFree.word b.layout.conn)::(sharedOffset p+24,streamWord b i)::slots

theorem Installed.pair (bank : Installed p b m t ((sharedOffset p+24,streamWord b i)::slots))
    (g : Geometry p b) (fresh : VisitSpace p slots)
    (store : u = written t (scratchAt p b 16) (StreamFree.word b.layout.conn)) :
    Installed p b m u (pairSlots p b i slots) := by
  refine bank.push g (inputFit p) (by cases p <;> decide) ?_ store
  intro d hit
  rw [List.map_cons,List.mem_cons] at hit
  rcases hit with rfl|mem
  · simp
  · have := fresh d mem;omega

theorem Installed.triple (bank : Installed p b m t (pairSlots p b i slots))
    (g : Geometry p b) (fresh : VisitSpace p slots)
    (store : u = written t (scratchAt p b 32) (wordAt t b.reserve)) :
    Installed p b m u (visitSlots p b m i slots) := by
  have eq := sameWord g.reserveWord (v := b.reserve) (t := t) (m := m)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ (fun _ => bank.input g (by simp))
  rw [eq] at store
  refine bank.push g (reserveFit p) (by cases p <;> decide) ?_ store
  intro d hit
  simp only [pairSlots,List.map_cons,List.mem_cons] at hit
  rcases hit with rfl|rfl|mem
  · omega
  · omega
  · have := fresh d mem;omega

end Quic.ConnTell.Registered
