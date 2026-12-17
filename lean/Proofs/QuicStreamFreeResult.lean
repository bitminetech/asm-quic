import Proofs.QuicStreamFreeRelease
import Proofs.QuicStreamDropRxView

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree (after)
open Quic.StreamDropRx (viewHeap viewAfter)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in)

variable {p : Buffers} {mem m out : Bytes} {prof : Profile}

structure Updated (p : Buffers) (before result final : Bytes) : Prop where
  view : View p result final
  outside : ∀ v : Address, ¬ p.stateRegion.Contains v → result v.toNat = before v.toNat

theorem Updated.word {final : Bytes} (h : Updated p mem out final) (g : Geometry prof p)
    {v : Address} (fit : HeapFree.Registered.inside (p.stackRead prof) v 8) :
    wordAt out v = wordAt mem v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have loc := offset_in g.stackValid fit hi
  have keep := h.outside _ (fun hit => g.stateApart _ List.mem_cons_self _ hit loc)
  have valid : v.toNat + 8 ≤ 2^64 := subvalid g.stackValid fit
  have eq : (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [eq] at keep
  exact keep

theorem heap_updated {q : HeapFree.Registered.Buffers}
    (state : q.state = p.state) (extent : q.extent = p.extent)
    {off : Nat} (word : HeapFree.Registered.offsetWord mem q = off)
    (h : Heap m q.extent) (same : ∀ i < q.extent, HeapFree.Registered.stateBytes mem q i = m i)
    (result : out = HeapFree.Registered.outputBytes mem q (viewHeap h same)) :
    Updated p mem out (after h off) := by
  rw [result]
  constructor
  · intro i hi
    unfold stateBytes HeapFree.Registered.outputBytes
    rw [word,state,if_pos ⟨Nat.le_add_right _ _,by omega⟩,Nat.add_sub_cancel_left]
    exact viewAfter h same off i (by omega)
  · intro v away
    unfold HeapFree.Registered.outputBytes
    rw [if_neg]
    rw [state,extent]
    exact away

end Quic.StreamFree.Registered
