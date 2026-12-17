import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt)

variable {prof : Profile} {p : Buffers} {mem out m : Bytes} {l : Layout}


def afterAlloc (l : Layout) (m : Bytes) :=
  match selected l m with
  | none => m
  | some d => reserve l m (d / StreamAt.stride)

theorem View.afterAlloc (view : View p mem m) (g : Geometry prof p)
    (room : Room p l) (align : p.sp.toNat % 8 = 0)
    (eq : out = AllocSlot.Registered.referenceBytes mem (key prof p l (selected l m))) :
    View p out (Registered.afterAlloc l m) := by
  rw [eq,Registered.afterAlloc]
  cases found : selected l m with
  | none => exact view
  | some d =>
    obtain ⟨i,rfl,ok,_⟩ := first found
    dsimp only
    rw [Nat.mul_div_cancel _ (by decide : 0 < StreamAt.stride)]
    exact view.reserved g room align ok

theorem unchanged_stack (g : Geometry prof p) (room : Room p l)
    (outside : ∀ i, ¬ AllocSlot.Registered.Changed (key prof p l (selected l m)) i → out i = mem i)
    {v : Address} (sep : (Region.mk (outCell prof p) 8).Disjoint ⟨v,8⟩)
    (fit : inside (p.stackRead prof) v 8) :
    wordAt out v = wordAt mem v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have loc := offset_in g.stackValid fit hi

  have valid : v.toNat + 8 ≤ 2^64 := subvalid g.stackValid fit
  have eq : (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have av : (Region.mk v 8).Contains (v + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    simp only [eq]
    omega
  have keep := outside _ (g.allocOutside room _ (fun hit => g.stateApart _ List.mem_cons_self _ hit loc)
    (fun hit => sep _ hit av))
  rw [eq] at keep
  exact keep

end Quic.StreamNew.Registered
