import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt)

variable {prof : Profile} {p : Buffers} {mem out : Bytes}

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

end Quic.StreamNew.Registered
