import Proofs.QuicPacketBuildPutArea

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subvalid wordAt)

variable {p : Profile} {b : Buffers} {j : VarField} {m t u : Bytes}
    {slots : List (Nat × Address)}

def putSlots (p : Profile) (b : Buffers) (j : VarField) (slots : List (Nat × Address)) :=
  (bodyStart p,(j.number b).toBitVec)::slots

theorem Installed.stageField (bank : Installed p b m t slots) (g : Geometry p b)
    (fresh : ∀ d ∈ slots.map Prod.fst, bodyStart p + 8 ≤ d ∨ d+8 ≤ bodyStart p)
    (store : u = Quic.StreamFree.Registered.written t (VarField.input p b) (j.number b).toBitVec) :
    Installed p b m u (putSlots p b j slots) :=
  bank.push (i := bodyStart p) g (by cases p <;> decide) (by cases p <;> decide)
    fresh store

theorem Installed.stagedValue (bank : Installed p b m t (putSlots p b j slots)) :
    wordAt t (VarField.input p b) = (j.number b).toBitVec := bank.value _ _ (.head _)

theorem Installed.stagedCap (bank : Installed p b m t (putSlots p b j slots))
    (hit : (bodyStart p+8,(8 : Address)) ∈ slots) :
    wordAt t (VarField.cap p b) = 8 := bank.value _ _ (List.mem_cons_of_mem _ hit)

end Quic.PacketBuild.Registered
