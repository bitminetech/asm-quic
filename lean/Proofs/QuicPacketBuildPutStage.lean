import Proofs.QuicPacketBuildPutSlots

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)

variable {p : Profile} {b : Buffers} {m t u v w : Bytes} {j : VarField}
    {xs : List (Nat × Address)} {dst : Address}

def putRoom (p : Profile) (xs : List (Nat × Address)) :=
  ∀ d ∈ xs.map Prod.fst, bodyStart p + 40 ≤ d ∨ d + 8 ≤ bodyStart p

def putSaved (p : Profile) (dst : Address) (xs : List (Nat × Address)) :=
  (bodyStart p + 32,dst)::(bodyStart p + 8,(8 : Address))::xs

theorem putRoom.fresh (room : putRoom p xs) (dst : Address) :
    ∀ d ∈ (putSaved p dst xs).map Prod.fst,
      bodyStart p + 16 + 16 ≤ d ∨ d + 8 ≤ bodyStart p + 16 := by
  simp only [putSaved,List.map_cons,List.mem_cons]
  rintro d (rfl|rfl|hd)
  · omega
  · omega
  · have := room d hd
    omega

theorem Installed.prepareValue (h : Installed p b m t xs) (g : Geometry p b)
    (room : putRoom p xs)
    (first : u = written t (VarField.input p b) (j.number b).toBitVec)
    (second : v = written u (VarField.cap p b) 8)
    (third : w = written v (cell p b (bodyStart p+32)) dst) :
    Installed p b m w (putSlots p b j (putSaved p dst xs)) := by
  have h1 := h.stageField g (fun d hd => by have := room d hd; omega) first
  have h2 := h1.push (i := bodyStart p+8) (w := 8) g
    (by cases p <;> decide) (by cases p <;> decide) (by
      simp only [putSlots,List.map_cons,List.mem_cons]
      rintro d (rfl|hd)
      · omega
      · have := room d hd; omega) second
  have h3 := h2.push (i := bodyStart p+32) (w := dst) g
    (by cases p <;> decide) (by cases p <;> decide) (by
      simp only [putSlots,List.map_cons,List.mem_cons]
      rintro d (rfl|rfl|hd)
      · omega
      · omega
      · have := room d hd; omega) third
  refine ⟨h3.outside,fun d x hit => h3.value d x ?_,fun d x hit => h3.aligned d x ?_⟩ <;>
    simp only [putSlots,putSaved,List.mem_cons] at hit ⊢ <;>
    rcases hit with hit|hit|hit|hit
  all_goals first | exact .inl hit | exact .inr (.inl hit) | exact .inr (.inr (.inl hit)) | exact .inr (.inr (.inr hit))

end Quic.PacketBuild.Registered
