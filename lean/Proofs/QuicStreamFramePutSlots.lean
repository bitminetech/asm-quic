import Proofs.QuicStreamFramePutArea
import Proofs.QuicStreamFrameCompleted

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written wordAt)
open Quic.HeapFree.Registered (inside)

theorem Field.callKind (k : Field) : k.call.kind = .varint := by cases k <;> rfl

theorem Field.callSite (k : Field) (p : Profile) : k.call.index p = k.site p := by
  cases k <;> rfl

def putSlots (p : Profile) (slots : List (Nat × Address)) := (bodyStart p,8)::slots

variable {p : Profile} {b : Buffers} {j : Field} {m t u : Bytes}
    {h : representable b.q} {slots : List (Nat × Address)}

theorem Field.capWrite (g : Geometry p b) : writes p b (Field.cap p b) 8 :=
  .inr (.inr (.inr (g.frameWord (off := bodyStart p) (by cases p <;> decide) (by decide))))

theorem Installed.capacity (bank : Installed p b m t (putSlots p slots)) :
    wordAt t (Field.cap p b) = 8 := bank.value _ _ (.head _)

def SavedOutside (p : Profile) (slots : List (Nat × Address)) :=
  ∀ d ∈ slots.map Prod.fst, bodyStart p + 128 ≤ d ∨ d+8 ≤ bodyStart p

theorem Installed.setCapacity (bank : Installed p b m t slots) (g : Geometry p b)
    (safe : SavedOutside p slots) (set : u = written t (Field.cap p b) 8) :
    Installed p b m u (putSlots p slots) := by
  apply bank.push g (by cases p <;> decide) (by cases p <;> decide) _ set
  intro d hd
  have := safe d hd
  omega

theorem Served.preserve (result : Served p b h j t u)
    (bank : Installed p b m t (putSlots p slots)) (g : Geometry p b)
    (safe : SavedOutside p slots) : Installed p b m u (putSlots p slots) := by
  apply result.install g bank
  intro d hd
  have := j.indexRange
  rcases List.mem_cons.mp hd with eq|rest
  · change d = bodyStart p at eq;omega
  · have := safe d rest;omega

theorem Encoded.below {v w : Address} (prev : Encoded p b h j t) (g : Geometry p b)
    (low : v.toNat+8 ≤ (b.fp p).toNat) (mem : u = written t v w) : Encoded p b h j u := by
  apply prev.preserve g
  intro x hit
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := by
    simp only [Region.Contains,Field.area,j.outNat g] at hit
    omega
  rw [mem,written,Quic.HeapAlloc.Write.apply,if_neg miss]

theorem costPut {α β : Type} (charge : β → Nat) (log : α) :
    cost (gateCharge (varintCharge charge)) [.nested .varint (.inr (.inl log))] = 62 := rfl

end Quic.StreamFrame.Registered
