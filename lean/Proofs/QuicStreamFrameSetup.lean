import Proofs.QuicStreamFrameLengthEffect
import Proofs.QuicStreamFramePutSlots

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written)
open Quic.HeapFree.Registered (inside)

def payloadEnd (q : Request) := roomWord q + startWord q
def payloadStart (q : Request) (fit : representable q) := headerWord q fit + startWord q
def frameSize (q : Request) (fit : representable q) := headerWord q fit + lengthValue q fit

def lengthSlots (q : Request) (fit : representable q) : List (Nat × Address) :=
  [(112,payloadStart q fit),(104,payloadEnd q),(40,lengthValue q fit),(56,finWord (plan q fit).fin)]

def localWords (p : Profile) (xs saved : List (Nat × Address)) :=
  (xs.map fun x => (bodyStart p+x.1,x.2)) ++ saved

structure Setup (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes)
    (saved xs : List (Nat × Address)) : Prop where
  bank : Installed p b m t (localWords p xs saved)
  safe : SavedOutside p saved
  id : Encoded p b fit .streamID t
  offset : Encoded p b fit .streamOffset t

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m t u : Bytes}
    {saved xs ys : List (Nat × Address)} {i : Nat} {w : Address}

theorem localWrite (g : Geometry p b) {n : Nat} (bound : i+n ≤ 128) (pos : 0 < n) :
    writes p b (localPtr p b i) n :=
  .inr (.inr (.inr (g.frameWord (off := bodyStart p+i)
    (by cases p <;> simp only [bodyStart,frame] <;> omega) pos)))

theorem Setup.original (h : Setup p b fit m t saved xs) : Installed p b m t saved :=
  h.bank.restrict (fun _ mem => List.mem_append.mpr (.inr mem))

theorem Setup.get (h : Setup p b fit m t saved xs) (mem : (i,w) ∈ xs) :
    wordAt t (localPtr p b i) = w :=
  h.bank.value (bodyStart p+i) w (List.mem_append.mpr (.inl (List.mem_map_of_mem mem)))

theorem Setup.reorder (h : Setup p b fit m t saved xs) (sub : ∀ x ∈ ys, x ∈ xs) :
    Setup p b fit m t saved ys := by
  refine ⟨h.bank.restrict ?_,h.safe,h.id,h.offset⟩
  intro x hx
  rcases List.mem_append.mp hx with prior|old
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp prior
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (sub _ hy)))
  · exact List.mem_append.mpr (.inr old)

theorem Setup.add (h : Setup p b fit m t saved xs) (g : Geometry p b)
    (bound : 40 ≤ i ∧ i+8 ≤ 128 ∧ i%8 = 0)
    (fresh : ∀ d ∈ xs.map Prod.fst, i+8 ≤ d ∨ d+8 ≤ i)
    (store : u = written t (localPtr p b i) w) :
    Setup p b fit m u saved ((i,w)::xs) := by
  have preserve {j : Field} (enc : Encoded p b fit j t) : Encoded p b fit j u := by
    apply enc.preserve g
    intro v hv
    have miss : ¬ ((localPtr p b i).toNat ≤ v.toNat ∧ v.toNat < (localPtr p b i).toNat+8) := by
      simp only [Region.Contains,Field.area,j.outNat g] at hv
      rw [localNat g bound.2.1 (by decide)]
      cases j <;> simp only [Field.index] at hv <;> omega
    rw [store,written,Quic.HeapAlloc.Write.apply,if_neg miss]
  refine ⟨h.bank.push (i := bodyStart p+i) (w := w) g ?_ ?_ ?_ store,h.safe,preserve h.id,preserve h.offset⟩
  · cases p <;> simp only [bodyStart,frame] <;> omega
  · cases p <;> simp only [bodyStart] <;> omega
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    rcases List.mem_append.mp hx with prior|old
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp prior
      have := fresh y.1 (List.mem_map_of_mem hy)
      dsimp only
      omega
    · have := h.safe x.1 (List.mem_map_of_mem old)
      omega

theorem Setup.below (h : Setup p b fit m t saved xs) (g : Geometry p b)
    {v : Address} (hit : inside (b.scratch p) v 8)
    (low : v.toNat+8 ≤ (b.fp p).toNat) (store : u = written t v w) :
    Setup p b fit m u saved xs :=
  ⟨h.bank.below hit low store,h.safe,h.id.below g low store,h.offset.below g low store⟩

theorem Setup.after (h : Setup p b fit m t saved xs) (g : Geometry p b)
    (fresh : ∀ d ∈ xs.map Prod.fst, 56 ≤ d ∨ d+8 ≤ 48)
    (out : LengthEffect p b fit t u) : Setup p b fit m u saved xs := by
  refine ⟨out.install g h.bank ?_,h.safe,out.field g h.id,out.field g h.offset⟩
  intro d hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
  rcases List.mem_append.mp hx with prior|old
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp prior
    have := fresh y.1 (List.mem_map_of_mem hy)
    dsimp only
    omega
  · have := h.safe x.1 (List.mem_map_of_mem old)
    omega

end Quic.StreamFrame.Registered
