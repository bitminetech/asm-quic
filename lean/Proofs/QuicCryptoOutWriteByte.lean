import Proofs.QuicCryptoOutWindow

namespace Quic.CryptoOut.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid)

variable {p : Profile} {b : Buffers} {x : Input} {m n : Bytes} {v : Address}
    {i : Nat} {value : UInt8}

def ByteWrite (m n : Bytes) (v : Address) (value : UInt8) :=
  ∀ a : Address, n a.toNat = if a = v then value else m a.toNat

theorem ByteWrite.away (put : ByteWrite m n v value) (inside : b.arena.Contains v)
    {u : Address} (avoid : ¬ b.arena.Contains u) : n u.toNat = m u.toNat := by
  rw [put,if_neg (show u ≠ v from fun h => avoid (h.symm ▸ inside))]

theorem ByteWrite.bank (put : ByteWrite m n v value) (inside : b.arena.Contains v)
    (g : Geometry p b) : StackSame p b m n :=
  stack_same g (fun u hu => put.away inside (fun bad => g.stateApart (by simp) u bad hu))

theorem Window.hit (w : Window b x) (g : Geometry p b) (hi : i < x.request.count) :
    b.arena.Contains (cursor (buffer b x) i) :=
  ⟨(w.byte g hi).1.1,(w.byte g hi).1.2⟩

theorem Window.store (w : Window b x) (g : Geometry p b) (hi : i < x.request.count)
    (data : Mirror b.extent (view m b.state) (copied x i))
    (put : ByteWrite m n (cursor (buffer b x) i) (x.msg i)) :
    Mirror b.extent (view n b.state) (copied x (i+1)) := by
  intro j hj
  let u := cursor b.state j
  have pos : u.toNat = b.state.toNat + j := TlsAppend.offset_nat g.state hj
  have eq : u = cursor (buffer b x) i ↔ j = x.destination + x.queued + i := by
    have loc := (w.byte g hi).2
    constructor
    · intro same
      have val := congrArg BitVec.toNat same
      omega
    · intro same
      exact BitVec.eq_of_toNat_eq (by omega)
  have prev := data j hj
  unfold view at prev ⊢
  rw [←pos,put]
  simp only [eq]
  unfold copied append at prev ⊢
  by_cases last : j = x.destination + x.queued + i
  · rw [if_pos last,if_pos (by omega),show j - (x.destination + x.queued) = i by omega]
  · rw [if_neg last,pos,prev]
    split <;> split <;> first | rfl | omega

end Quic.CryptoOut.Registered
