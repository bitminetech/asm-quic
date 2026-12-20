import Proofs.QuicOnEEReply

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.TPRead (Wire)

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address} {xs : Wire}
  {hi lo : UInt8} {n : Nat}

def Unpublished (p : Profile) (b : Buffers) (m t : Bytes) : Prop :=
  ∀ v : Address, ¬ (b.scratch p).Contains v → ¬ b.alpn.Contains v → t v.toNat = m v.toNat

theorem Span.preserved (h : Span b m cur xs) (g : Geometry p b) (keep : Unpublished p b m t) :
    Span b t cur xs := by
  refine ⟨h.lower,h.last,?_⟩
  intro i hi
  obtain ⟨pos,_,hit,v⟩ := h.location hi
  have ok := (g.inputProtected hit).2
  rw [← pos,keep _ ok.1 ok.2,v]

theorem Span.afterWord (h : Span b m cur (hi::lo::xs)) : Span b m (cur+2) xs :=
  Span.advance (xs := [hi,lo]) h

theorem Span.remaining (h : Span b m cur xs) : (b.stop-cur).toNat = xs.length := by
  have := h.last
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

theorem Span.matches (h : Span b m cur xs) (bound : n < 65536) :
    b.stop-cur = BitVec.ofNat 64 n ↔ n = xs.length := by
  rw [← BitVec.toNat_inj,h.remaining,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),eq_comm]

theorem Span.moveWord (h : Span b m cur (hi::lo::xs)) (g : Geometry p b)
    (change : DecoderChange p b m t) : Span b t (cur+2) xs :=
  h.afterWord.preserved g (fun v ok _ => change.outside v ok)

theorem word_size {wire : Wire} (h : word wire = some (n,xs)) : 2 ≤ wire.length := by
  obtain ⟨_,_,rfl,_⟩ := word_read h
  simp

theorem badLength {wire : Wire} (h : word wire = some (n,xs)) (bad : n ≠ xs.length)
    (ctx : TPRead.Context) (prior : TPRead.State) : reference ctx prior wire = (306,prior) := by
  simp [reference,parameters,h,bad,malformed]

end Quic.OnEE.Registered
