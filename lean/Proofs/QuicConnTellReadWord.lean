import Proofs.QuicConnTellInstalled


namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid wordAt)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {v : Address} {r : Region} {d : Nat}

theorem sameWord (valid : r.Valid) (hit : inside r v 8)
    (same : ∀ x, r.Contains x → t x.toNat = m x.toNat) : wordAt t v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have eq := same _ (offset_in valid hit hi)
  rw [offset_nat (r := ⟨v,8⟩) (subvalid valid hit) (d := i) (w := 1) (by exact hi) (by decide)] at eq
  exact eq

theorem Geometry.argRead (g : Geometry p b) : reads p b b.request 8 :=
  .inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)

theorem Installed.conn (bank : Installed p b m t slots) (g : Geometry p b)
    (conn : HeapAlloc.readLE m b.request.toNat 8 = b.layout.conn) :
    wordAt t b.request = BitVec.ofNat 64 b.layout.conn := by
  rw [sameWord g.args (v := b.request) ⟨Nat.le_refl _, Nat.le_refl _⟩ (fun _ => bank.input g (by simp))]
  exact congrArg (BitVec.ofNat 64) conn

end Quic.ConnTell.Registered
