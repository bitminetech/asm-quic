import Expected.QuicInitialKeysMemory
import Proofs.QuicInitialKeysReference
import Proofs.QuicInitialDeriveProgress

namespace Quic.InitialKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.InitialDerive (Args input Progress Buffers)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size collect_split)
variable {lo : Addr} {size n depth : Nat} {p : Args} {m t u : Reader}

theorem sub (le : depth ≤ size) (a : Addr) (hit : within lo depth a) : within lo size a := by
  unfold within at *
  omega

theorem splitBuffers (b : Buffers lo size p) (le : depth ≤ size) : Buffers lo depth p := by
  have narrow {a k} (h : Span lo size a k) : Span lo depth a k :=
    ⟨h.bound,fun x hx hit => h.apart x hx (sub le _ hit)⟩
  exact ⟨narrow b.cid,narrow b.output,narrow b.pool,b.separate⟩

theorem rejected (h : 20 < n) (same : ∀ a, ¬within lo size a → t a = m a) :
    Post lo size p n m t 2 := by
  unfold Post result
  rw [invalid h]
  exact ⟨rfl,Quic.InitialDerive.beginFrame same,fun _ => same⟩

theorem taken (p : Args) (m : Reader) (ok : n ≤ 20) :
    (input p 20 m).take n = input p n m := by
  unfold input
  rw [show (20 : Nat) = n+(20-n) by omega,collect_split]
  exact List.take_left' (collect_size _ _ _)

theorem accepted (b : Buffers lo size p) (le : depth ≤ size) (ok : n ≤ 20)
    (same : ∀ a, ¬within lo size a → t a = m a)
    (post : Quic.InitialDerive.Post lo depth p n t u) :
    Post lo size p n m u 0 := by
  have eq : input p n t = input p n m := by
    apply collect_eq
    intro i hi
    exact same _ ((b.id ok).away hi)
  unfold Post result
  rw [valid ok,taken _ _ ok]
  unfold Quic.InitialDerive.Post at post
  rw [eq] at post
  refine ⟨rfl,⟨post.bytes,?_⟩,fun h => (h rfl).elim⟩
  intro a off sep
  exact (post.frame a (fun hit => off (sub le a hit)) sep).trans (same a off)

#print axioms accepted
#print axioms rejected
end Quic.InitialKeys
