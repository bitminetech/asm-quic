import Expected.QuicDeriveSecretMemory
import Proofs.QuicDeriveSecretReference
import Proofs.QuicExpandLabelEncoding
import Proofs.QuicMessageHashMemory

namespace Quic.DeriveSecret
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect collect_size collect_eq)
open Quic.MessageHash (offset addOffset)

variable {low : Addr} {size child n : Nat} {p : Args} {m t u : Reader}

theorem narrow (h : Buffers low size p) (le : child ≤ size) :
    Quic.ExpandLabel.Buffers low child (expandArgs p) := by
  have cut {a : Addr} {k : Nat} (s : Quic.ExpandLabel.Span low size a k) :
      Quic.ExpandLabel.Span low child a k :=
    ⟨s.bound, fun x hx w => s.apart x hx ⟨w.1, Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left le _)⟩⟩
  have b := h.spans
  exact ⟨b.labelLen,b.contextLen,b.length,cut b.secret,cut b.label,cut b.context,cut b.output⟩

theorem contextAt (p : Args) (i : Nat) :
    atByte (p.tls + 616) i = offset p.tls (616+i) :=
  addOffset p.tls 616 i

theorem exactInput (b : Buffers low size p) (h : Hashed low size p n m t) :
    Quic.ExpandLabel.input (expandArgs p) t = expandInput (inputs p n m) := by
  have secret : collect t p.secret 32 = collect m p.secret 32 := by
    apply collect_eq
    intro i hi
    exact h.frame _ (b.spans.secret.away hi) (fun w => (b.separate _ w).1 (inside b.spans.secret.bound hi))
  have label : collect t p.label p.length.toNat = collect m p.label p.length.toNat := by
    apply collect_eq
    intro i hi
    exact h.frame _ (b.spans.label.away hi) (fun w => (b.separate _ w).2.1 (inside b.spans.label.bound hi))
  have ctx : collect t (p.tls+616) 32 = (reference (inputs p n m)).digest := by
    apply List.ext_getElem
    · rw [collect_size,(sizes _).1]
    · intro i hi hj
      have eq := h.digest i hj
      rw [getElem!_pos (reference (inputs p n m)).digest i hj] at eq
      simp only [collect,List.getElem_map,List.getElem_range,contextAt,eq,UInt8.ofBitVec_toBitVec]
  change Quic.ExpandLabel.Input.mk (collect t p.secret 32) (collect t p.label p.length.toNat)
    (collect t (p.tls+616) 32) 32 = _
  rw [secret,label,ctx]
  rfl

theorem commit (b : Buffers low size p) (h : Hashed low size p n m t)
    (le : child ≤ size) (out : Quic.ExpandLabel.Post low child (expandArgs p) t u) :
    Post low size p n m u := by
  have sub {a : Addr} (w : ¬within low size a) : ¬within low child a :=
    fun x => w ⟨x.1,Nat.lt_of_lt_of_le x.2 (Nat.add_le_add_left le _)⟩
  refine ⟨?_,?_,fun a s d o => (out.2 a (sub s) o).trans (h.frame a s d)⟩
  · intro i hi
    have fit := hi
    rw [(sizes _).1] at fit
    have w : within (p.tls+616) 32 (offset p.tls (616+i)) := by
      rw [← contextAt]
      exact inside b.spans.context.bound fit
    rw [out.2 _ (sub (b.spans.context.apart _ w)) (b.separate _ w).2.2]
    exact h.digest i hi
  · intro i hi
    have answer := out.1 i hi
    rw [exactInput b h] at answer
    exact answer

end Quic.DeriveSecret
