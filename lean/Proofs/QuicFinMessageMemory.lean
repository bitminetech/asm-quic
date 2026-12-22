import Expected.QuicFinMessageMemory
import Proofs.QuicFinMessageReference
import Proofs.QuicFinishedMacMemory

namespace Quic.FinMessage
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect collect_eq Span)
open Quic.MessageHash (addOffset payload)

variable {low k d : Addr} {size depth n : Nat} {p : Args} {m t u : Reader}

theorem Buffers.bodyStart (b : Buffers low size p) :
    (p.dst+4).toNat = p.dst.toNat + 4 := by
  have h := b.cursor
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
  · rfl
  · change p.dst.toNat + 4 < 2^64
    omega

theorem Buffers.digest (b : Buffers low size p) {a : Addr}
    (hd : within (p.tls+616) 32 a) : within p.tls 8168 a := by
  have h := b.tls.bound
  have loc : (p.tls+616).toNat = p.tls.toNat + 616 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change p.tls.toNat + 616 < 2^64
      omega
  simp only [within] at *
  omega

theorem Buffers.member (b : Buffers low size p) {a : Addr} (ha : within (p.dst+4) 32 a) :
    within p.dst 36 a := by
  have h := b.bodyStart
  simp only [within] at *
  omega

theorem Buffers.narrow (b : Buffers low size p) (le : depth ≤ size)
    (key : ∀ a, within k 32 a → within low depth a)
    (msg : ∀ a, within d 32 a → within low depth a) :
    Quic.FinishedMac.Buffers low depth (child p k d) := by
  have sub : ∀ a, within low depth a → within low size a := by
    unfold within
    intros
    omega
  have shrink : ∀ {a len}, Span low size a len → Span low depth a len :=
    fun h => ⟨h.bound,fun x hx w => h.apart x hx (sub x w)⟩
  refine ⟨shrink b.secret,shrink b.literal,shrink b.tls,shrink ?_,?_,key,msg⟩
  · change Span low size (p.dst+4) 32
    exact ⟨by rw [b.bodyStart]; have h := b.cursor; omega,
      fun a ha => b.dst.apart a (b.member ha)⟩
  · exact fun a hd ha => b.separate a (b.member ha) (b.digest hd)

theorem Before.inputs_eq (prev : Before low size p m t) (b : Buffers low size p) (len : n ≤ 7440) :
    Quic.FinishedMac.inputs (child p k d) n t = inputs p n m := by
  have sec : collect t p.secret 32 = collect m p.secret 32 := by
    apply collect_eq
    intro i hi
    exact prev.frame _ (b.secret.away hi) (fun h => b.headerApart _ h (inside b.secret.bound hi))
  have msg : payload t p.tls n = payload m p.tls n := by
    apply congrArg List.toByteArray
    apply collect_eq
    intro i hi
    rw [show atByte (p.tls+728) i = atByte p.tls (728+i) from addOffset _ 728 i]
    have fit : 728+i < 8168 := by omega
    apply prev.frame _ (b.tls.away fit)
    intro h
    exact b.separate _ ⟨h.1,by have := h.2; omega⟩ (inside b.tls.bound fit)
  change Quic.FinishedMac.Input.mk (collect t p.secret 32) (payload t p.tls n) = _
  rw [sec,msg]
  rfl

theorem finish (b : Buffers low size p) (len : n ≤ 7440) (le : depth ≤ size)
    (prev : Before low size p m t)
    (out : Quic.FinishedMac.Post low depth (child p k d) n t u) :
    Post low size p n m u := by
  have sub : ∀ a, ¬within low size a → ¬within low depth a := by
    unfold within
    intros
    omega
  obtain ⟨dg,ans,frame⟩ := out
  rw [prev.inputs_eq b len] at dg ans
  refine ⟨dg,?_,?_⟩
  · intro i hi
    by_cases h : i < 4
    · have hx := inside b.dst.bound hi
      have ha := b.dst.apart _ hx
      have hn : ¬ within (p.dst+4) 32 (atByte p.dst i) := by
        have fit : p.dst.toNat + 4 ≤ 2^64 := by have := b.cursor;omega
        have ht := inside fit h
        have := b.bodyStart
        simp only [within] at *
        omega
      rw [frame _ (sub _ ha) (fun w => b.separate _ hx (b.digest w)) hn]
      change (header ++ (Quic.FinishedMac.reference (inputs p n m)).mac)[i]? = _
      rw [List.getElem?_append_left (show i < header.length from h)]
      exact prev.bytes i h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      have hj : j < 32 := by omega
      change (header ++ (Quic.FinishedMac.reference (inputs p n m)).mac)[4+j]? = _
      rw [List.getElem?_append_right (show header.length ≤ 4+j from Nat.le_add_right 4 j)]
      rw [show 4+j-header.length = j by change 4+j-4 = j;omega,← show atByte (p.dst+4) j = atByte p.dst (4+j) from addOffset _ 4 j]
      exact ans ⟨j,hj⟩
  · intro a ha hd ho
    exact (frame a (sub a ha) hd (fun w => ho (b.member w))).trans
      (prev.frame a ha (fun w => ho ⟨w.1,by have := w.2;omega⟩))

end Quic.FinMessage

#print axioms Quic.FinMessage.finish
