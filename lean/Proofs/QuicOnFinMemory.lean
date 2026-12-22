import Std.Tactic.BVDecide
import Expected.QuicOnFinMemory
import Proofs.QuicOnFinReference
import Proofs.QuicFinishedMacMemory
import Proofs.QuicEqualReference

namespace Quic.OnFin
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect collect_size collect_eq Span)
open Quic.MessageHash (addOffset payload)
open Quic.FinishedMac (Outside)

variable {low k d dst src : Addr} {size depth n : Nat} {p : Args} {m t u : Reader}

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

theorem Buffers.narrow (b : Buffers low size p) (le : depth ≤ size)
    (space : Span low depth dst 32)
    (output : ∀ a, within dst 32 a → within low size a)
    (key : ∀ a, within k 32 a → within low depth a)
    (msg : ∀ a, within d 32 a → within low depth a) :
    Quic.FinishedMac.Buffers low depth (child p dst k d) := by
  have sub : ∀ a, within low depth a → within low size a := by
    unfold within
    intros
    omega
  have shrink : ∀ {a len}, Span low size a len → Span low depth a len :=
    fun h => ⟨h.bound,fun x hx w => h.apart x hx (sub x w)⟩
  exact ⟨shrink b.secret,shrink b.literal,shrink b.tls,space,
    fun a hd ha => b.tls.apart a (b.digest hd) (output _ ha),key,msg⟩

theorem inputs_eq (prev : Outside low size m t) (b : Buffers low size p) (len : n ≤ 7440) :
    Quic.FinishedMac.inputs (child p dst k d) n t = inputs p n m := by
  have sec : collect t p.secret 32 = collect m p.secret 32 :=
    collect_eq (fun _ hi => prev _ (b.secret.away hi))
  have msg : payload t p.tls n = payload m p.tls n := by
    apply congrArg List.toByteArray
    apply collect_eq
    intro i hi
    rw [show atByte (p.tls+728) i = atByte p.tls (728+i) from addOffset _ 728 i]
    exact prev _ (b.tls.away (by omega))
  change Quic.FinishedMac.Input.mk (collect t p.secret 32) (payload t p.tls n) = _
  rw [sec,msg]
  rfl

theorem produced (b : Buffers low size p) (len : n ≤ 7440) (le : depth ≤ size)
    (output : ∀ a, within dst 32 a → within low size a)
    (prev : Outside low size m t)
    (out : Quic.FinishedMac.Post low depth (child p dst k d) n t u) :
    Produced low size p n m u dst := by
  refine ⟨?_,?_⟩
  · apply List.ext_getElem
    · rw [collect_size,(Quic.FinishedMac.sizes _).2]
    · intro i hi hj
      have fit := hi
      rw [collect_size] at fit
      have eq := out.answer ⟨i,fit⟩
      rw [inputs_eq prev b len] at eq
      change (Quic.FinishedMac.reference (inputs p n m)).mac[i]? =
        some (UInt8.ofBitVec (u (atByte dst i))) at eq
      rw [getElem?_pos _ i hj] at eq
      simpa only [collect,List.getElem_map,List.getElem_range] using (Option.some.inj eq).symm
  · intro a ha hd
    have h : ¬within low depth a := by unfold within at *; omega
    exact (out.frame a h hd (fun w => ha (output a w))).trans (prev a ha)

theorem badLength (p : Args) (n : Nat) (m : Reader) (bad : length p ≠ 32) :
    status p n m = 306 := by
  unfold status
  rw [wrongLength _ _ (by rwa [collect_size])]
  rfl

theorem compare_bytes (r : Reader) (a b : Addr) (len : Nat) :
    Quic.Equal.span r a len = Quic.Equal.span r b len ↔ collect r a len = collect r b len := by
  rw [Quic.Equal.spanEquality]
  constructor
  · exact fun h => collect_eq h
  · intro h i hi
    have eq := congrArg (fun l : List UInt8 => l[i]?) h
    simp only [collect,List.getElem?_map,List.getElem?_range hi,Option.map_some] at eq
    exact congrArg UInt8.toBitVec (Option.some.inj eq)

theorem checked (ok : length p = 32)
    (staged : collect t src 32 = collect m p.wire 32)
    (mac : collect t dst 32 = (Quic.FinishedMac.reference (inputs p n m)).mac) :
    mask (Quic.Equal.reference t src dst 32).2 = status p n m := by
  unfold status mask Quic.Equal.reference reference check
  simp only [ok,collect_size,if_true,compare_bytes,staged,mac]
  split <;> rfl

theorem mask32 (x : BitVec 64) :
    ((x.setWidth 32 - 1) &&& 307).setWidth 64 = mask x := by
  change _ = ((x - 1#64) &&& 307#64)
  bv_decide

end Quic.OnFin

#print axioms Quic.OnFin.produced
#print axioms Quic.OnFin.checked
#print axioms Quic.OnFin.mask32
