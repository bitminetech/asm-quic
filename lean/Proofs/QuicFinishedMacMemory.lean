import Expected.QuicFinishedMacMemory
import Proofs.QuicFinishedMacReference
import Proofs.QuicExpandLabelEncoding
import Proofs.QuicMessageHashMemory

namespace Quic.FinishedMac
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect collect_size collect_eq)
open Quic.MessageHash (offset addOffset payload Matches)

variable {low : Addr} {size child n : Nat} {p : Args} {m t u : Reader}

theorem inputs_valid (p : Args) (m : Reader) (len : n ≤ 7440) : Valid (inputs p n m) := by
  refine ⟨collect_size _ _ _,?_⟩
  change (collect m (p.tls+728) n).toByteArray.size ≤ 7440
  simpa using len

theorem exactInput (b : Buffers low size p) (lit : collect m p.literal 8 = label)
    (before : Outside low size m t) (n : Nat) :
    Quic.ExpandLabel.input (expandArgs p) t = expansion (inputs p n m) := by
  have secret : collect t p.secret 32 = collect m p.secret 32 :=
    collect_eq (fun _ hi => before _ (b.secret.away hi))
  have lbl : collect t p.literal 8 = label :=
    (collect_eq (fun _ hi => before _ (b.literal.away hi))).trans lit
  change Quic.ExpandLabel.Input.mk (collect t p.secret 32) (collect t p.literal 8) [] 32 = _
  rw [secret,lbl]
  rfl

theorem expanded (b : Buffers low size p) (lit : collect m p.literal 8 = label)
    (before : Outside low size m t) (le : child ≤ size)
    (out : Quic.ExpandLabel.Post low child (expandArgs p) t u) (n : Nat) :
    Expanded low size p n m u := by
  refine ⟨?_,?_⟩
  · apply List.ext_getElem
    · rw [collect_size,keyLength]
    · intro i hi hj
      have fit := hj
      rw [keyLength] at fit
      have eq := out.1 i fit
      rw [exactInput b lit before n] at eq
      change (key (inputs p n m))[i]? = some (UInt8.ofBitVec (u (atByte p.keyPtr i))) at eq
      rw [getElem?_pos (key (inputs p n m)) i hj] at eq
      simpa only [collect,List.getElem_map,List.getElem_range] using (Option.some.inj eq).symm
  · intro a h
    have sub : ¬within low child a := fun w =>
      h ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left le _)⟩
    exact (out.2 a sub (fun w => h (b.stackKey a w))).trans (before a h)

theorem payload_eq (b : Buffers low size p) (len : n ≤ 7440) (before : Outside low size m t) :
    payload t p.tls n = payload m p.tls n := by
  apply congrArg List.toByteArray
  apply collect_eq
  intro i hi
  rw [show atByte (p.tls+728) i = atByte p.tls (728+i) from addOffset _ 728 i]
  exact before _ (b.tls.away (by omega))

theorem hashed (b : Buffers low size p) (len : n ≤ 7440)
    (first : Expanded low size p n m t)
    (hash : Matches u p.tls 616 (Quic.MessageHash.hashed (payload t p.tls n)))
    (keep : collect u p.keyPtr 32 = collect t p.keyPtr 32)
    (frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → u a = t a) :
    Hashed low size p n m u := by
  rw [payload_eq b len first.frame] at hash
  exact ⟨keep.trans first.key,fun a h d => (frame a h d).trans (first.frame a h),hash⟩

theorem digestRange (b : Buffers low size p) {i : Nat} (hi : i < 32) :
    let a := offset p.tls (616+i)
    ¬within low size a ∧ within (p.tls+616) 32 a := by
  refine ⟨b.tls.away (by omega),?_⟩
  rw [← addOffset p.tls 616 i]
  have fit := b.tls.bound
  have loc : (p.tls+616).toNat = p.tls.toNat + 616 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change p.tls.toNat + 616 < 2^64;omega
  exact inside (by rw [loc];omega) hi

theorem staged (b : Buffers low size p) (prev : Hashed low size p n m t)
    (keep : collect u p.keyPtr 32 = collect t p.keyPtr 32)
    (copy : ∀ i < 32, u (atByte p.msgPtr i) = t (atByte (p.tls+616) i))
    (frame : Outside low size t u) : Staged low size p n m u := by
  refine ⟨keep.trans prev.key,?_,?_,fun a w d => (frame a w).trans (prev.frame a w d)⟩
  · apply List.ext_getElem
    · rw [collect_size,digestLength]
    · intro i hi hj
      have fit := hj
      rw [digestLength] at fit
      have eq := prev.digest i hj
      rw [getElem!_pos (digest (inputs p n m)) i hj] at eq
      have loc : atByte (p.tls+616) i = offset p.tls (616+i) := addOffset _ 616 i
      simp only [collect,List.getElem_map,List.getElem_range,copy _ fit,loc,eq,UInt8.ofBitVec_toBitVec]
  · intro i hi
    have fit := hi
    rw [digestLength] at fit
    rw [frame _ (digestRange b fit).1]
    exact prev.digest i hi

theorem commit (b : Buffers low size p) (prev : Staged low size p n m t)
    (out : ∀ i : Fin 32, (Quic.HkdfExtract.reference (some (collect t p.keyPtr 32))
        (some (collect t p.msgPtr 32)))[i.val]? = some (UInt8.ofBitVec (u (atByte p.dst i.val))))
    (frame : ∀ a, ¬within low size a → ¬within p.dst 32 a → u a = t a) : Post low size p n m u := by
  rw [prev.key,prev.message,←macBytes] at out
  refine ⟨?_,out,fun a h d o => (frame a h o).trans (prev.frame a h d)⟩
  intro i hi
  have fit := hi
  rw [(sizes _).1] at fit
  obtain ⟨stack,d⟩ := digestRange b fit
  rw [frame _ stack (b.separate _ d)]
  exact prev.digest i hi

end Quic.FinishedMac

#print axioms Quic.FinishedMac.commit
