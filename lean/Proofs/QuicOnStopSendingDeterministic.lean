import Proofs.QuicOnStopSendingUnique

namespace Quic.OnStopSending

open Quic.HeapAlloc Quic.HeapFree
open Quic.PeerStream.Registered (Agree)

variable {x y u v : Bytes} {n off stream : Nat} {xs ys : List Write} {blocks tx rx : List Nat}

theorem sameFree (h : Heap x n) (d : Heap y n) (same : Agree n x y)
    (left : ∃ b, allocatedBlock h off = some b)
    (right : ∃ b, allocatedBlock d off = some b) :
    Agree n (after h off) (after d off) := by
  obtain ⟨a,ea⟩ := left
  obtain ⟨b,eb⟩ := right
  have both (j : Block) : j ∈ h.blocks ↔ j ∈ d.blocks :=
    ⟨members h d same j,members d h (fun i hi => (same i hi).symm) j⟩
  have overlap (fuel offset order : Nat) :
      coalesce h fuel offset order = coalesce d fuel offset order := by
    induction fuel generalizing offset order with
    | zero => rfl
    | succ fuel ih =>
      simp only [coalesce,List.contains_eq_mem,both,ih]
  have lists : h.freeList = d.freeList :=
    funext fun k => List.ext_getElem? (listEntry h d same k)
  obtain ⟨start,top⟩ := heapCoords h d same
  obtain ⟨ma,_,pa⟩ := allocatedBlock_spec ea
  obtain ⟨mb,_,pb⟩ := allocatedBlock_spec eb
  have ab : a = b := header h d same ma mb (by unfold payloadOffset at pa pb; omega)
  subst b
  have used := same.read (k := heapUsedField) (w := 8) (Nat.le_trans (by decide) (space h))
  have eq : writes h off = writes d off := by
    unfold writes
    simp only [ea,eb,overlap,lists,start,top,used]
  unfold after
  rw [eq]
  exact same.fold _

theorem txAgree (same : Agree n x y)
    (left : StreamDrop.Releases n stream x blocks xs u)
    (right : StreamDrop.Releases n stream y blocks ys v) : Agree n u v := by
  induction left generalizing y ys v with
  | empty => cases right; exact same
  | @cons m address rest more final h owned tail ih =>
    cases right with
    | cons d held path =>
      exact ih (sameFree h d (same.write (StreamDrop.detach stream rest)) owned held) path

theorem rxAgree (same : Agree n x y)
    (left : StreamDropRx.Releases n stream x blocks xs u)
    (right : StreamDropRx.Releases n stream y blocks ys v) : Agree n u v := by
  induction left generalizing y ys v with
  | empty => cases right; exact same
  | @cons m address rest more final h owned tail ih =>
    cases right with
    | cons d held path =>
      exact ih (sameFree h d (same.write (StreamDropRx.detach stream rest)) owned held) path

theorem dropAgree (fit : stream + 352 ≤ n) (same : Agree n x y)
    (left : StreamDrop.Result n stream x tx rx u)
    (right : StreamDrop.Result n stream y tx rx v) : Agree n u v := by
  have eq : StreamDrop.receiveDone x stream = StreamDrop.receiveDone y stream := by
    unfold StreamDrop.receiveDone
    rw [same.read (k := StreamDrop.flagsField stream) (w := 8)
      (by unfold StreamDrop.flagsField; omega)]
  obtain ⟨_,a,path,_,tail⟩ := left
  obtain ⟨_,b,other,_,last⟩ := right
  have clear : Agree n (StreamDrop.clear stream a) (StreamDrop.clear stream b) :=
    ((txAgree same path other).write _).write _
  rw [eq] at tail
  split at tail
  next yes =>
    rw [if_pos yes] at last
    obtain ⟨_,p,_⟩ := tail
    obtain ⟨_,q,_⟩ := last
    exact rxAgree clear p q
  next no =>
    rw [if_neg no] at last
    rw [tail,last]; exact clear

end Quic.OnStopSending
