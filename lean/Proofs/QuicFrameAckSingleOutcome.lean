import Proofs.QuicFrameAckSingleReply

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
open Quic.Put24.Contract (Profile)
open Quic.TPRead.Registered (decodedStatus)
open Quic.TPRead (Stores)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {w : Address} {xs ys : Slots} {wire : Wire}

def SingleResult (p : Profile) (b : Buffers) (m u : Bytes) (xs ys : Slots)
    (wire : Wire) (status : Option Address) : Prop :=
  match decode wire with
  | none => status = some 2 ∧ Working p b m u xs ys
  | some (v,rest) => status = some 0 ∧ Working p b m u
      ((sharedOffset p + 24,BitVec.ofNat 64 v)::
       (sharedOffset p + 16,BitVec.ofNat 64 (wire.length-rest.length))::xs) ys

theorem singleOutcome (g : Geometry p b) (bank : Working p b m t xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset p+32 ≤ j ∨ j+8 ≤ sharedOffset p+16)
    {status : Option Address} (code : status = some (decodedStatus wire))
    (out : u = replyBytes p b t wire) : SingleResult p b m u xs ys wire status := by
  rw [code,out,SingleResult]
  have reply := singleResult wire p b t
  cases h : decode wire with
  | none =>
    rw [h] at reply
    exact ⟨congrArg some (congrArg Prod.fst reply),by rw [show replyBytes p b t wire = t from congrArg Prod.snd reply];exact bank⟩
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    rw [h] at reply
    have first := bank.stackWrite (i := sharedOffset p+16)
      (w := BitVec.ofNat 64 (wire.length-rest.length)) g (Geometry.sharedFit _ (by decide))
      (fun j hj => by have := away j hj; omega) rfl
    refine ⟨congrArg some (congrArg Prod.fst reply),first.stackWrite
      (i := sharedOffset p+24) g (Geometry.sharedFit _ (by decide)) ?_ (congrArg Prod.snd reply)⟩
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · omega
    · have := away j hj;omega

theorem linkPreservesSlot (g : Geometry p b) (sz : p.stack = 8)
    (link : u = written t (childSP p b) w) (small : wire.length ≤ 16)
    (data : Stores (byte t) (b.slot p) wire) :
    Stores (byte u) (b.slot p) wire := by
  intro i hi
  have hit := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
  have low := g.childEnd
  rw [sz] at low
  have miss : ¬ ((childSP p b).toNat ≤ (Quic.Equal.address (b.slot p) i).toNat ∧
      (Quic.Equal.address (b.slot p) i).toNat < (childSP p b).toNat + 8) := by
    change ¬ (_ ≤ (Vget.relativeAddress (b.slot p) i).toNat ∧
      (Vget.relativeAddress (b.slot p) i).toNat < _)
    rw [hit,g.slot_nat];omega
  rw [← data i hi]
  simp only [byte,link,written,Quic.HeapAlloc.Write.apply,miss,if_false]

end Quic.FrameAck.Registered
