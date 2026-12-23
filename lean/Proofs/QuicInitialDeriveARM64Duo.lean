import Proofs.QuicInitialDeriveARM64Return

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : State} {done' : List UInt8}

theorem samePointers (pub : Public s s') : pointers base s = pointers base s' := by
  unfold pointers
  rw [pub.2.1,pub.2.2.1]

theorem Issued.publicArgs (h : Issued base s t ra done) (q : Issued base s' t' ra done')
    (pub : Public s s') : t.sp = t'.sp ∧ reg t 30 = reg t' 30 := by
  refine ⟨?_,h.link.trans q.link.symm⟩
  rw [h.sp,q.sp,work,work,pub.1]

theorem expandPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (le : done.length ≤ 96) (le' : done'.length ≤ 96)
    (h : ForExpand base s t side ra done) (q : ForExpand base s' t' side ra done') :
    ∃ log u u', Update os base t u log ∧ Update os base t' u' log ∧
      (Phase base s u ra done ∧ keyAt base s u side) ∧
      (Phase base s' u' ra done' ∧ keyAt base s' u' side) := by
  have l := h.entry e g
  have m := q.entry f g'
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have same : Quic.ExpandLabel.ARM64.Public t t' := by
    refine ⟨sp,?_,ret⟩
    rw [h.args,q.args,samePointers pub]
    unfold spot bottom
    rw [pub.1]
  obtain ⟨log,u,v,⟨w,wi⟩,⟨z,zi⟩⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) t t' l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e le l w wi,q.finish f le' m z zi⟩

theorem derivePair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (pos : done.length = side.start) (pos' : done'.length = side.start)
    (h : ForDerive base s t side ra done) (q : ForDerive base s' t' side ra done') :
    ∃ log u u', Call os base t u log ∧ Call os base t' u' log ∧
      (Phase base s u ra (done ++ keys (input (pointers base s) (count s) s.mem.read8) side) ∧
      reg u 0 = atByte (reg s 0) side.start + 48) ∧
      (Phase base s' u' ra (done' ++ keys (input (pointers base s') (count s') s'.mem.read8) side) ∧
      reg u' 0 = atByte (reg s' 0) side.start + 48) := by
  have bound := sideBound side
  have l := h.entry e g (by omega)
  have m := q.entry f g' (by omega)
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have args : Quic.DeriveKeys.ARM64.pointers (derivePC base) t =
      Quic.DeriveKeys.ARM64.pointers (derivePC base) t' := by
    rw [h.args,q.args,samePointers pub]
    unfold spot bottom
    rw [pub.1]
  have same : Quic.DeriveKeys.ARM64.Public t t' :=
    ⟨sp,congrArg Quic.DeriveKeys.Args.secret args,congrArg Quic.DeriveKeys.Args.dst args,ret⟩
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ :=
    Quic.DeriveKeys.ARM64.equalSustained os (derivePC base) t t' l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e pos w wi wc,q.finish f pos' z zi zc⟩

#print axioms expandPair
#print axioms derivePair
end Quic.InitialDerive.ARM64
