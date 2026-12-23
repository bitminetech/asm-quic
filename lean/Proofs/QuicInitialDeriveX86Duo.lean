import Proofs.QuicInitialDeriveX86Return

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}


variable {s' t' : Cpu} {done' : List UInt8}

theorem samePointers (pub : Public s s') : pointers base s = pointers base s' := by
  unfold pointers
  rw [pub.2.1,pub.2.2.1]

theorem Issued.publicArgs (h : Issued base s t ra done) (q : Issued base s' t' ra done')
    (pub : Public s s') : t.regs.rsp = t'.regs.rsp ∧ Quic.ExpandLabel.X86_64.returnPC t = Quic.ExpandLabel.X86_64.returnPC t' := by
  refine ⟨?_,h.link.trans q.link.symm⟩
  rw [h.sp,q.sp,spot,spot,bottom,bottom,pub.1]

theorem expandPair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (fit : ra < 429) (le : done.length ≤ 96) (le' : done'.length ≤ 96)
    (h : ForExpand base s t side ra done) (q : ForExpand base s' t' side ra done') :
    ∃ log u u', Update os base t u log ∧ Update os base t' u' log ∧
      (Phase base s u ra done ∧ keyAt base s u side) ∧
      (Phase base s' u' ra done' ∧ keyAt base s' u' side) := by
  have l := h.entry e g fit
  have m := q.entry f g' fit
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have same : Quic.ExpandLabel.X86_64.Public t t' := by
    refine ⟨sp,?_,ret⟩
    rw [h.args,q.args,samePointers pub]
    unfold spot bottom
    rw [pub.1]
  obtain ⟨log,u,v,w,z⟩ := Quic.DeriveSecret.X86_64.pair os (expandPC base) t t' l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e le w,q.finish f le' z⟩

theorem derivePair (e : Entry os base s) (f : Entry os base s')
    (g : Grants os base s) (g' : Grants os base s') (pub : Public s s')
    (fit : ra < 429) (pos : done.length = side.start) (pos' : done'.length = side.start)
    (h : ForDerive base s t side ra done) (q : ForDerive base s' t' side ra done') :
    ∃ log u u', Call os base t u log ∧ Call os base t' u' log ∧
      (Phase base s u ra (done ++ keys (input (pointers base s) (count s) s.mem.read) side) ∧
      u.regs.rax = atByte s.regs.rdi side.start + 48) ∧
      (Phase base s' u' ra (done' ++ keys (input (pointers base s') (count s') s'.mem.read) side) ∧
      u'.regs.rax = atByte s'.regs.rdi side.start + 48) := by
  have bound := sideBound side
  have l := h.entry e g fit (by omega)
  have m := q.entry f g' fit (by omega)
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have args : Quic.DeriveKeys.X86_64.pointers (derivePC base) t =
      Quic.DeriveKeys.X86_64.pointers (derivePC base) t' := by
    rw [h.args,q.args,samePointers pub]
    unfold spot bottom
    rw [pub.1]
  have same : Quic.DeriveKeys.X86_64.Public t t' :=
    ⟨sp,congrArg Quic.DeriveKeys.Args.secret args,congrArg Quic.DeriveKeys.Args.dst args,ret⟩
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ :=
    Quic.DeriveKeys.X86_64.equalSustained os (derivePC base) t t' l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e pos w wi,q.finish f pos' z zi⟩

#print axioms expandPair
#print axioms derivePair
end Quic.InitialDerive.X86_64
