import Proofs.QuicInitialDeriveRISCV64Return

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


variable {s' t' : RAMMachine} {done' : List UInt8} {rights : Native.Rights}

theorem samePointers (pub : Public p s s') : pointers base s = pointers base s' := by
  unfold pointers
  rw [pub.2.1,pub.2.2.1]

theorem Issued.publicArgs (h : Issued p base s t ra done) (q : Issued p base s' t' ra done')
    (pub : Public p s s') : stackPointer t = stackPointer t' ∧ Quic.TlsHash.RISCV64.link t = Quic.TlsHash.RISCV64.link t' := by
  refine ⟨?_,h.returnEq.trans q.returnEq.symm⟩
  rw [h.pointer,q.pointer,stack,stack,pub.1]

theorem expandPair (e : Entry p base s perm) (f : Entry p base s' rights)
    (g : Grants p base s perm) (g' : Grants p base s' rights) (pub : Public p s s')
    (fit : ra%2 = 0) (le : done.length ≤ 96) (le' : done'.length ≤ 96)
    (h : ForExpand p base s t side ra done) (q : ForExpand p base s' t' side ra done') :
    ∃ log u u', Update p base t u perm log ∧ Update p base t' u' rights log ∧
      (Phase p base s u ra done ∧ keyAt p base s u side) ∧
      (Phase p base s' u' ra done' ∧ keyAt p base s' u' side) := by
  have l := h.entry e g le fit
  have m := q.entry f g' le' fit
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have same : Quic.ExpandLabel.RISCV64.Public p t t' := by
    refine ⟨sp,?_,ret⟩
    rw [h.args,q.args,samePointers pub]
    unfold slot stack
    rw [pub.1]
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ :=
    Quic.ExpandLabel.RISCV64.equalInitialized p (expandPC base) t t' perm rights l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e le w wi,q.finish f le' z zi⟩

theorem derivePair (e : Entry p base s perm) (f : Entry p base s' rights)
    (g : Grants p base s perm) (g' : Grants p base s' rights) (pub : Public p s s')
    (fit : ra%2 = 0) (pos : done.length = side.start) (pos' : done'.length = side.start)
    (h : ForDerive p base s t side ra done) (q : ForDerive p base s' t' side ra done') :
    ∃ log u u', Call p base t u perm log ∧ Call p base t' u' rights log ∧
      (Phase p base s u ra (done ++ keys (input (pointers base s) (count p s) (view p s).byteAt) side) ∧
      u.regs.get? .x10 = some (atByte (dst s) side.start + 48)) ∧
      (Phase p base s' u' ra (done' ++ keys (input (pointers base s') (count p s') (view p s').byteAt) side) ∧
      u'.regs.get? .x10 = some (atByte (dst s') side.start + 48)) := by
  have bound := sideBound side
  have l := h.entry e g (by omega) fit
  have m := q.entry f g' (by omega) fit
  obtain ⟨sp,ret⟩ := h.publicArgs q.toIssued pub
  have args : Quic.DeriveKeys.RISCV64.pointers (derivePC base) t =
      Quic.DeriveKeys.RISCV64.pointers (derivePC base) t' := by
    rw [h.args,q.args,samePointers pub]
    unfold slot stack
    rw [pub.1]
  have same : Quic.DeriveKeys.RISCV64.Public t t' :=
    ⟨sp,congrArg Quic.DeriveKeys.Args.secret args,congrArg Quic.DeriveKeys.Args.dst args,ret⟩
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ :=
    Quic.DeriveKeys.RISCV64.equalSustained (derivePC base) p t t' perm rights l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,h.finish e pos w wi,q.finish f pos' z zi⟩

#print axioms expandPair
#print axioms derivePair
end Quic.InitialDerive.RISCV64
