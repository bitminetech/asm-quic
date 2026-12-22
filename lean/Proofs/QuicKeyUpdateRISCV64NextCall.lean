import Proofs.QuicKeyUpdateRISCV64Prepared
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights} {i : Nat}

structure ReadyNext (p : Placement) (base : Address) (s t : RAMMachine) : Prop
    extends Prepared p base s t 374 where
  pc : t.regs.get? .PC = some (nextPC base)
  args : Quic.NextRxKeys.RISCV64.pointers (nextPC base) t = nextArgs (pointers base s)

theorem ReadyNext.entry (r : ReadyNext p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.NextRxKeys.RISCV64.Entry p (nextPC base) t perm ∧ Quic.NextRxKeys.RISCV64.Grants p (nextPC base) t perm := by
  obtain ⟨b,grant⟩ := g.next t r.available r.args
  have labels := r.effect.constants e.inputs e.labels
  have allowed : Quic.NextRxKeys.role (Quic.NextRxKeys.RISCV64.pointers (nextPC base) t) (view p t).byteAt = 0 ∨
      Quic.NextRxKeys.role (Quic.NextRxKeys.RISCV64.pointers (nextPC base) t) (view p t).byteAt = 1 := by
    rw [r.args]
    change role (pointers base s) (view p t).byteAt = 0 ∨ role (pointers base s) (view p t).byteAt = 1
    rw [r.effect.roleEq e.inputs]
    exact e.roleValue
  refine ⟨⟨r.pc,b.aligned,b.extent,b.loaded,
    b.code,r.init,by rw [r.spEq];exact r.sp,b.roleAlign,
    b.hpAlign,b.outAlign,allowed,b.padding,
    ?_,b.expandAlign,r.spAligned e,r.room e (by decide),
    r.ret e,b.unique,b.contiguous,b.controls,
    b.fetchRAM,b.readProfile,b.reads,b.stores,
    ?_,?_,b.childAlign,b.expandSep,
    b.tmpSep,b.stackAlias⟩,grant⟩
  · change Quic.ExpandLabel.collect (view p t).byteAt (Quic.NextRxKeys.RISCV64.pointers (nextPC base) t).ku 7 = _
    rw [r.args]
    exact labels.update
  · rw [Quic.NextRxKeys.RISCV64.bottom,r.spEq,r.args]
    exact e.inputs.forNext (smaller e (n:=1824) (by decide)) (scratch e)
  · change Quic.ExpandLabel.collect (view p t).byteAt (Quic.NextRxKeys.RISCV64.pointers (nextPC base) t).pool 22 = _
    rw [r.args]
    exact labels.labels

theorem ReadyNext.visible (r : ReadyNext p base s t) (q : ReadyNext p base x y)
    (e : Entry p base s perm) (f : Entry p base x rights) (pub : Public p s x) :
    Quic.NextRxKeys.RISCV64.Public p t y := by
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have ⟨_,c,_,value⟩ := pub
  have owner := r.connEq.trans (c.trans q.connEq.symm)
  refine ⟨sp,owner,ret,?_⟩
  change role (pointers base t) (view p t).byteAt = role (pointers base y) (view p y).byteAt
  have ht : role (pointers base t) (view p t).byteAt = role (pointers base s) (view p t).byteAt := by
    simp only [role,pointers,r.connEq]
  have hy : role (pointers base y) (view p y).byteAt = role (pointers base x) (view p y).byteAt := by
    simp only [role,pointers,q.connEq]
  rw [ht,hy,r.effect.roleEq e.inputs,q.effect.roleEq f.inputs]
  exact value

theorem ReadyNext.writes (r : ReadyNext p base s t) (e : Entry p base s perm) :
    Quic.NextRxKeys.RISCV64.writes p t i → extra p s i := by
  have dst : Quic.NextRxKeys.RISCV64.dstAt t = conn s+1896 :=
    congrArg (· + 1896) r.connEq
  unfold Quic.NextRxKeys.RISCV64.writes Quic.NextRxKeys.RISCV64.outer Quic.NextRxKeys.RISCV64.extra
    Quic.NextRxKeys.RISCV64.stack Quic.NextRxKeys.RISCV64.bottom
  rw [r.spEq,dst]
  rintro (w|x|y)
  · exact scope192 w
  · exact scope1824 x
  · obtain ⟨j,hj,eq⟩ := y
    have span := e.inputs.span (i:=1896) (k:=48) (by decide) (by decide)
    exact .inr ⟨_,e.inputs.allow (by decide) (by decide) (Quic.HkdfExtract.inside span.bound hj),eq⟩

end Quic.KeyUpdate.RISCV64
