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


variable {x y : RAMMachine} {off : Nat}


structure ReadyTx (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Prepared p base s t 358 where
  pc : t.regs.get? .PC = some (childPC base)
  params : Quic.DeriveKeys.RISCV64.pointers (childPC base) t =
    derive (pointers base s) (view p s).byteAt

theorem ReadyTx.dst (r : ReadyTx p base s t) :
    Quic.DeriveKeys.RISCV64.dstPtr t = conn s+1656 := congrArg Quic.DeriveKeys.Args.dst r.params

theorem ReadyTx.writes {i : Nat} (r : ReadyTx p base s t) (e : Entry p base s perm) :
    Quic.DeriveKeys.RISCV64.writes p t i → extra p s i := by
  unfold Quic.DeriveKeys.RISCV64.writes Quic.DeriveKeys.RISCV64.outer Quic.DeriveKeys.RISCV64.extra
    Quic.DeriveKeys.RISCV64.stack Quic.DeriveKeys.RISCV64.bottom
  rw [r.spEq,r.dst]
  rintro (x|x|⟨j,hj,eq⟩)
  · exact scope112 x
  · exact scope1632 x
  · have span := e.inputs.span (i:=1656) (k:=48) (by decide) (by decide)
    exact .inr ⟨_,e.inputs.allow (by decide) (by decide) (Quic.HkdfExtract.inside span.bound hj),eq⟩

theorem ReadyTx.entry (r : ReadyTx p base s t) (e : Entry p base s perm)
    (g : Grants p base s perm) :
    Quic.DeriveKeys.RISCV64.Entry p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm := by
  obtain ⟨b,grant⟩ := g.derive t r.available r.params
  refine ⟨⟨r.pc,e.childAlign,b.extent,b.loaded,b.code,r.init,?_,?_,r.spAligned e,r.room e (by decide),
    r.ret e,b.unique,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,?_,?_,b.expandAlign,
    b.expandSep,b.stackAlias⟩,grant⟩
  · rw [r.spEq];exact r.sp
  · rw [r.dst,BitVec.add_assoc]
    change (field (pointers base s) 1684).toNat % 4 = 0
    rw [e.inputs.loc (by decide)]
    have := e.inputs.aligned
    omega
  · rw [Quic.DeriveKeys.RISCV64.bottom,r.spEq,r.params]
    exact e.inputs.forDerive (smaller e (n:=1632) (by decide)) _
  · rw [r.params];exact (r.effect.constants e.inputs e.labels).labels

theorem ReadyTx.visible (r : ReadyTx p base s t)
    (q : ReadyTx p base x y) (pub : Public p s x) : Quic.DeriveKeys.RISCV64.Public t y := by
  have roles : role (pointers base s) (view p s).byteAt = role (pointers base x) (view p x).byteAt := pub.2.2.2
  have arg : derive (pointers base s) (view p s).byteAt = derive (pointers base x) (view p x).byteAt := by
    unfold derive ownSlot
    rw [roles,samePointers pub]
  have eq := r.params.trans (arg.trans q.params.symm)
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  exact ⟨sp,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,ret⟩

def AfterTx (p : Placement) (base : Address) (s t u : RAMMachine) :=
  Resident p base s u ∧ At p base s u 358 ∧ u.regs.get? .x19 = t.regs.get? .x19 ∧
    Quic.DeriveKeys.Post (stack s-1632) 1632 (derive (pointers base s) (view p s).byteAt)
      (view p t).byteAt (view p u).byteAt

theorem ReadyTx.finish (r : ReadyTx p base s t) (e : Entry p base s perm)
    (init : Native.Initialized v) {log}
    (run : Quic.DeriveKeys.RISCV64.RunTo p (childPC base) t v perm log) :
    AfterTx p base s t v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t v (extra p s) := frame_weaken frame (fun _ => r.writes e)
  rw [Quic.DeriveKeys.RISCV64.bottom,r.spEq,r.params] at post
  refine ⟨r.resume e sp regs init recent ?_,
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame
      (frame_weaken recent (fun _ w => .inr w))⟩,regs 4 (by decide),post⟩
  intro a far w
  apply post.frame _ (fun h => far (smaller e (n:=1632) (by decide) _ h))
  rw [Quic.DeriveKeys.length]
  exact fun h => w (e.inputs.allow (i:=1656) (k:=48) (by decide) (by decide) h)

theorem txPair {rights : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadyTx p base s t) (q : ReadyTx p base x y) :
    ∃ log u v, Call p base t u perm log ∧ Call p base y v rights log ∧
      AfterTx p base s t u ∧ AfterTx p base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveKeys.RISCV64.equalSustained
    (childPC base) p t y perm rights l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e wi w,q.finish f zi z⟩


end Quic.KeyUpdate.RISCV64
