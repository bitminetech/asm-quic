import Proofs.QuicHandshakeKeysRISCV64Prepared
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights} {i : Nat}

structure ReadyInstall (p : Placement) (base : Address) (s t : RAMMachine) : Prop
    extends Prepared p base s t 106 where
  pc : t.regs.get? .PC = some (installPC base)
  args : Quic.InstallKeys.RISCV64.pointers (installPC base) t = pair (pointers base s)

theorem ReadyInstall.entry (r : ReadyInstall p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.InstallKeys.RISCV64.Entry p (installPC base) t perm ∧ Quic.InstallKeys.RISCV64.Grants p (installPC base) t perm := by
  obtain ⟨b,grant⟩ := g.install t r.available r.args
  have labels := r.effect.constants e.inputs e.labels
  have allowed : Quic.InstallKeys.role (Quic.InstallKeys.RISCV64.pointers (installPC base) t) (view p t).byteAt = 0 ∨
      Quic.InstallKeys.role (Quic.InstallKeys.RISCV64.pointers (installPC base) t) (view p t).byteAt = 1 := by
    rw [r.args]
    change role (pointers base s) (view p t).byteAt = 0 ∨ role (pointers base s) (view p t).byteAt = 1
    rw [r.effect.role e.inputs]
    exact e.roleValue
  refine ⟨⟨r.pc,b.aligned,b.extent,b.loaded,
    b.code,r.init,by rw [r.spEq];exact r.sp,b.roleAlign,
    b.flagsAlign,allowed,b.padding,b.mul,
    r.spAligned e,r.room e (by decide),r.ret e,b.unique,
    b.contiguous,b.controls,b.fetchRAM,b.readProfile,
    b.reads,b.stores,?_,?_,
    b.childAlign,b.expandSep,b.stackAlias⟩,grant⟩
  · rw [Quic.InstallKeys.RISCV64.bottom,r.spEq,r.args]
    exact e.inputs.installation (smaller e (n:=1744) (by decide))
  · exact labels.pool

theorem ReadyInstall.visible (r : ReadyInstall p base s t) (q : ReadyInstall p base x y)
    (e : Entry p base s perm) (f : Entry p base x rights) (pub : Public p s x) :
    Quic.InstallKeys.RISCV64.Public p t y := by
  have ⟨sp,ret⟩ := r.public q.toPrepared pub
  have ⟨_,c,block,size,_,value⟩ := pub
  have owner := r.connEq.trans (c.trans q.connEq.symm)
  have eq := r.args.trans ((congrArg pair (samePointers pub base)).trans q.args.symm)
  refine ⟨sp,owner,congrArg Quic.InstallKeys.Args.index eq,congrArg Quic.InstallKeys.Args.client eq,
    congrArg Quic.InstallKeys.Args.server eq,ret,?_⟩
  change role (pointers base t) (view p t).byteAt = role (pointers base y) (view p y).byteAt
  have ht : role (pointers base t) (view p t).byteAt = role (pointers base s) (view p t).byteAt := by
    simp only [role,pointers,r.connEq]
  have hy : role (pointers base y) (view p y).byteAt = role (pointers base x) (view p y).byteAt := by
    simp only [role,pointers,q.connEq]
  rw [ht,hy,r.effect.role e.inputs,q.effect.role f.inputs]
  exact value

theorem ReadyInstall.writes (r : ReadyInstall p base s t) :
    Quic.InstallKeys.RISCV64.writes p t i → extra p s i := by
  have flags : Quic.InstallKeys.RISCV64.flagsAt t = conn s+840 := by
    have eq : Quic.InstallKeys.RISCV64.flagsAt t =
        Quic.InstallKeys.record (Quic.InstallKeys.RISCV64.pointers (installPC base) t) := by
      simp only [Quic.InstallKeys.RISCV64.flagsAt,Quic.InstallKeys.record,Quic.InstallKeys.space,
        Quic.InstallKeys.RISCV64.pointers] <;> rfl
    rw [eq,r.args,flagAddr];rfl
  have keys : Quic.InstallKeys.output (Quic.InstallKeys.RISCV64.pointers 0 t) = conn s+1112 := by
    change atByte (Quic.InstallKeys.RISCV64.flagsAt t) 272 = _
    rw [flags,atByte,BitVec.add_assoc];rfl
  unfold Quic.InstallKeys.RISCV64.writes Quic.InstallKeys.RISCV64.outer Quic.InstallKeys.RISCV64.extra
    Quic.InstallKeys.RISCV64.stack Quic.InstallKeys.RISCV64.bottom
  rw [r.spEq,flags,keys]
  rintro (w|x|y|z)
  · exact scope112 w
  · exact scope1744 x
  · exact .inr (.inr (.inr (.inr (.inr (.inl y)))))
  · exact .inr (.inr (.inr (.inr (.inl z))))

end Quic.HandshakeKeys.RISCV64
