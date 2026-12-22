import Proofs.QuicMaybeKeyUpdateRISCV64Decision
import Expected.QuicMaybeKeyUpdateRISCV64Resources
import Proofs.QuicKeyUpdateRISCV64Equal

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

theorem Ready.spEq (r : Ready p base s t) : stackPointer t = stack s := by
  have h : t.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,h]

theorem Ready.connEq (r : Ready p base s t) : conn t = conn s := by
  have h : t.regs.get? .x9 = some (conn s) := r.owner
  simp [conn,h]

def front (p : Placement) (base : Address) (s : RAMMachine) :=
  pathLog p base s ++ [quiet base 102]

structure Started (p : Placement) (base : Address) (s t : RAMMachine) : Prop extends Ready p base s t where
  link : Quic.TlsHash.RISCV64.link t = offset base 106

theorem stackAlign (e : Entry p base s perm) : (stack s).toNat % 16 = 0 := by
  rw [stackNat e]
  have := e.spAligned
  have := e.lower
  omega

theorem even (e : Entry p base s perm) (al : i % 2 = 0) :
    (offset base i).toNat % 2 = 0 := by
  have := e.aligned
  unfold offset
  rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem prepare (e : Entry p base s perm) (g : Grants p base s perm) (yes : due (control p s)) :
    ∃ t, Path base s (front p base s) t ∧ Started p base s t ∧
      Quic.KeyUpdate.RISCV64.Entry p (updatePC base) t perm ∧
      Quic.KeyUpdate.RISCV64.Grants p (updatePC base) t perm := by
  obtain ⟨t,path,r,pos⟩ := decision e
  rw [if_pos yes] at pos
  have call := pos.invoke (target:=updatePC base) (by have := e.updateAlign;omega) e site102
    (by simp only [updatePC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (updatePC base) 106 t
  have next : Ready p base s u := by
    refine r.move rfl (invokedWord r.sp (by decide)) (invokedWord r.owner (by decide))
      (invokedWord r.state (by decide)) ?_ ?_
    · unfold u invoked stage
      repeat apply Native.initialized_put
      exact r.init
    · exact accessPut (accessPut (accessPut (stageFrame pos _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have ret : u.regs.get? .x1 = some (offset base 106) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have loc : link u = offset base 106 := by simp [link,ret]
  have a := g.update u next.spEq next.connEq next.frame
  refine ⟨u,path.trans call,⟨next,loc⟩,⟨read_put _ _ _,e.updateAlign,a.extent,a.loaded,a.code,next.init,
    ?_,a.roleValue,a.phaseValue,a.childAlign,a.nextAlign,a.expandAlign,a.copyAlign,?_,?_,?_,
    a.unique,a.contiguous,a.controls,a.fetchRAM,a.readProfile,a.reads,a.stores,a.inputs,a.labels,
    a.expandSep,a.tmpSep,a.stackAlias⟩,a.grants⟩
  · rw [next.spEq];exact next.sp
  · rw [next.spEq];exact stackAlign e
  · rw [next.spEq,stackNat e];have := e.lower;omega
  · rw [loc];exact even e (by decide)

theorem Started.role (r : Started p base s t) (e : Entry p base s perm) :
    Quic.KeyUpdate.role (Quic.KeyUpdate.RISCV64.pointers 0 t) (view p t).byteAt =
      Quic.KeyUpdate.role (pointers 0 s) (view p s).byteAt := by
  change Quic.CrxTouches.Registered.read64 _ (conn t+16) = _
  rw [r.toReady.connEq]
  exact (wordRead (view p t) (conn s+16)).symm.trans (r.toReady.field e (i:=16) (by decide))

theorem Started.public {other} (r : Started p base s t) (q : Started p base x y)
    (e : Entry p base s perm) (f : Entry p base x other) (pub : Public p s x) :
    Quic.KeyUpdate.RISCV64.Public p t y := by
  refine ⟨?_,r.toReady.connEq.trans (pub.2.1.trans q.toReady.connEq.symm),r.link.trans q.link.symm,?_⟩
  · rw [r.toReady.spEq,q.toReady.spEq,stack,stack,pub.1]
  · exact (r.role e).trans (pub.2.2.2.2.2.2.trans (q.role f).symm)

theorem actual {log} (exec : Quic.KeyUpdate.RISCV64.Run p base s perm log) :
    ∃ out, Quic.KeyUpdate.RISCV64.RunTo p base s out perm log := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,u,v,out,steps⟩ := exec
  exact ⟨out,a,b,c,d,e,f,g,h,i,j,k,l,m,n,u,v,steps⟩

end Quic.MaybeKeyUpdate.RISCV64
