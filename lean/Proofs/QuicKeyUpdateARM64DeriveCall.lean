import Proofs.QuicKeyUpdateARM64Children
import Proofs.QuicInstallKeysARM64Bridge
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}

structure ReadyTx (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = childPC base
  link : reg t 30 = base+436
  params : Quic.DeriveKeys.ARM64.pointers (childPC base) t = derive (pointers base s) s.mem.read8

theorem ReadyTx.addr (r : ReadyTx base s t) :
    reg t 1 = reg s 19+1656 := congrArg Quic.DeriveKeys.Args.dst r.params

theorem ReadyTx.apart (r : ReadyTx base s t) (e : Entry base s)
    (f : above s a) (w : ¬writable (pointers base s) a) :
    Quic.DeriveKeys.ARM64.clear t a := by
  refine ⟨?_,?_⟩
  · unfold Quic.DeriveKeys.ARM64.free
    unfold above at f
    rw [r.sp,innerNat e]
    have := e.room
    omega
  · change ¬within (reg t 1) 48 a
    rw [r.addr]
    exact fun h => w (e.inputs.allow (i:=1656) (k:=48) (by decide) (by decide) h)

theorem ReadyTx.entry (r : ReadyTx base s t) (e : Entry base s) (g : Grants os base s) :
    Quic.DeriveKeys.ARM64.Entry (childPC base) t ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t := by
  obtain ⟨code,rd,wr,pad,rest⟩ := g.derive t r.available r.params
  refine ⟨⟨r.pc,r.live,r.align e,?_,g.childEnd,code,?_,rd,wr,?_,?_,pad⟩,rest⟩
  · rw [r.sp,innerNat e];have := e.room;omega
  · intro i hi
    obtain ⟨f,w⟩ := g.childFree _ hi
    rw [scopeEq base] at w
    exact r.apart e (by unfold above;unfold free at f;omega) w
  · rw [Quic.DeriveKeys.ARM64.bottom,r.sp,r.params]
    exact e.inputs.forDerive (smaller e (n:=1504) (by decide)) _
  · rw [r.params]
    exact ((r.frame e).constants e.inputs e.labels).labels

theorem ReadyTx.visible (r : ReadyTx base s t) (q : ReadyTx base x y)
    (pub : Public s x) : Quic.DeriveKeys.ARM64.Public t y := by
  have h : role (pointers base s) s.mem.read8 = role (pointers base x) x.mem.read8 := by
    have w := pub.2.2.2
    rw [wordRead,wordRead] at w
    exact w
  have eq : Quic.DeriveKeys.ARM64.pointers (childPC base) t =
      Quic.DeriveKeys.ARM64.pointers (childPC base) y := by
    rw [r.params,q.params,derive,derive,ownSlot,ownSlot,h,samePointers pub]
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.link.trans q.link.symm⟩
  rw [r.sp,q.sp,inner,inner,pub.1]

def AfterTx (base : Address) (s t u : State) :=
  Resident base s u ∧ u.pc = base+436 ∧ reg u 21 = reg t 21 ∧
    Quic.DeriveKeys.Post (inner s-1504) 1504 (derive (pointers base s) s.mem.read8) t.mem.read8 u.mem.read8 ∧
    ∀ a : Address, (inner s).toNat ≤ a.toNat → ¬within (reg s 19+1656) 48 a → u.mem.cells a = t.mem.cells a

theorem ReadyTx.finish (r : ReadyTx base s t) (e : Entry base s) {log}
    (run : Quic.DeriveKeys.ARM64.RunTo os (childPC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.DeriveKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    AfterTx base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,_,regs,post⟩ := run
  rw [Quic.DeriveKeys.ARM64.bottom,r.sp,r.params] at post
  refine ⟨r.advance e sp live regs keep (fun a f w => cells a (r.apart e f w)),
    pc.trans r.link,regs 2,post,?_⟩
  intro a f w
  apply cells
  refine ⟨.inr (by rw [r.sp];exact f),?_⟩
  change ¬within (reg t 1) 48 a
  rw [r.addr]
  exact w

theorem txPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyTx base s t) (q : ReadyTx base x y) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧ AfterTx base s t u ∧ AfterTx base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ :=
    Quic.DeriveKeys.ARM64.equalSustained os (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi wc,q.finish f z zi zc⟩

end Quic.KeyUpdate.ARM64
