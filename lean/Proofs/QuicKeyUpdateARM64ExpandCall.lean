import Proofs.QuicDeriveSecretARM64Bridge
import Proofs.QuicKeyUpdateARM64Children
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

structure ReadyExpand (base : Address) (s t : State) (d : Side) (ra : Address) : Prop extends Resident base s t where
  pc : t.pc = expandPC base
  link : reg t 30 = ra
  args : Quic.ExpandLabel.ARM64.pointers t = KeyUpdate.expand (pointers base s) d

theorem ReadyExpand.entry (r : ReadyExpand base s t d ra) (e : Entry base s) (g : Grants os base s) :
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) t := by
  have h := g.expand t r.available d r.args
  refine ⟨r.pc,r.live,r.align e,?_,?_,
    h.secretRead,h.labelRead,h.contextRead,h.outputWrite,h.codeEnd,
    h.code,h.codeFree,h.copyExtent,h.copyLoaded,h.copyFree,
    h.stackRead,h.stackWrite,h.shaExtent,h.shaLoaded,h.shaFree,
    h.crypto⟩
  · rw [r.sp,innerNat e];have := e.room;omega
  · rw [Quic.ExpandLabel.ARM64.bottom,r.sp,r.args]
    have c := smaller e (n:=1408) (by decide)
    exact e.inputs.forExpand c d (tempSpan e)

def AfterExpand (base : Address) (s t u : State) (d : Side) (ra : Address) :=
  Resident base s u ∧ u.pc = ra ∧
    Quic.ExpandLabel.Post (inner s-1408) 1408 (KeyUpdate.expand (pointers base s) d) t.mem.read8 u.mem.read8 ∧
    reg u 21 = reg t 21 ∧ reg u 22 = reg t 22 ∧ reg u 23 = reg t 23

theorem ReadyExpand.finish (r : ReadyExpand base s t d ra) (e : Entry base s) {log}
    (l : Quic.ExpandLabel.ARM64.Entry os (expandPC base) t)
    (run : Quic.ExpandLabel.ARM64.RunTo os (expandPC base) t u log)
    (h : Quic.ExpandLabel.ARM64.Stable t u.mem) : AfterExpand base s t u d ra := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,ret,regs,post⟩,_⟩ := run
  rw [Quic.ExpandLabel.ARM64.bottom,r.sp,r.args] at post
  refine ⟨r.advance e sp live regs h.keep ?_,pc.trans r.link,post,regs 2,regs 3,regs 4⟩
  intro a far w
  apply h.clearRead l
  refine ⟨?_,?_⟩
  · unfold Quic.ExpandLabel.ARM64.stackFree
    rw [r.sp,innerNat e]
    unfold above at far
    omega
  · have dst : reg t 6 = inner s := congrArg Quic.ExpandLabel.Args.dst r.args
    have size : reg t 5 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
    change ¬within (reg t 6) (reg t 5).toNat a
    rw [dst,size]
    change ¬within (inner s) 32 a
    have := e.room
    have := innerNat e
    unfold above at far
    unfold within
    omega

theorem expandPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : ReadyExpand base s t d ra) (q : ReadyExpand base x y d ra) :
    ∃ log u v, Update os base t u log ∧ Update os base y v log ∧
      AfterExpand base s t u d ra ∧ AfterExpand base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  have same : Quic.ExpandLabel.ARM64.Public t y :=
    ⟨by rw [r.sp,q.sp,inner,inner,pub.1],by rw [r.args,q.args,samePointers pub],r.link.trans q.link.symm⟩
  obtain ⟨log,u,v,⟨w,wi⟩,⟨z,zi⟩⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) t y l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e l w wi,q.finish f m z zi⟩

end Quic.KeyUpdate.ARM64
