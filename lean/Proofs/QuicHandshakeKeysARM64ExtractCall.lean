import Proofs.QuicHandshakeKeysARM64Bridge
import Proofs.QuicHandshakeKeysARM64Children
namespace Quic.HandshakeKeys.ARM64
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

def extractArgs (last : Bool) (p : Args) :=
  if last then finalArgs p else HandshakeKeys.initial p

variable {last : Bool}

structure ReadyExtract (base : Address) (s t : State) (last : Bool) (ra : Address) : Prop extends Resident base s t where
  pc : t.pc = extractPC base
  link : reg t 30 = ra
  args : Quic.HkdfExtract.ARM64.pointers t = extractArgs last (pointers base s)

theorem ReadyExtract.entry (r : ReadyExtract base s t last ra) (e : Entry base s) (g : Grants os base delta s) :
    Quic.HkdfExtract.ARM64.Entry os (extractPC base) t := by
  have h := g.extract t r.available (by rw [r.args];cases last <;> simp [extractArgs])
  refine ⟨r.pc,r.live,r.align e,?_,?_,
    h.sourceRead,h.outputWrite,h.codeEnd,h.code,h.codeFree,
    h.copyExtent,h.copyLoaded,h.copyFree,h.zeroExtent,h.zeroLoaded,
    h.zeroFree,h.stackRead,h.stackWrite,h.shaExtent,h.shaLoaded,
    h.shaFree,h.crypto⟩
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [Quic.HkdfExtract.ARM64.bottom,r.sp,r.args]
    have c := smaller e (n:=1200) (by decide)
    cases last
    · exact e.inputs.start c
    · exact e.inputs.finish c

def AfterExtract (base : Address) (s t u : State) (last : Bool) (ra : Address) :=
  Resident base s u ∧ u.pc = ra ∧ reg u 0 = 0 ∧
    Quic.HkdfExtract.Post (stack s-1200) 1200 (extractArgs last (pointers base s)) t.mem.read8 u.mem.read8

theorem ReadyExtract.finish (r : ReadyExtract base s t last ra) (e : Entry base s) {log}
    (l : Quic.HkdfExtract.ARM64.Entry os (extractPC base) t)
    (run : Quic.HkdfExtract.ARM64.RunTo os (extractPC base) t u log)
    (h : Quic.HkdfExtract.ARM64.Stable t u.mem) : AfterExtract base s t u last ra := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,ret,regs,post⟩,_⟩ := run
  rw [Quic.HkdfExtract.ARM64.bottom,r.sp,r.args] at post
  refine ⟨r.advance e sp live regs h.keep ?_,pc.trans r.link,ret,post⟩
  intro a far w
  apply h.clearRead l
  refine ⟨?_,?_⟩
  · unfold Quic.HkdfExtract.ARM64.stackFree
    rw [r.sp,stackNat e]
    unfold above at far
    omega
  · have dst : reg t 2 = (extractArgs last (pointers base s)).dst :=
      congrArg Quic.HkdfExtract.Inputs.dst r.args
    change ¬within (reg t 2) 32 a
    rw [dst]
    cases last
    · change ¬within (tls s+88) 32 a
      intro busy
      apply w
      left;left;right
      change within (tls s+88) 96 a
      unfold within at *
      omega
    · exact fun x => w (.inr x)

theorem extractPair (e : Entry base s) (f : Entry base x)
    (g : Grants os base delta s) (j : Grants os base delta x) (pub : Public s x)
    (r : ReadyExtract base s t last ra) (q : ReadyExtract base x y last ra) :
    ∃ log u v, Extract os base t u log ∧ Extract os base y v log ∧
      AfterExtract base s t u last ra ∧ AfterExtract base x y v last ra := by
  have l := r.entry e g
  have m := q.entry f j
  have same : Quic.HkdfExtract.ARM64.Public t y :=
    ⟨by rw [r.sp,q.sp,stack,stack,pub.1],by rw [r.args,q.args,samePointers pub],r.link.trans q.link.symm⟩
  obtain ⟨log,u,v,⟨w,wi⟩,⟨z,zi⟩⟩ := Quic.HkdfExtract.ARM64.pairTo os (extractPC base) t y l m same
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e l w wi,q.finish f m z zi⟩

end Quic.HandshakeKeys.ARM64
