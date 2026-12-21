import Proofs.QuicFrameAckParsed
import Proofs.QuicFrameAckDecoderRegions
import Expected.QuicOnAckRegions

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.TPRead.Registered (readsImage)

set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

variable {p : Profile} {b : Buffers} {a : OnAck.Registered.Buffers}
    {v : Address} {m t u : Bytes} {xs ys : Slots}

namespace RecoveryLayout
variable (h : RecoveryLayout p b a)
include h

theorem state : a.state = b.state := by
  rw [OnAck.Registered.Buffers.state,h.arena,h.extent];rfl

theorem bottom : a.stackBase p = b.stackBase p := by
  rw [OnAck.Registered.Buffers.stackBase,h.sp,childSP,Buffers.fp,Buffers.stackBase,
    writable,depth,BitVec.ofNat_add,BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.add_assoc]

theorem stackSub : inside (b.scratch p) (a.stackBase p) (OnAck.Registered.writable p+p.stack) := by
  simp only [inside,Buffers.scratch,h.bottom,writable,depth]
  omega

theorem scratchSub : inside (b.scratch p) (a.stackBase p) (OnAck.Registered.writable p) := by
  simp only [inside,Buffers.scratch,h.bottom,writable,depth]
  omega

theorem argsSub (g : Geometry p b) : inside (b.scratch p) a.request 32 := by
  rw [h.request]
  exact g.frameWord (off := ackAt p) (by cases p <;> decide) (by decide)

theorem pairSub (g : Geometry p b) : inside b.workspace a.ranges a.rangeExtent := by
  rw [h.addr,h.size]
  exact g.workHit (d := 128) (by decide) (by decide)

theorem writableSub (ok : OnAck.Registered.Writable p a v) : Writable p b v := by
  rcases ok with left|right
  · rw [h.state] at left
    exact .inl left
  · exact .inr (.inr (.inr (submem h.scratchSub right)))

theorem fixed (ok : untouched p b v) : OnAck.Registered.untouched p a v := by
  rw [OnAck.Registered.untouched,h.state]
  exact ⟨ok _ (by simp),fun hit => ok _ (by simp) (submem h.scratchSub hit)⟩

theorem localFixed (g : Geometry p b) (ok : (b.locals p).Contains v) :
    OnAck.Registered.untouched p a v := by
  rw [OnAck.Registered.untouched,h.state]
  refine ⟨fun bad => g.stateLocals v bad ok,?_⟩
  have below := g.below
  have fp := g.fp_nat
  have base := g.child_nat
  unfold writable depth at below
  simp only [Region.Contains,OnAck.Registered.Buffers.scratch,h.bottom,Buffers.locals,depth] at *
  omega

theorem kept (g : Geometry p b) (bank : Working p b m t xs ys)
    (same : ∀ v : Address, OnAck.Registered.untouched p a v → u v.toNat = t v.toNat) :
    Saved p b u xs ∧ (∀ v : Address, untouched p b v → u v.toNat = m v.toNat) := by
  have saved := bank.bank.keep g.frameValid (t := u) (fun v hv => same _ (h.localFixed g hv))
  exact ⟨⟨saved.value⟩,fun v hv => (same v (h.fixed hv)).trans (bank.fixed v hv)⟩

end RecoveryLayout

def recoverSite (p : Profile) := Call.recover.index p
def recoverEdge (p : Profile) := (callSite (recoverSite p)).edge
def recoverWindow (p : Profile) :=
  (recoverEdge p).setup ++ (recoverEdge p).call ++ (recoverEdge p).resume
def recoverOff (p : Profile) := Call.recover.offset p - (recoverEdge p).setup.length

theorem recoveryBinding {l : Load p} {calls : Calls p}
    (layout : RecoveryLayout p b a) (g : Geometry p b)
    (base : l.linkedEntry = (linkMap p).entry) (loc : Located l calls b) (link : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (image : readsImage read b.entry (fetchImage p))
    (run : ∀ v n, inside (b.code p) v n → exec v n) :
    OnAck.Registered.callerBinding (calls (recoverSite p)) a read exec := by
  have entry : (callSite (recoverSite p)).entry = (OnAck.Registered.linkMap p).entry := by
    cases p <;> rfl
  have mem : recoverEdge p ∈ (OnAck.Registered.linkMap p).incoming := by
    cases p <;> exact List.Mem.head _
  have whereCall := Call.recover.atCall base loc link
  have len : (recoverEdge p).setup.length ≤ Call.recover.offset p := by cases p <;> decide +kernel
  have insideCall : Call.recover.offset p + p.callLength ≤ (fetchImage p).length := by
    cases p <;> decide +kernel
  have start : (calls (recoverSite p)).actualCall - BitVec.ofNat 64 (recoverEdge p).setup.length =
      b.entry + BitVec.ofNat 64 (recoverOff p) := by
    rw [recoverSite,whereCall,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    cases p <;> rfl
  have window : inside (b.code p) (b.entry + BitVec.ofNat 64 (recoverOff p)) (recoverWindow p).length :=
    inside_offset g.code (d := recoverOff p)
      (by change recoverOff p + _ ≤ (fetchImage p).length;cases p <;> decide +kernel)
      (by cases p <;> decide +kernel)
  refine ⟨(link _).1.trans entry,recoverEdge p,mem,(link _).2.1,?_,?_⟩
  · have pos : (b.entry + BitVec.ofNat 64 (Call.recover.offset p)).toNat =
        b.entry.toNat + Call.recover.offset p :=
      offset_nat g.code insideCall (by cases p <;> decide)
    rw [recoverSite,whereCall,pos]
    omega
  · change (Region.mk _ (recoverWindow p).length).Valid ∧ _
    rw [start]
    refine ⟨subvalid g.code window,?_,?_,?_,?_,run _ _ window,loadedWindow image ?_⟩
    · rw [layout.state]
      exact fun v hv hc => g.codeProtected (submem window hc) _ (by simp) hv
    · exact fun v hv hc => g.codeProtected (submem window hc) _ (by simp)
        (submem (layout.argsSub g) hv)
    · exact fun v hv hc => g.codeProtected (submem window hc) _ (by simp)
        (submem layout.stackSub hv)
    · exact fun v hv hc => g.codeProtected (submem window hc) _ (by simp)
        (submem (layout.pairSub g) hv)
    · cases p <;> decide +kernel

end Quic.FrameAck.Registered
