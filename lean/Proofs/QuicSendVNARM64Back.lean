import Proofs.QuicSendVNARM64Random
import Proofs.QuicSendVNAdvance
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


def changed (s : State) := advanced s.mem.read8 s.mem.read64 (pointers s)

structure Drawn (base : Address) (s t : State) : Prop where
  atSite : At base s t 232 (changed s)
  slot : reg t 22 = (data s).slot
  packet : reg t 24 = (data s).slot+64
  prefixData : Prefix (data s) (pointers s) s.mem.read8 t.mem.read8
  firstByte : UInt8.ofBitVec (t.mem.read8 ((data s).slot+64)) =
    nonceByte s.mem.read8 s.mem.read64 (pointers s)

theorem drawingBack (e : Entry os base s) (h : Drawing base s t) {pre body post}
    (run : Quic.Random.ARM64.CallRun (randomPC base) (disp os) t pre body post u) :
    Drawn base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,live,sp,nv,rights,effect,frame⟩ := run
  have top : t.sp.toNat = s.sp.toNat-144 := by rw [h.sp,stackNat e]
  have lo := e.room
  have dst : Quic.Random.ARM64.dst t = (data s).slot+64 := h.dst
  rw [h.key,dst,h.countNat] at effect
  have same : Changed (away (pointers s) (stackFree s)) (offset (data s).slot 64) 1 t.mem.read8 u.mem.read8 := by
    intro a free sep
    have ca : Quic.Random.ARM64.clearAt t a := by
      refine ⟨h.safe e free.1,?_,?_⟩
      · rw [Quic.Random.ARM64.other,h.counter];exact free.2
      · rw [Quic.Random.ARM64.away,dst,h.countNat];exact sep
    simp only [Memory.read8,frame a ca]
  have prior := initialDraw e.geometry h.ready.slot h.ready.reserved (endian s.mem) (endian t.mem)
    (fun a ha => by simp only [Memory.read8,h.ready.stable.clearRead e ha])
  obtain ⟨res,head,first⟩ := afterDraw e.geometry h.ready.slot h.ready.reserved h.prefixData
    (endian _) prior effect same
  have stable : Stable s u.mem := by
    refine ⟨h.ready.stable.keep.trans rights,?_⟩
    intro a ha
    refine (frame a ?_).trans (h.ready.stable.frame a ha)
    rcases ha with free | saved
    · exact h.clear e free
    have inside : ¬stackFree s a := by unfold stackFree;omega
    refine ⟨by unfold Quic.Random.ARM64.free;omega,?_,?_⟩
    · rw [Quic.Random.ARM64.other,h.counter,e.geometry.ctrNat]
      apply Classical.byContradiction
      intro contra
      exact inside (e.geometry.node.allowedAt _ (by omega)).1
    · rw [Quic.Random.ARM64.away,dst,h.countNat]
      apply Classical.byContradiction
      intro contra
      exact inside (h.ready.slot.dstSlice.allowedAt a (by omega)).1
  exact ⟨⟨pc.trans h.ret,live,sp.trans h.sp,
    (show reg u 20 = reg t 20 from nv ⟨1,by decide⟩).trans h.header,
    (show reg u 21 = reg t 21 from nv ⟨2,by decide⟩).trans h.size,
    (show reg u 23 = reg t 23 from nv ⟨4,by decide⟩).trans h.event,
    (show reg u 28 = reg t 28 from nv ⟨9,by decide⟩).trans h.scratch,
    (show reg u 27 = reg t 27 from nv ⟨8,by decide⟩).trans h.node,⟨stable,h.ready.slot,res⟩⟩,
    (show reg u 22 = reg t 22 from nv ⟨3,by decide⟩).trans h.slot,
    (show reg u 24 = reg t 24 from nv ⟨5,by decide⟩).trans h.packet,head,first⟩

theorem pairedDraw {s' t' : State} (e : Entry os base s) (e' : Entry os base s')
    (h : Drawing base s t) (h' : Drawing base s' t') (pub : Public s s') :
    ∃ pre body post u v,
      Quic.Random.ARM64.CallRun (randomPC base) (disp os) t pre body post u ∧
      Quic.Random.ARM64.CallRun (randomPC base) (disp os) t' pre body post v ∧
      Drawn base s u ∧ Drawn base s' v := by
  have p : Quic.Random.ARM64.Public t t' := by
    obtain ⟨sp,ptr,d,_⟩ := pub
    unfold Quic.Random.ARM64.Public Quic.Random.ARM64.dst
    change _ ∧ _ ∧ reg t 0 = reg t' 0 ∧ _ ∧ reg t 30 = reg t' 30
    rw [h.key,h'.key,h.dst,h'.dst,h.countNat,h'.countNat,h.sp,h'.sp,h.ret,h'.ret,d,ptr]
    simp [stack,sp]
  obtain ⟨pre,body,post,u,v,a,b⟩ := Quic.Random.ARM64.pairedCall _ _ t t'
    (randomEntry e h) (randomEntry e' h') p
  exact ⟨pre,body,post,u,v,a,b,drawingBack e h a,drawingBack e' h' b⟩

#print axioms pairedDraw
end Quic.SendVN.ARM64
