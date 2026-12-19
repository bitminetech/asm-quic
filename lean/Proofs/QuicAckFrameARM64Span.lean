import Proofs.QuicAckFramePair
import Proofs.QuicAckFrameARM64Amount

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}
def firstSpanLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 368,4,[(.read,rangeAt b i,16)]⟩,
   ⟨b.entry + 372,4,[]⟩]

theorem firstSpanStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p92 : At a s 368) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val) :
    ∃ t, Runs a (firstSpanLog a.b i) s t ∧ Ready a 3 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p92.frame.outside y hy
  obtain ⟨lo,hi⟩ := found.words h e.geometry stable

  have rd : s.mem.canRead (reg s 21) 8 = true := by
    rw [q.cursor.slot];exact Framed.read e p92.frame _ _ lo.scope
  have rd' : s.mem.canRead (reg s 21+8) 8 = true := by
    rw [q.cursor.slot];exact Framed.read e p92.frame _ _ hi.scope
  let u93 := opa9402aa9 s
  have r92 := site92 e p92 rd rd'
  have p93 : At a u93 372 := by
    refine ⟨?_,p92.live,p92.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p92.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u94 := opcb090141 u93
  have r93 := site93 e p93
  have p94 : At a u94 376 := by
    refine ⟨?_,p93.live,p93.frame⟩
    change u93.pc + BitVec.ofNat 64 4 = _
    rw [p93.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r92.append r93
  simp only [observe,q.cursor.slot] at run
  refine ⟨u94,run,⟨p94,?_,q.next⟩,q.same rfl rfl rfl rfl (by
    intro j hi
    change (((s.regs.write 9 _).write 10 _).write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 9 by bv_omega),
      if_neg (show j ≠ 10 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)])⟩
  change s.mem.read64 (reg s 21+8) - s.mem.read64 (reg s 21) = _
  rw [q.cursor.slot,read_word _ _ hi.fit,read_word _ _ lo.fit,hi.value,lo.value,spanNumber ok]

theorem firstSpanScope (e : Loaded l a) (h : Inputs a.b (original a) x) (found : Found x i r) :
    Scoped os.profile a.b (firstSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold firstSpanLog
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) (singleAccess (found.pair h.valid g))) ?_
  refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

noncomputable def firstSpanFieldLog (p : Profile) (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (firstSpanLog b i).map Observation.step ++ emitLog p b 3 (span r) off

theorem firstSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 368) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (firstSpanFieldLog os.profile a.b i r (x.start+bs.length)) s t ∧
      At a t 448 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := firstSpanStep e h p q found ok
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (firstSpanScope e h found)) d,pos,acc⟩

end Quic.AckFrame.ARM64
