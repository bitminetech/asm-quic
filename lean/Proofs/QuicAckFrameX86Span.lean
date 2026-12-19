import Proofs.QuicAckFramePair
import Proofs.QuicAckFrameX86Amount

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}
def firstSpanLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 340,4,[(.read,rangeAt b i + 8,8)]⟩,
   ⟨b.entry + 344,3,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 347,3,[]⟩]

theorem firstSpanStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p88 : At a s 340) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val) :
    ∃ t, Runs a (firstSpanLog a.b i) s t ∧ Ready a 3 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p88.frame.outside y hy
  obtain ⟨lo,hi⟩ := found.words h e.geometry stable
  let u89 := op488b7308 s
  have r88 := site88 e p88
  have p89 : At a u89 344 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p88.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u90 := op482b33 u89
  have r89 := site89 e p89
  have p90 : At a u90 347 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.rip + BitVec.ofNat 64 3 = _
    rw [p89.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u91 := op4889c7 u90
  have r90 := site90 e p90
  have p91 : At a u91 350 := by
    refine ⟨?_,p90.live,p90.frame⟩
    change u90.rip + BitVec.ofNat 64 3 = _
    rw [p90.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r88.append (r89.append (r90))
  have ptr : u89.regs.rbx = rangeAt a.b i := q.cursor.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p88.pc,p89.pc,p90.pc,ptr,q.cursor.slot] at run
  refine ⟨u91,run,⟨p91,?_,q.next⟩,q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  change s.mem.readSize .q (s.regs.rbx+8) - s.mem.readSize .q s.regs.rbx = _
  rw [q.cursor.slot,read_word _ _ hi.fit,read_word _ _ lo.fit,hi.value,lo.value,spanNumber ok]

theorem firstSpanScope (e : Loaded l a) (h : Inputs a.b (original a) x) (found : Found x i r) :
    Scoped os.profile a.b (firstSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  obtain ⟨lo,hi⟩ := found.words h g (s := original a) (fun _ _ => rfl)
  unfold firstSpanLog
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) (singleAccess (hi.scope))) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 3) (by rw [len];decide) (by decide) (singleAccess (lo.scope))) ?_
  refine Scoped.cons (g.observed (d := 347) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

noncomputable def firstSpanFieldLog (p : Profile) (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (firstSpanLog b i).map Observation.step ++ emitLog p b 3 (span r) off

theorem firstSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 340) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (firstSpanFieldLog os.profile a.b i r (x.start+bs.length)) s t ∧
      At a t 418 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := firstSpanStep e h p q found ok
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (firstSpanScope e h found)) d,pos,acc⟩
def laterSpanLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 516,4,[(.read,rangeAt b i + 8,8)]⟩,
   ⟨b.entry + 520,3,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 523,3,[]⟩]

theorem laterSpanStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p130 : At a s 516) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val) :
    ∃ t, Runs a (laterSpanLog a.b i) s t ∧ Ready a 5 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p130.frame.outside y hy
  obtain ⟨lo,hi⟩ := found.words h e.geometry stable
  let u131 := op488b7308 s
  have r130 := site130 e p130
  have p131 : At a u131 520 := by
    refine ⟨?_,p130.live,p130.frame⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p130.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u132 := op482b33 u131
  have r131 := site131 e p131
  have p132 : At a u132 523 := by
    refine ⟨?_,p131.live,p131.frame⟩
    change u131.rip + BitVec.ofNat 64 3 = _
    rw [p131.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u133 := op4889c7 u132
  have r132 := site132 e p132
  have p133 : At a u133 526 := by
    refine ⟨?_,p132.live,p132.frame⟩
    change u132.rip + BitVec.ofNat 64 3 = _
    rw [p132.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r130.append (r131.append (r132))
  have ptr : u131.regs.rbx = rangeAt a.b i := q.cursor.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p130.pc,p131.pc,p132.pc,ptr,q.cursor.slot] at run
  refine ⟨u133,run,⟨p133,?_,q.next⟩,q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  change s.mem.readSize .q (s.regs.rbx+8) - s.mem.readSize .q s.regs.rbx = _
  rw [q.cursor.slot,read_word _ _ hi.fit,read_word _ _ lo.fit,hi.value,lo.value,spanNumber ok]

theorem laterSpanScope (e : Loaded l a) (h : Inputs a.b (original a) x) (found : Found x i r) :
    Scoped os.profile a.b (laterSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  obtain ⟨lo,hi⟩ := found.words h g (s := original a) (fun _ _ => rfl)
  unfold laterSpanLog
  refine Scoped.cons (g.observed (d := 516) (w := 4) (by rw [len];decide) (by decide) (singleAccess (hi.scope))) ?_
  refine Scoped.cons (g.observed (d := 520) (w := 3) (by rw [len];decide) (by decide) (singleAccess (lo.scope))) ?_
  refine Scoped.cons (g.observed (d := 523) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

noncomputable def laterSpanFieldLog (p : Profile) (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (laterSpanLog b i).map Observation.step ++ emitLog p b 5 (span r) off

theorem laterSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 516) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (laterSpanFieldLog os.profile a.b i r (x.start+bs.length)) s t ∧
      At a t 594 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := laterSpanStep e h p q found ok
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (laterSpanScope e h found)) d,pos,acc⟩

end Quic.AckFrame.X86_64
