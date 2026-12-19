import Proofs.QuicAckFrameARM64Back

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

variable {prev : Interval} {rs : List Interval}

def Cached (s : State) (r : Interval) : Prop :=
  reg s 24 = number (span r)

theorem Cached.keep {off : Nat} (c : Cached s r) (h : Emitted a k v off s t) :
    Cached t r :=
  (h.kept 24 (by decide) (by decide)).trans c

def gapLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 452,4,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 456,4,[(.read,rangeAt b (i+1),16)]⟩,
   ⟨b.entry + 460,4,[]⟩,
   ⟨b.entry + 464,4,[]⟩,
   ⟨b.entry + 468,4,[]⟩]

theorem gapStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p113 : At a s 452) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs)) :
    ∃ t, Runs a (gapLog a.b i) s t ∧ Ready a 4 (gap prev.low r) (x.start+bs.length) t ∧
      Accum a x (i+1) n bs t ∧ Cached t r := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p113.frame.outside y hy
  have g := e.geometry
  have old := (rem.here.words h g stable).1
  obtain ⟨low,high⟩ := rem.next.here.words h g stable
  have height := rem.order.1
  have separation := rem.order.2.1

  have rd : s.mem.canRead (reg s 21) 8 = true := by
    rw [q.cursor.slot]
    exact Framed.read e p113.frame _ _ old.scope
  have rd1 : s.mem.canRead (reg s 21 + 16) 8 = true := by
    rw [q.cursor.slot,range_next];exact Framed.read e p113.frame _ _ low.scope
  have rd2 : s.mem.canRead (reg s 21 + 16 + 8) 8 = true := by
    rw [q.cursor.slot,range_next];exact Framed.read e p113.frame _ _ high.scope
  let u114 := opf84106a9 s
  have r113 := site113 e p113 rd
  have p114 : At a u114 456 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p113.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u115 := opa9402eaa u114
  have r114 := site114 e p114 rd1 rd2
  have p115 : At a u115 460 := by
    refine ⟨?_,p114.live,p114.frame⟩
    change u114.pc + BitVec.ofNat 64 4 = _
    rw [p114.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u116 := opcb0b0121 u115
  have r115 := site115 e p115
  have p116 : At a u116 464 := by
    refine ⟨?_,p115.live,p115.frame⟩
    change u115.pc + BitVec.ofNat 64 4 = _
    rw [p115.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u117 := opd1000821 u116
  have r116 := site116 e p116
  have p117 : At a u117 468 := by
    refine ⟨?_,p116.live,p116.frame⟩
    change u116.pc + BitVec.ofNat 64 4 = _
    rw [p116.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u118 := opcb0a0178 u117
  have r117 := site117 e p117
  have p118 : At a u118 472 := by
    refine ⟨?_,p117.live,p117.frame⟩
    change u117.pc + BitVec.ofNat 64 4 = _
    rw [p117.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r113.append (r114.append (r115.append (r116.append (r117))))
  have slot : reg u114 21 = rangeAt a.b (i+1) := by
    change reg s 21 + 16 = _
    rw [q.cursor.slot,range_next]
  simp only [observe,q.cursor.slot,slot] at run
  refine ⟨u118,run,⟨p118,?_,q.next⟩,⟨⟨⟨q.cursor.saved,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.vector,?_⟩,slot,q.cursor.left⟩,q.pkt,q.next⟩,?_⟩
  · change s.mem.read64 (reg s 21) - s.mem.read64 (reg u114 21+8) - 2 = _
    rw [q.cursor.slot,slot,read_word _ _ old.fit,read_word _ _ high.fit,old.value,high.value,gapNumber separation]
  · intro j hj
    refine Eq.trans ?_ (q.cursor.fixed j hj)
    change (((((((s.regs.write 21 _).write 9 _).write 10 _).write 11 _).write 1 _).write 1 _).write 24 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 21 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 9 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 10 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 11 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 1 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 24 by rcases hj with rfl|q <;> bv_omega)]

  · change s.mem.read64 (reg u114 21+8) - s.mem.read64 (reg u114 21) = _
    rw [slot,read_word _ _ high.fit,read_word _ _ low.fit,high.value,low.value,spanNumber height]

theorem gapScope (e : Loaded l a) (h : Inputs a.b (original a) x)
    (rem : Remaining x i prev (r::rs)) :
    Scoped os.profile a.b (gapLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  have old := (rem.here.words h g (s := original a) (fun _ _ => rfl)).1
  unfold gapLog
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) (singleAccess (old.scope))) ?_
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) (singleAccess (rem.next.here.pair h.valid g))) ?_
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
