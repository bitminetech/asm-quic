import Proofs.QuicOnOpenStreamARM64Temporary

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc (noBlock)

def stageLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 80, 4, [(.write,localAt p 72,8)]⟩,
   ⟨p.entry + 84, 4, [(.write,localAt p 80,8)]⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

theorem stage_scope (e : Loaded load a) : Scoped os.profile a.b (stageLog a.b) := by
  have hit := (e.input.tag e.geometry).1
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  have cell1 := (temp_position e (d := 72) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 80) (by decide) (by decide)).1
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell1.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell2.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72)
    (firstWord : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Control a (original a) t ∧
      Staged os.profile a.b a.x (bytes t.mem) ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 96 ∧
      reg t 0 = a.b.state ∧ reg t 1 = a.b.request os.profile := by
  have cell1 := (temp_position e (d := 72) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 80) (by decide) (by decide)).1
  have p18 := c.atPC (off := 72) pc
  let u19 := op92800009 s
  have r18 := site18 e p18
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  obtain ⟨hit,_,read⟩ := (c.view.transfer e.geometry e.input).tag e.geometry
  have event : reg u19 23 = a.b.event := c.event
  let u20 := opf9400eea u19
  have r19 := site19 e p19 (by rw [event]; exact c.frame.read e _ _ (.inl hit))
  have tag : reg u20 10 = BitVec.ofNat 64 a.x.tag := by
    change u19.mem.read64 (reg u19 23+24) = _
    rw [event,read_word _ _ (subvalid e.geometry.event hit)]
    exact read
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := opf90027e9 u20
  have r20 := site20 e p20 (aligned_sp e (show u20.sp = frameBase (buffers a) from c.sp))
    (p20.frame.write e _ _ (.inr (.inr (by rw [show u20.sp = frameBase (buffers a) from c.sp]; exact cell1.write))))
  have sp1 : u20.sp = frameBase a.b := c.sp
  have val1 : reg u20 9 = BitVec.ofNat 64 noBlock := rfl
  obtain ⟨f1,m1⟩ := store_at e p20.frame (t := u21) (w := BitVec.ofNat 64 noBlock)
    (.inr cell1.write) (by rw [← val1,localAt,← sp1]; rfl)
  obtain ⟨view1,spill1⟩ := temp_store e c (t := u21) (d := 72)
    (w := BitVec.ofNat 64 noBlock) (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) u21 :=
    ⟨f1,view1,spill1,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,f1⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := opf9002bea u21
  have r21 := site21 e p21 (aligned_sp e (show u21.sp = frameBase (buffers a) from c.sp))
    (p21.frame.write e _ _ (.inr (.inr (by rw [show u21.sp = frameBase (buffers a) from c.sp]; exact cell2.write))))
  have sp2 : u21.sp = frameBase a.b := c.sp
  have val2 : reg u21 10 = BitVec.ofNat 64 a.x.tag := tag
  obtain ⟨f2,m2⟩ := store_at e p21.frame (t := u22) (w := BitVec.ofNat 64 a.x.tag)
    (.inr cell2.write) (by rw [← val2,localAt,← sp2]; rfl)
  obtain ⟨view2,spill2⟩ := temp_store e c1 (t := u22) (d := 80)
    (w := BitVec.ofNat 64 a.x.tag) (by decide) (by decide) (by decide) m2
  have c2 : Control a (original a) u22 :=
    ⟨f2,view2,spill2,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,f2⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := opaa1403e0 u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,f2⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := op910103e1 u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,f2⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have staged : Staged os.profile a.b a.x (bytes u22.mem) := by
    apply request_staged e (s := s) (t := u22) firstWord
    rw [m2]
    exact congrArg (fun b => written b (localAt a.b 80) (BitVec.ofNat 64 a.x.tag)) m1
  refine ⟨u24,?_,⟨c2.frame,c2.view,c2.spill,c2.live,c2.vector,c2.thread,c2.fpsr,c2.reserved,c2.sp,c2.state,c2.actions,c2.event⟩,staged,p24.pc,c.state,?_⟩
  · have path := (((((r18.append r19).append r20).append r21).append r22).append r23)
    simp only [observe,List.cons_append,List.nil_append,event,sp1,sp2] at path
    exact path
  · rw [request_addr a.b os]
    exact congrArg (· + 64) c.sp

end Quic.OnOpenStream.ARM64
