import Proofs.QuicOnOpenStreamX86Temporary

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc (noBlock)

def stageLog (p : Buffers) : List Event :=
  [⟨p.entry + 51, 7, []⟩,
   ⟨p.entry + 58, 5, [(.write,localAt p 16,8)]⟩,
   ⟨p.entry + 63, 4, [(.read,frameBase p,8)]⟩,
   ⟨p.entry + 67, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 71, 5, [(.write,localAt p 24,8)]⟩,
   ⟨p.entry + 76, 3, []⟩,
   ⟨p.entry + 79, 5, []⟩]

theorem stage_scope (e : Loaded load a) : Scoped os.profile a.b (stageLog a.b) := by
  have hit := (e.input.tag e.geometry).1
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  have cell1 := (temp_position e (d := 16) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 24) (by decide) (by decide)).1
  have first : Cell os.profile a.b (frameBase a.b) := by
    have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
    rw [zero]
    exact (temp_position e (by decide) (by decide)).1
  refine Scoped.cons (e.geometry.observed (d := 51) (w := 7) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell1.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 63) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr first.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 67) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 71) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell2.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 79) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 51)
    (firstWord : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Control a (original a) t ∧
      Staged os.profile a.b a.x (bytes t.mem) ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 84 ∧
      t.regs.rdi = a.b.state ∧ t.regs.rsi = a.b.request os.profile := by
  have cell1 := (temp_position e (d := 16) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 24) (by decide) (by decide)).1
  have first : Cell os.profile a.b (frameBase a.b) := by
    have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
    rw [zero]
    exact (temp_position e (by decide) (by decide)).1
  have p15 := c.atPC (off := 51) pc
  let u16 : Cpu := {s with regs := {s.regs with rax := (-1)}, rip := s.rip+7}
  have r15 := site15 e p15
  have p16 : At a u16 58 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 : Cpu := {u16 with mem := u16.mem.writeSize .q (u16.regs.rsp+16) u16.regs.rax, rip := u16.rip+5}
  have r16 := site16 e p16
  have sp1 : u16.regs.rsp = frameBase a.b := c.sp
  have val1 : u16.regs.rax = BitVec.ofNat 64 noBlock := rfl
  obtain ⟨f1,m1⟩ := store_at e p16.frame (t := u17) (w := BitVec.ofNat 64 noBlock)
    (.inr cell1.write) (by rw [← val1,localAt,← sp1]; rfl)
  obtain ⟨view1,spill1,event1⟩ := temp_store e c (t := u17) (d := 16)
    (w := BitVec.ofNat 64 noBlock) (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) u17 :=
    ⟨f1,view1,spill1,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,event1⟩
  have p17 : At a u17 63 := by
    refine ⟨?_,c.live,f1⟩
    change u16.rip + 5 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 : Cpu := {u17 with regs := {u17.regs with rcx := u17.mem.readSize .q (u17.regs.rsp+0)}, rip := u17.rip+4}
  have r17 := site17 e p17
  have p18 : At a u18 67 := by
    refine ⟨?_,c.live,f1⟩
    change u17.rip + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  obtain ⟨hit,_,read⟩ := (c1.view.transfer e.geometry e.input).tag e.geometry
  have event : u18.regs.rcx = a.b.event := by
    change u17.mem.readSize .q (u17.regs.rsp + 0) = _
    have loc : u17.regs.rsp + 0 = frameBase a.b := by rw [c1.sp];unfold buffers;bv_omega
    rw [loc,read_word _ _ first.fit]; exact c1.event
  let u19 : Cpu := {u18 with regs := {u18.regs with rcx := u18.mem.readSize .q (u18.regs.rcx+24)}, rip := u18.rip+4}
  have r18 := site18 e p18
  have tag : u19.regs.rcx = BitVec.ofNat 64 a.x.tag := by
    change u18.mem.readSize .q (u18.regs.rcx+24) = _
    rw [event,read_word _ _ (subvalid e.geometry.event hit)]
    exact read
  have p19 : At a u19 71 := by
    refine ⟨?_,c.live,f1⟩
    change u18.rip + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 : Cpu := {u19 with mem := u19.mem.writeSize .q (u19.regs.rsp+24) u19.regs.rcx, rip := u19.rip+5}
  have r19 := site19 e p19
  have sp2 : u19.regs.rsp = frameBase a.b := c.sp
  have val2 : u19.regs.rcx = BitVec.ofNat 64 a.x.tag := tag
  obtain ⟨f2,m2⟩ := store_at e p19.frame (t := u20) (w := BitVec.ofNat 64 a.x.tag)
    (.inr cell2.write) (by rw [← val2,localAt,← sp2]; rfl)
  obtain ⟨view2,spill2,event2⟩ := temp_store e c1 (t := u20) (d := 24)
    (w := BitVec.ofNat 64 a.x.tag) (by decide) (by decide) (by decide) m2
  have c2 : Control a (original a) u20 :=
    ⟨f2,view2,spill2,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,event2⟩
  have p20 : At a u20 76 := by
    refine ⟨?_,c.live,f2⟩
    change u19.rip + 5 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 : Cpu := {u20 with regs := {u20.regs with rdi := u20.regs.rbx}, rip := u20.rip+3}
  have r20 := site20 e p20
  have p21 : At a u21 79 := by
    refine ⟨?_,c.live,f2⟩
    change u20.rip + 3 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 : Cpu := {u21 with regs := {u21.regs with rsi := u21.regs.rsp + 8}, rip := u21.rip+5}
  have r21 := site21 e p21
  have p22 : At a u22 84 := by
    refine ⟨?_,c.live,f2⟩
    change u21.rip + 5 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have staged : Staged os.profile a.b a.x (bytes u20.mem) := by
    apply request_staged e (s := s) (t := u20) firstWord
    rw [m2]
    exact congrArg (fun b => written b (localAt a.b 24) (BitVec.ofNat 64 a.x.tag)) m1
  refine ⟨u22,?_,⟨c2.frame,c2.view,c2.spill,c2.live,c2.ambient,c2.reserved,c2.sp,c2.state,c2.actions,c2.event⟩,staged,p22.pc,c.state,?_⟩
  · have path := ((((((r15.append r16).append r17).append r18).append r19).append r20).append r21)
    simp only [observe,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,Size.bytes,
      p15.pc,p16.pc,p17.pc,p18.pc,p19.pc,p20.pc,p21.pc] at path
    simp [sp1,sp2,c1.sp,event] at path
    exact path
  · rw [request_addr a.b os]
    exact congrArg (· + 8) c.sp

end Quic.OnOpenStream.X86_64
