import Proofs.QuicOnStreamFrameX86Packed

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def packLog (p : Buffers) : List Event :=
  [⟨p.entry + 161, 5, [(.write, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 166, 3, []⟩,
   ⟨p.entry + 169, 5, [(.read, p.request + 32, 8)]⟩,
   ⟨p.entry + 174, 5, [(.write, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 179, 4, [(.read, p.output + 8, 8)]⟩,
   ⟨p.entry + 183, 4, [(.write, frameBase p, 8)]⟩]

theorem pack (e : Loaded load a) (k : Clipped a s 161)
    (slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input)
    (endWord : wordAt (bytes s.mem) (arg a.b os.profile 16) = stop a.input) :
    ∃ t, Runs a (packLog a.b) s t ∧ PackedState a (bytes s.mem) t := by
  have c := k.base
  have g := e.geometry
  have req := requestCell g 32 (by decide) (by decide)
  have p42 := c.atPC k.pc
  have a0 := (argLocal g (d := 0) (by decide) (by decide)).1
  have pos0 : frameBase (buffers a) + 0 = arg a.b os.profile 0 := by
    rw [argPos]
    cases os <;> rfl
  have a8 := (argLocal g (d := 8) (by decide) (by decide)).1
  have pos8 : frameBase (buffers a) + 8 = arg a.b os.profile 8 := by
    rw [argPos]
    cases os <;> rfl
  have a24 := (argLocal g (d := 24) (by decide) (by decide)).1
  have pos24 : frameBase (buffers a) + 24 = arg a.b os.profile 24 := by
    rw [argPos]
    cases os <;> rfl
  let u43 := op4889442408 s
  have r42 := site42 e p42

  obtain ⟨f43,m8⟩ := store_at e c.frame (t := u43) (w := cursor a.input) (.inr a8.cell.write)
    (by change s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax = _; rw [c.sp,pos8,k.current])
  have p43 : At a u43 166 := by
    refine ⟨?_,c.live,f43⟩
    change s.rip + 5 = _
    rw [p42.pc,BitVec.add_assoc]; rfl
  let u44 := op4829d0 u43
  have r43 := site43 e p43
  have p44 : At a u44 169 := by
    refine ⟨?_,c.live,p43.frame⟩
    change u43.rip + 3 = _
    rw [p43.pc,BitVec.add_assoc]; rfl
  let u45 := op4903442420 u44
  have r44 := site44 e p44
  have p45 : At a u45 174 := by
    refine ⟨?_,c.live,p44.frame⟩
    change u44.rip + 5 = _
    rw [p44.pc,BitVec.add_assoc]; rfl
  let u46 := op4889442418 u45
  have r45 := site45 e p45

  have val : u43.mem.readSize .q (a.b.request + 32) = skipWord a.input :=
    (read_word _ _ req.fit).trans (skipRead a.input g (Framed.requestSame e f43))
  have sh : u45.regs.rax = shift a.input := by
    change s.regs.rax - s.regs.rdx + u43.mem.readSize .q (s.regs.r12+32) = _
    rw [k.inputAddr,val,k.current,k.offset,BitVec.add_comm]; rfl
  obtain ⟨f46,m24⟩ := store_at e p45.frame (t := u46) (w := shift a.input) (.inr a24.cell.write)
    (by change u45.mem.writeSize .q (s.regs.rsp+24) u45.regs.rax = _; rw [c.sp,pos24,sh])
  have p46 : At a u46 179 := by
    refine ⟨?_,c.live,f46⟩
    change u45.rip + 5 = _
    rw [p45.pc,BitVec.add_assoc]; rfl
  let u47 := op498b4608 u46
  have r46 := site46 e p46
  have p47 : At a u47 183 := by
    refine ⟨?_,c.live,p46.frame⟩
    change u46.rip + 4 = _
    rw [p46.pc,BitVec.add_assoc]; rfl
  let u48 := op48890424 u47
  have r47 := site47 e p47

  have read : u46.mem.readSize .q (a.b.output+8) = selected a.input := by
    rw [read_word _ _ (subvalid g.answer g.answerWords.2.1),m24,stackKeeps g a24.cell.read]
    change wordAt (bytes u43.mem) _ = _
    rw [m8,stackKeeps g a8.cell.read,slot]
  obtain ⟨f48,m0⟩ := store_at e p47.frame (t := u48) (w := selected a.input) (.inr a0.cell.write)
    (by
      change u47.mem.writeSize .q (s.regs.rsp+0) (u46.mem.readSize .q (s.regs.r14+8)) = _
      rw [c.sp,pos0,k.output,read])
  have p48 : At a u48 187 := by
    refine ⟨?_,c.live,f48⟩
    change u47.rip + 4 = _
    rw [p47.pc,BitVec.add_assoc]; rfl

  have eq : bytes u48.mem = putThree os.profile a.input (bytes s.mem) := by
    rw [m0]
    change written (bytes u46.mem) _ _ = _
    rw [m24]
    change written (written (bytes u43.mem) _ _) _ _ = _
    rw [m8]; rfl
  obtain ⟨spill,view,ans⟩ := savedThree g a.input (spillApart e) c.spill
  rw [← eq] at spill view ans
  refine ⟨u48,?_,⟨⟨f48,view,spill,c.live,c.ambient,c.sp⟩,p48.pc,
    k.state,k.output,k.payload,ans.trans slot,?_⟩⟩
  · have path := r42.append (r43.append (r44.append (r45.append (r46.append (r47)))))
    have s1 : u44.regs.r12 = a.b.request := k.inputAddr
    have s2 : u45.regs.rsp = frameBase (buffers a) := c.sp
    have s3 : u46.regs.r14 = a.b.output := k.output
    have s4 : u47.regs.rsp = frameBase (buffers a) := c.sp
    simp only [observe,List.cons_append,List.nil_append,p42.pc,p43.pc,p44.pc,p45.pc,p46.pc,p47.pc,
      Ea.addr,Ea.offset,Regs.get,c.sp,s1,s2,s3,s4,show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x,
      Bool.false_eq_true,if_false] at path
    exact path
  · rw [eq]; exact packedThree g _ _ endWord

end Quic.OnStreamFrame.X86_64
