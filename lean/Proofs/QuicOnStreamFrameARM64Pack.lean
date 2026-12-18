import Proofs.QuicOnStreamFrameARM64Packed

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def packLog (p : Buffers) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, [(.read, p.request + 32, 8)]⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 168, 4, [(.write, frameBase p + 96, 16)]⟩,
   ⟨p.entry + 172, 4, [(.write, frameBase p + 112, 16)]⟩]

theorem pack (e : Loaded load a) (k : Clipped a s 156)
    (slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input)
    :
    ∃ t, Runs a (packLog a.b) s t ∧ PackedState a (bytes s.mem) t := by
  have c := k.base
  have g := e.geometry
  have req := requestCell g 32 (by decide) (by decide)
  have p39 := c.atPC k.pc
  have a0 := (argLocal g (d := 0) (by decide) (by decide)).1
  have pos0 : frameBase (buffers a) + 96 = arg a.b os.profile 0 := by
    rw [argPos]
    cases os <;> rfl
  have a8 := (argLocal g (d := 8) (by decide) (by decide)).1
  have pos8 : frameBase (buffers a) + 104 = arg a.b os.profile 8 := by
    rw [argPos]
    cases os <;> rfl
  have a16 := (argLocal g (d := 16) (by decide) (by decide)).1
  have pos16 : frameBase (buffers a) + 112 = arg a.b os.profile 16 := by
    rw [argPos]
    cases os <;> rfl
  have a24 := (argLocal g (d := 24) (by decide) (by decide)).1
  have pos24 : frameBase (buffers a) + 120 = arg a.b os.profile 24 := by
    rw [argPos]
    cases os <;> rfl
  let u40 := opcb17012a s
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := opf940128b u40
  have r40 := site40 e p40 (by rw [show reg u40 20 = a.b.request from k.inputAddr]; exact Framed.read e c.frame _ _ (.inl req.hit))
  have p41 : At a u41 164 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 := op8b0a016a u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have run := r39.append (r40.append (r41))

  have sh : reg u42 10 = shift a.input := by
    have val : s.mem.read64 (a.b.request + 32) = skipWord a.input :=
      (read_word _ _ req.fit).trans (skipRead a.input g (Framed.requestSame e c.frame))
    change s.mem.read64 (reg s 20 + 32) + (reg s 9 - reg s 23) = _
    rw [k.inputAddr,val,k.current,k.offset]; rfl
  have sp42 : u42.sp = frameBase (buffers a) := c.sp
  have second42 : frameBase (buffers a)+96+8 = arg a.b os.profile 8 := by
    rw [BitVec.add_assoc]; exact pos8
  have r42 := site42 e p42 (aligned_sp e sp42)
    (by rw [sp42,pos0]; exact Framed.write e p42.frame _ _ (.inr (.inr a0.cell.write)))
    (by rw [sp42,second42]; exact Framed.write e p42.frame _ _ (.inr (.inr a8.cell.write)))
  let u43 := opa90627f9 u42
  let mid42 := {u42 with mem := u42.mem.write64 (arg a.b os.profile 0) (selected a.input)}
  obtain ⟨f42,m0⟩ := store_at e p42.frame (t := mid42) (w := selected a.input) (.inr a0.cell.write) rfl
  obtain ⟨frame42,m8⟩ := store_at e f42 (t := u43) (w := cursor a.input) (.inr a8.cell.write) (by
    unfold u43 opa90627f9
    dsimp only
    rw [sp42,second42,pos0,show reg u42 25 = selected a.input from k.slot,
        show reg u42 9 = cursor a.input from k.current])
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,frame42⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]; rfl
  have sp43 : u43.sp = frameBase (buffers a) := c.sp
  have second43 : frameBase (buffers a)+112+8 = arg a.b os.profile 24 := by
    rw [BitVec.add_assoc]; exact pos24
  have r43 := site43 e p43 (aligned_sp e sp43)
    (by rw [sp43,pos16]; exact Framed.write e p43.frame _ _ (.inr (.inr a16.cell.write)))
    (by rw [sp43,second43]; exact Framed.write e p43.frame _ _ (.inr (.inr a24.cell.write)))
  let u44 := opa9072bf8 u43
  let mid43 := {u43 with mem := u43.mem.write64 (arg a.b os.profile 16) (stop a.input)}
  obtain ⟨f43,m16⟩ := store_at e p43.frame (t := mid43) (w := stop a.input) (.inr a16.cell.write) rfl
  obtain ⟨frame43,m24⟩ := store_at e f43 (t := u44) (w := shift a.input) (.inr a24.cell.write) (by
    unfold u44 opa9072bf8
    dsimp only
    rw [sp43,second43,pos16,show reg u43 24 = stop a.input from k.stop,
        show reg u43 10 = shift a.input from sh])
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,frame43⟩
    change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]; rfl

  have eq : bytes u44.mem = putFour os.profile a.input (bytes s.mem) := by
    rw [m24,m16,m8,m0]; rfl
  obtain ⟨spill,view,ans⟩ := savedFour g a.input (spillApart e) c.spill
  rw [← eq] at spill view ans
  refine ⟨u44,?_,⟨⟨frame43,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,p44.pc,
    k.state,k.output,k.payload,ans.trans slot,?_⟩⟩
  · have path := run.append (r42.append r43)
    have src : reg u40 20 = a.b.request := k.inputAddr
    simp only [observe,List.cons_append,List.nil_append,sp42,sp43,src] at path
    exact path
  · rw [eq]; exact packedFour g _ _

end Quic.OnStreamFrame.ARM64
