import Proofs.QuicFrameStreamPublish
import Proofs.QuicFrameStreamX86Resumed

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem answerStore {v w : Address} (e : Loaded load a) (f : Framed a s)
    (ok : inside a.b.answer v 8) (h : t.mem = s.mem.writeSize .q v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  refine ⟨?_,by rw [h]; exact store8_bytes _ _ _ (subvalid e.geometry.answer ok)⟩
  apply f.extend
  rw [h]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl ok) hi)

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 231, 4, [(.read, frameBase p, 8)]⟩,
   ⟨p.entry + 235, 5, [(.write, p.output + 8, 8)]⟩,
   ⟨p.entry + 240, 2, []⟩]

theorem publishResult (e : Loaded load a) {h : Header} {o : Owned a.input} (d : Resumed a h s)
    (ok : decoded a.input = some h) (answer : Answer o (bytes s.mem)) :
    ∃ t, Runs a (publishLog a.b) s t ∧ Epilogue a (bytes t.mem) t ∧
      At a t 247 ∧ t.regs.rax = 0 ∧ Published o (bytes t.mem) := by
  have c := d.base
  have g := e.geometry
  have words := publishWords g ok answer
  have sp := publishSaved g (fun i hi => (save_cell e i hi).read) c.spill h
  have p : At a s 231 := c.atPC d.pc
  let u := op488b0c24 s
  let v := op49894c2408 u
  let t := opeb05 v
  have cell : Cell os.profile a.b (frameBase a.b) :=
    g.cell (d := 0) (by rw [frame_eq _ os]; simp) (by cases os <;> decide) (by decide)
  have value : u.regs.rcx = BitVec.ofNat 64 h.next := by
    change s.mem.readSize .q (s.regs.rsp + 0) = _
    rw [c.sp,show frameBase (buffers a) + 0 = frameBase (buffers a) by simp,read_word _ _ cell.fit]
    exact d.next
  have out : u.regs.r12 = a.b.output := d.output
  obtain ⟨frame,mem⟩ := answerStore e (s := u) c.frame (t := v) (w := BitVec.ofNat 64 h.next)
    g.answerWords.2.1 (by unfold v op49894c2408; dsimp only; rw [out,value])
  change bytes v.mem = publish a.b h (bytes s.mem) at mem
  rw [← mem] at words sp
  have pu : At a u 235 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip+4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  have pv : At a v 240 := by
    refine ⟨?_,c.live,frame⟩
    change u.rip+5 = _
    rw [pu.pc,BitVec.add_assoc]; rfl
  have pc : v.rip+2+5 = a.b.entry + BitVec.ofNat 64 247 := by
    rw [pv.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have step := site67 e pv (by rw [pc]; exact canonicalAt e (by decide))
  have path := (site65 e p).append ((site66 e pu).append step)
  refine ⟨t,?_,⟨frame,fun _ _ => rfl,sp,c.live,c.ambient,c.r14,c.r15,c.sp⟩,
    ⟨pc,c.live,frame⟩,d.status,words⟩
  simpa [observe,publishLog,c.sp,out,p.pc,pu.pc,pv.pc,Regs.get,Ea.addr,Ea.offset,Size.bytes] using path

end Quic.FrameStream.X86_64
