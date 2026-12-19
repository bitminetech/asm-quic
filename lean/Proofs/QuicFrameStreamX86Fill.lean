import Proofs.QuicFrameStreamX86Split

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


structure Filled (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  cursor : s.regs.r10 = BitVec.ofNat 64 h.cursor
  next : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 h.next

def fillLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 5, [(.write, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 201, 5, [(.write, frameBase p + 72, 8)]⟩]

theorem fill (e : Loaded load a) {h : Header} (d : Split a h s) (p : At a s 196) :
    ∃ t, Runs a (fillLog (buffers a)) s t ∧ Filled a h t ∧ At a t 206 := by
  have c := d.base
  let x := (buffers a).args os.profile + BitVec.ofNat 64 32
  let y := (buffers a).args os.profile + BitVec.ofNat 64 40
  let n := BitVec.ofNat 64 h.skip
  let b := BitVec.ofNat 64 h.size.fin
  have sx := e.geometry.args_fit 32 (by decide) (by decide)
  have sy := e.geometry.args_fit 40 (by decide) (by decide)
  have px : frameBase (buffers a) + 64 = x := by unfold x;rw [args_eq,BitVec.add_assoc]; rfl
  have py : frameBase (buffers a) + 72 = y := by unfold y;rw [args_eq,BitVec.add_assoc]; rfl
  have ax : s.regs.rsp + 64 = x := by rw [c.sp,px]
  have ay : s.regs.rsp + 72 = y := by
    rw [c.sp]
    exact py
  let u := op4889442440 s
  let t := op4c896c2448 u
  have r57 := site57 e p
  obtain ⟨f1,m1⟩ := store_at e c.frame (v := x) (w := n) (t := u)
    (.inr sx.write) (by unfold n;rw [← ax,← d.skip] <;> rfl)
  obtain ⟨frame,m2⟩ := store_at e f1 (v := y) (w := b) (t := t)
    (.inr sy.write) (by unfold b;rw [← ay,← d.fin];rfl)
  have pu : At a u 201 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have run := r57.append (site58 e pu)
  have pt : At a t 206 := by
    refine ⟨?_,c.live,frame⟩
    change u.rip + 5 = _
    rw [pu.pc,BitVec.add_assoc];rfl
  have keptNext : wordAt (bytes t.mem) (frameBase a.b) = BitVec.ofNat 64 h.next := by
    rw [m2,m1,wordPreserved _ _ _ _ (.inr (argsLater e 40 (by decide))),
      wordPreserved _ _ _ _ (.inr (argsLater e 32 (by decide))),d.next]
  have view : View a.b (bytes t.mem) (original a) := by
    rw [m2,m1]; exact (c.view.stack e.geometry sx.read _).stack e.geometry sy.read _
  have ws : Records os.profile a.b (bytes t.mem) (argsWords a.input.q h) := by
    rw [m2,m1]
    have prev := d.words.push e.geometry n (v := x) (by simp [countWords,partialWords]) rfl
    exact prev.push e.geometry b (v := y) (by simp [countWords,partialWords]) rfl
  have savedRegs : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    rw [m2,m1]
    exact spill_keep e (spill_keep e c.spill (d := 32) (by decide) n) (d := 40) (by decide) b
  refine ⟨t,?_,⟨⟨frame,view,savedRegs,c.live,c.ambient,c.r14,c.r15,c.sp⟩,ws,d.answer,
    d.state,d.packet,d.output,d.cursor,keptNext⟩,pt⟩
  have sp : u.regs.rsp = frameBase a.b := c.sp
  rw [show op4889442440 s = u from rfl] at run
  simpa [observe,fillLog,p.pc,pu.pc,sp,c.sp,Regs.get,Ea.addr,Ea.offset,Size.bytes] using run

end Quic.FrameStream.X86_64
