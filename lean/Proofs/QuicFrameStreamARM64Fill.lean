import Proofs.QuicFrameStreamARM64Split

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure Filled (a : Invocation os) (h : Header) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  cursor : reg s 9 = BitVec.ofNat 64 h.cursor
  next : reg s 23 = BitVec.ofNat 64 h.next

def fillLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, [(.write, frameBase p + 96, 16)]⟩]

theorem fill (e : Loaded load a) {h : Header} (d : Split a h s) (p : At a s 200) :
    ∃ t, Runs a (fillLog (buffers a)) s t ∧ Filled a h t ∧ At a t 204 := by
  have c := d.base
  let x := (buffers a).args os.profile + BitVec.ofNat 64 32
  let y := (buffers a).args os.profile + BitVec.ofNat 64 40
  let n := BitVec.ofNat 64 h.skip
  let b := BitVec.ofNat 64 h.size.fin
  have sx := e.geometry.args_fit 32 (by decide) (by decide)
  have sy := e.geometry.args_fit 40 (by decide) (by decide)
  have px : frameBase (buffers a) + 96 = x := by unfold x;rw [args_eq,BitVec.add_assoc]; rfl
  have py : frameBase (buffers a) + 104 = y := by unfold y;rw [args_eq,BitVec.add_assoc]; rfl
  have ax : s.sp + 96 = x := by rw [c.sp,px]
  have ay : s.sp + 96+8 = y := by
    rw [c.sp,BitVec.add_assoc]
    exact py
  let u := {s with mem := s.mem.write64 (s.sp+96) (reg s 8)}
  let t := opa9062be8 s
  have run := site50 e p (aligned_sp e c.sp)
    (by rw [ax];exact c.frame.write e _ _ (.inr (.inr sx.write)))
    (by rw [ay];exact c.frame.write e _ _ (.inr (.inr sy.write)))
  obtain ⟨f1,m1⟩ := store_at e c.frame (v := x) (w := n) (t := u)
    (.inr sx.write) (by unfold n;rw [← ax,← d.skip] <;> rfl)
  obtain ⟨frame,m2⟩ := store_at e f1 (v := y) (w := b) (t := t)
    (.inr sy.write) (by unfold b;rw [← ay,← d.fin];rfl)
  have pt : At a t 204 := by
    refine ⟨?_,c.live,frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have view : View a.b (bytes t.mem) (original a) := by
    rw [m2,m1]; exact (c.view.stack e.geometry sx.read _).stack e.geometry sy.read _
  have ws : Records os.profile a.b (bytes t.mem) (argsWords a.input.q h) := by
    rw [m2,m1]
    have prev := d.words.push e.geometry n (v := x) (by simp [countWords,partialWords]) rfl
    exact prev.push e.geometry b (v := y) (by simp [countWords,partialWords]) rfl
  have savedRegs : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    rw [m2,m1]
    exact spill_keep e (spill_keep e c.spill (d := 32) (by decide) n) (d := 40) (by decide) b
  refine ⟨t,?_,⟨⟨frame,view,savedRegs,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,ws,d.answer,
    d.state,d.packet,d.output,d.cursor,d.next⟩,pt⟩
  simpa only [observe,fillLog,c.sp] using run

end Quic.FrameStream.ARM64
