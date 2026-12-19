import Proofs.QuicFrameStreamX86Count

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


structure Split (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  cursor : s.regs.r10 = BitVec.ofNat 64 h.cursor
  skip : s.regs.rax = BitVec.ofNat 64 h.skip
  fin : s.regs.r13 = BitVec.ofNat 64 h.size.fin
  next : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 h.next

def splitLog (p : Buffers) : List Event :=
  [⟨p.entry + 179, 3, []⟩,
   ⟨p.entry + 182, 4, [(.write, frameBase p, 8)]⟩,
   ⟨p.entry + 186, 3, []⟩,
   ⟨p.entry + 189, 3, []⟩,
   ⟨p.entry + 192, 4, []⟩]

theorem savedLater (e : Loaded load a) (i : Nat) (hi : i < (saved a).length) :
    (frameBase a.b).toNat + 8 ≤ (saveBase a.b + BitVec.ofNat 64 (8*i)).toNat := by
  have lim : i < 4 := hi
  rw [save_position,frame_eq _ os]
  rw [Quic.HeapAlloc.Registered.offset_nat (w := 8) e.geometry.frameValid
    (by change 88+8*i+8 ≤ frame os.profile; cases os <;> simp only [StreamFree.X86_64.OS.profile,frame] <;> omega)
    (by decide)]
  dsimp only [buffers]
  omega

theorem argsLater (e : Loaded load a) (d : Nat) (hd : d+8 ≤ 48) :
    (frameBase a.b).toNat + 8 ≤ (a.b.args os.profile + BitVec.ofNat 64 d).toNat := by
  rw [frame_eq _ os,e.geometry.args_pos _ hd,e.geometry.args_absolute]
  have : argOffset os.profile = 32 := by cases os <;> rfl
  omega

theorem narrowLow (x : Address) :
    Value.trunc .d (Value.trunc .d x &&& 7#64) = x &&& 7#64 ∧
    Value.trunc .d (Value.trunc .d x &&& 1#64) = x &&& 1#64 := by
  simp only [Value.trunc,BitVec.and_assoc]
  constructor <;> rfl

theorem splitFields (e : Loaded load a) {h : Header} (d : Counted a h s) (p52 : At a s 179) :
    ∃ t, Runs a (splitLog (buffers a)) s t ∧ Split a h t ∧ At a t 196 := by
  have c := d.base
  have plus : BitVec.ofNat 64 h.cursor + BitVec.ofNat 64 h.count = BitVec.ofNat 64 h.next :=
    (BitVec.ofNat_add _ _).symm
  let u53 := op4c01d0 s
  have r52 := site52 e p52
  have p53 : At a u53 182 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change s.rip + 3 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have next : u53.regs.rax = BitVec.ofNat 64 h.next := by
    change s.regs.rax + s.regs.r10 = _
    rw [d.length,d.cursor,BitVec.add_comm,plus]
  have cell : Cell os.profile a.b (frameBase a.b) := by
    apply e.geometry.cell (d := 0) _ (by cases os <;> decide) (by decide)
    rw [frame_eq _ os,BitVec.add_zero]
  let u54 := op48890424 u53
  have pos : u53.regs.rsp + 0 = frameBase a.b := by
    change s.regs.rsp + 0 = _
    rw [c.sp]
    exact BitVec.add_zero _
  obtain ⟨frame,mem⟩ := store_at e p53.frame (t := u54) (v := frameBase a.b) (w := BitVec.ofNat 64 h.next)
    (.inr cell.write) (by rw [← pos,← next]; rfl)
  have r53 := site53 e p53
  have p54 : At a u54 186 := by
    refine ⟨?_,c.live,frame⟩
    change u53.rip + 4 = _
    rw [p53.pc,BitVec.add_assoc]; rfl
  have writtenNext : wordAt (bytes u54.mem) (frameBase a.b) = BitVec.ofNat 64 h.next := by
    rw [mem,wordWritten]
  have spill : Spill (saveBase a.b) (saved a) (bytes u54.mem) := by
    rw [mem]
    apply c.spill.keep
    exact fun j hj => wordPreserved _ _ _ _ (.inl (savedLater e j hj))
  have words : Records os.profile a.b (bytes u54.mem) (countWords a.input.q h) := by
    rw [mem]
    intro n hn
    have lim : n < 4 := hn
    rw [wordPreserved _ _ _ _ (.inl (argsLater e (8*n) (by omega)))]
    exact d.words n hn
  let u55 := op4c89d0 u54
  have r54 := site54 e p54
  have p55 : At a u55 189 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u54.rip + 3 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op83e007 u55
  have r55 := site55 e p55
  have p56 : At a u56 192 := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.rip + 3 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  let u57 := op4183e501 u56
  have r56 := site56 e p56
  have p57 : At a u57 196 := by
    refine ⟨?_,p56.live,p56.frame⟩
    change u56.rip + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have rest := r54.append (r55.append (r56))
  have run := r52.append (r53.append rest)
  refine ⟨u57,?_,⟨⟨frame,?_,spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,words,d.answer,
    d.state,d.packet,d.output,d.cursor,?_,?_,writtenNext⟩,p57⟩
  · have sp : u53.regs.rsp = frameBase a.b := c.sp
    simpa [splitLog,observe,p52.pc,p53.pc,p54.pc,p55.pc,p56.pc,Ea.addr,Ea.offset,
      Size.bytes,Regs.get,sp] using run
  · change View _ (bytes u54.mem) _
    rw [mem]
    exact c.view.stack e.geometry cell.read _
  · change Value.trunc .d (Value.trunc .d s.regs.r10 &&& 7#64) = _
    rw [(narrowLow _).1,d.cursor,skipMask e.geometry d.answer]
  · change Value.trunc .d (Value.trunc .d s.regs.r13 &&& 1#64) = _
    rw [(narrowLow _).2,d.kind,finMask e.geometry d.answer]

end Quic.FrameStream.X86_64
