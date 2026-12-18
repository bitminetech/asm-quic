import Proofs.QuicSegmentAddARM64Saving
import Proofs.QuicSegmentAddSaving

namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, [(.write, saveBase p + 0, 16)]⟩,
   ⟨p.entry + 4, 4, []⟩,
   ⟨p.entry + 8, 4, [(.write, saveBase p + 16, 16)]⟩,
   ⟨p.entry + 12, 4, [(.write, saveBase p + 32, 16)]⟩,
   ⟨p.entry + 16, 4, [(.write, saveBase p + 48, 16)]⟩,
   ⟨p.entry + 20, 4, [(.write, saveBase p + 64, 16)]⟩,
   ⟨p.entry + 24, 4, [(.write, saveBase p + 80, 16)]⟩]

structure Pushed (a : Invocation os) (s : State) (i pc : Nat) : Prop where
  atPC : At a s pc
  saving : SavingAt a 0 i s
  sp : s.sp = saveBase (buffers a)
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  kept : ∀ j, j ≠ 29 → s.regs.read j = a.initial.regs.read j

theorem save_word (e : Loaded load a) {i : Nat} {x : Address}
    (f : Framed a s) (h : SavingAt a 0 i s) (hi : i < (saved a).length)
    (addr : x = saveBase (buffers a) + BitVec.ofNat 64 (8*i))
    (mem : t.mem = s.mem.write64 x (saved a)[i]!) :
    Framed a t ∧ SavingAt a 0 (i+1) t := by
  have cell := save_cell e i hi
  rw [← addr] at cell
  obtain ⟨frame,bytes⟩ := store_at e f (.inr (.inr cell.write)) mem
  refine ⟨frame,?_⟩
  unfold SavingAt
  rw [bytes]
  exact h.step e.geometry addr (save_address e) cell hi hi (by intros; omega)

theorem save_aligned (e : Loaded load a) (sp : s.sp = saveBase (buffers a)) :
    s.spAligned = true := by
  apply Quic.StreamAdvance.ARM64.spAligned_of_mod
  have align := e.geometry.stackAlign
  have eq : s.sp = a.b.sp - 112 := by rw [sp]; unfold saveBase frameBase buffers; bv_omega
  rw [eq,BitVec.toNat_sub]
  have mod : os.profile.stack = 0 := by cases os <;> rfl
  rw [mod] at align
  have room := e.geometry.below
  have min : 112 ≤ writable os.profile := by cases os <;> decide
  simp only [show (112 : Address).toNat = 112 by rfl]
  omega

theorem push0 (e : Loaded load a) :
    ∃ t, Runs a [⟨(buffers a).entry + 0,4,[(.write,saveBase (buffers a)+0,16)]⟩,⟨(buffers a).entry + 4,4,[]⟩]
      a.initial t ∧ Pushed a t 2 8 := by
  have p := start e
  have l : a.initial.sp-112 = saveBase (buffers a) + BitVec.ofNat 64 (8*0) := by
    unfold saveBase frameBase buffers; rw [e.stack]; bv_omega
  have r : a.initial.sp-112+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*1) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 0 (by simp [saved])
  have right := save_cell e 1 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site0 e p (Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.stack]; have h := e.geometry.stackAlign; cases os <;> exact h))
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {a.initial with mem := a.initial.mem.write64 (a.initial.sp-112) (reg a.initial 29)}
  let u := opa9b97bfd a.initial
  have val0 : reg a.initial 29 = (saved a)[0]! := rfl
  have val1 : reg a.initial 30 = (saved a)[1]! := rfl
  have saved0 : SavingAt a 0 0 a.initial := Saving.start _ _ _ _ _
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  have p1 : At a u 4 := by
    refine ⟨?_,e.live,f2⟩
    change a.initial.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have both := run.append (site1 e p1)
  refine ⟨op910003fd u,?_,⟨?_,e.live,f2⟩,h2,show a.initial.sp-112 = saveBase (buffers a) by unfold saveBase frameBase buffers; rw [e.stack]; bv_omega,rfl,rfl,rfl,?_⟩
  · simp only [observe,List.cons_append,List.nil_append] at both
    rw [show saveBase (buffers a) + 0 = a.initial.sp-112 by unfold saveBase frameBase buffers; rw [e.stack]; bv_omega]
    exact both
  · change u.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  · intro i hi
    change (a.initial.regs.write 29 _).read i = _
    simp [RegFile.read,RegFile.write]; exact fun h => False.elim (hi h)

theorem push2 (e : Loaded load a) (c : Pushed a s 2 8) :
    ∃ t, Runs a [⟨(buffers a).entry + 8,4,[(.write,saveBase (buffers a)+16,16)]⟩]
      s t ∧ Pushed a t 4 12 := by
  have p := c.atPC
  have l : s.sp+16 = saveBase (buffers a) + BitVec.ofNat 64 (8*2) := by
    rw [c.sp]; rfl
  have r : s.sp+16+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*3) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 2 (by simp [saved])
  have right := save_cell e 3 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site2 e p (save_aligned e c.sp)
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {s with mem := s.mem.write64 (s.sp+16) (reg s 19)}
  let u := opa90153f3 s
  have val0 : reg s 19 = (saved a)[2]! := c.kept 19 (by decide)
  have val1 : reg s 20 = (saved a)[3]! := c.kept 20 (by decide)
  have saved0 : SavingAt a 0 2 s := c.saving
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  refine ⟨u,?_,⟨?_,p.live,f2⟩,h2,c.sp,c.vector,c.thread,c.fpsr,c.kept⟩
  · simp only [observe,c.sp] at run
    exact run
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl

theorem push4 (e : Loaded load a) (c : Pushed a s 4 12) :
    ∃ t, Runs a [⟨(buffers a).entry + 12,4,[(.write,saveBase (buffers a)+32,16)]⟩]
      s t ∧ Pushed a t 6 16 := by
  have p := c.atPC
  have l : s.sp+32 = saveBase (buffers a) + BitVec.ofNat 64 (8*4) := by
    rw [c.sp]; rfl
  have r : s.sp+32+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*5) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 4 (by simp [saved])
  have right := save_cell e 5 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site3 e p (save_aligned e c.sp)
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {s with mem := s.mem.write64 (s.sp+32) (reg s 21)}
  let u := opa9025bf5 s
  have val0 : reg s 21 = (saved a)[4]! := c.kept 21 (by decide)
  have val1 : reg s 22 = (saved a)[5]! := c.kept 22 (by decide)
  have saved0 : SavingAt a 0 4 s := c.saving
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  refine ⟨u,?_,⟨?_,p.live,f2⟩,h2,c.sp,c.vector,c.thread,c.fpsr,c.kept⟩
  · simp only [observe,c.sp] at run
    exact run
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl

theorem push6 (e : Loaded load a) (c : Pushed a s 6 16) :
    ∃ t, Runs a [⟨(buffers a).entry + 16,4,[(.write,saveBase (buffers a)+48,16)]⟩]
      s t ∧ Pushed a t 8 20 := by
  have p := c.atPC
  have l : s.sp+48 = saveBase (buffers a) + BitVec.ofNat 64 (8*6) := by
    rw [c.sp]; rfl
  have r : s.sp+48+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*7) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 6 (by simp [saved])
  have right := save_cell e 7 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site4 e p (save_aligned e c.sp)
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {s with mem := s.mem.write64 (s.sp+48) (reg s 23)}
  let u := opa90363f7 s
  have val0 : reg s 23 = (saved a)[6]! := c.kept 23 (by decide)
  have val1 : reg s 24 = (saved a)[7]! := c.kept 24 (by decide)
  have saved0 : SavingAt a 0 6 s := c.saving
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  refine ⟨u,?_,⟨?_,p.live,f2⟩,h2,c.sp,c.vector,c.thread,c.fpsr,c.kept⟩
  · simp only [observe,c.sp] at run
    exact run
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl


theorem push8 (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a [⟨(buffers a).entry + 20,4,[(.write,saveBase (buffers a)+64,16)]⟩]
      s t ∧ Pushed a t 10 24 := by
  have p := c.atPC
  have l : s.sp+64 = saveBase (buffers a) + BitVec.ofNat 64 (8*8) := by
    rw [c.sp]; rfl
  have r : s.sp+64+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*9) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 8 (by simp [saved])
  have right := save_cell e 9 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site5 e p (save_aligned e c.sp)
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {s with mem := s.mem.write64 (s.sp+64) (reg s 25)}
  let u := opa9046bf9 s
  have val0 : reg s 25 = (saved a)[8]! := c.kept 25 (by decide)
  have val1 : reg s 26 = (saved a)[9]! := c.kept 26 (by decide)
  have saved0 : SavingAt a 0 8 s := c.saving
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  refine ⟨u,?_,⟨?_,p.live,f2⟩,h2,c.sp,c.vector,c.thread,c.fpsr,c.kept⟩
  · simp only [observe,c.sp] at run
    exact run
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl

theorem push10 (e : Loaded load a) (c : Pushed a s 10 24) :
    ∃ t, Runs a [⟨(buffers a).entry + 24,4,[(.write,saveBase (buffers a)+80,16)]⟩]
      s t ∧ Pushed a t 12 28 := by
  have p := c.atPC
  have l : s.sp+80 = saveBase (buffers a) + BitVec.ofNat 64 (8*10) := by
    rw [c.sp]; rfl
  have r : s.sp+80+8 = saveBase (buffers a) + BitVec.ofNat 64 (8*11) := by
    rw [l,BitVec.add_assoc]
    rfl
  have left := save_cell e 10 (by simp [saved])
  have right := save_cell e 11 (by simp [saved])
  rw [← l] at left
  rw [← r] at right
  have run := site6 e p (save_aligned e c.sp)
    (p.frame.write e _ _ (.inr (.inr left.write))) (p.frame.write e _ _ (.inr (.inr right.write)))
  let mid := {s with mem := s.mem.write64 (s.sp+80) (reg s 27)}
  let u := opa90573fb s
  have val0 : reg s 27 = (saved a)[10]! := c.kept 27 (by decide)
  have val1 : reg s 28 = (saved a)[11]! := c.kept 28 (by decide)
  have saved0 : SavingAt a 0 10 s := c.saving
  obtain ⟨f1,h1⟩ := save_word e p.frame saved0 (t := mid) (by simp [saved]) l (by rw [← val0])
  obtain ⟨f2,h2⟩ := save_word e f1 h1 (t := u) (by simp [saved]) r (by rw [← val1]; rfl)
  refine ⟨u,?_,⟨?_,p.live,f2⟩,h2,c.sp,c.vector,c.thread,c.fpsr,c.kept⟩
  · simp only [observe,c.sp] at run
    exact run
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl

theorem push_all (e : Loaded load a) :
    ∃ t, Runs a (pushLog (buffers a)) a.initial t ∧ Pushed a t 12 28 := by
  obtain ⟨s1,r0,c1⟩ := push0 e
  obtain ⟨s2,r1,c2⟩ := push2 e c1
  obtain ⟨s3,r2,c3⟩ := push4 e c2
  obtain ⟨s4,r3,c4⟩ := push6 e c3
  obtain ⟨s5,r4,c5⟩ := push8 e c4
  obtain ⟨s6,r5,c6⟩ := push10 e c5
  exact ⟨s6,r0.append (r1.append (r2.append (r3.append (r4.append r5)))),c6⟩

end Quic.SegmentAdd.ARM64
