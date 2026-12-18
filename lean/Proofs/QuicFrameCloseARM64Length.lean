import Proofs.QuicFrameCloseARM64Status

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat)
set_option linter.unusedSimpArgs false

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega


theorem subCc (a b : Word) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2) = _
  rw [subCs];apply Bool.eq_iff_iff.mpr;simp

theorem slot0 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 0 = frameBase p + 64 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 0) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot1 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 1 = frameBase p + 72 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 1) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot2 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 2 = frameBase p + 80 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 2) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot3 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 3 = frameBase p + 88 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 3) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

def checkLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 44, 4, [(.read,p.request + 8,8)]⟩,
   ⟨p.entry + 48, 4, [(.read,frameBase p + 88,8)]⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, [(.read,frameBase p + 80,8)]⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩]

theorem checkLength (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 44)
    {afterLen count : Address}
    (endPos : wordAt (bytes s.mem) ((a.b.args os.profile).slot 3) = afterLen)
    (reason : wordAt (bytes s.mem) ((a.b.args os.profile).slot 2) = count) :
    ∃ t, Runs a (checkLengthLog (buffers a)) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat then 112 else 68) := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have stop := (decoderWords g c.view e.input).2
  have pos := resultWord g (j := 3) (by decide)
  have len := resultWord g (j := 2) (by decide)
  rw [slot3 a.b os] at pos endPos
  rw [slot2 a.b os] at len reason
  have rd := Framed.read e c.frame _ 8 (.inl hit)
  rw [← c.request] at rd
  have sp := aligned_sp e c.sp
  have rd3 := Framed.read e c.frame _ 8 (.inr (.inr pos.read))
  have rd2 := Framed.read e c.frame _ 8 (.inr (.inr len.read))
  rw [← c.sp] at rd3 rd2
  have p11 := c.atPC (off := 44) pc
  let u12 := opf94006a9 s
  have r11 := site11 e p11 rd
  have p12 : At a u12 48 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := opf9402fea u12
  have r12 := site12 e p12 sp rd3
  have p13 : At a u13 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := opcb0a0129 u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,c.live,c.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := opf9402bea u14
  have r14 := site14 e p14 sp rd2
  have p15 : At a u15 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := opeb0a013f u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have r16 := site16 e p16
  have stopVal : reg u12 9 = BitVec.ofNat 64 a.b.stop := by
    change s.mem.read64 (reg s 21+8) = _
    rw [c.request,read_word _ _ fit,stop]
  have nextVal : reg u13 10 = afterLen := by
    change s.mem.read64 (s.sp+88) = _
    rw [c.sp,read_word _ _ pos.fit,endPos]
  have reasonVal : reg u15 10 = count := by
    change s.mem.read64 (s.sp+80) = _
    rw [c.sp,read_word _ _ len.fit,reason]
  have bit : ConditionHolds .CC u16.pstate = decide ((BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat) := by
    change ConditionHolds .CC (AddWithCarry64 (reg u12 9 - reg u13 10) (~~~(reg u15 10)) true).2 = _
    rw [subCc,stopVal,nextVal,reasonVal]
  have sp12 : u12.sp = frameBase a.b := c.sp
  have sp14 : u14.sp = frameBase a.b := c.sp
  have path := (((((r11.append r12).append r13).append r14).append r15).append r16)
  let dest := if (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat then 112 else 68
  let t := {u16 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl⟩
  have eq : op54000183 u16 = t := by
    unfold op54000183 t dest
    rw [bit,p16.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,c.request,sp12,sp14] at path
  exact path

end Quic.FrameClose.ARM64
