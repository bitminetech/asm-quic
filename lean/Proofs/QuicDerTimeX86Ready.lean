import Proofs.QuicDerTimeX86Loop

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Live (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.regs.rsp = frameBase a.b
  bank : Bank a (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

structure Header (a : Invocation os) (s : Cpu) : Prop where
  active : Live a s 37
  pos : s.regs.rbx = a.b.cursor
  tag : s.regs.r13 = BitVec.ofNat 64 a.input.tag.toNat
  len : s.regs.rdx = BitVec.ofNat 64 a.input.content.length

open Quic.HeapAlloc.Registered (inside_offset offset_nat)

theorem headerCell (e : Loaded load a) (i : Nat) (h : i < 3) :
    inside a.b.input (a.b.tlv + BitVec.ofNat 64 (i*8)) 8 ∧
    (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat % 8 = 0 := by
  have fit : i*8 + 8 ≤ a.b.input.size := by change _ ≤ 24; omega
  constructor
  · exact inside_offset e.geometry.event fit (by decide)
  · have eq : (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat = a.b.tlv.toNat + i*8 :=
      offset_nat e.geometry.event fit (by decide)
    rw [eq]
    have := e.geometry.tlvAlign
    omega

theorem tlvCells (e : Loaded load a) :
    inside a.b.input a.b.tlv 8 ∧ inside a.b.input (a.b.tlv+8) 8 ∧
    inside a.b.input (a.b.tlv+16) 8 := by
  have z : inside a.b.input (a.b.tlv+0#64) 8 := (headerCell e 0 (by decide)).1
  rw [BitVec.add_zero] at z
  exact ⟨z,(headerCell e 1 (by decide)).1,(headerCell e 2 (by decide)).1⟩

structure Prepared (a : Invocation os) (s : Cpu) : Prop where
  active : Live a s 19
  base : s.regs.rdi = a.b.base
  tlv : s.regs.rsi = a.b.tlv

def prepareLog (b : Buffers) : List Event :=
  [⟨b.entry + 10,4,[]⟩,⟨b.entry + 14,5,[(.write,frameBase b+64,8)]⟩]

theorem prepare (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (prepareLog a.b) s t ∧ Prepared a t := by
  have p := c.atPC
  let u7 := op4883ec48 s
  have r6 := site6 e p
  have p7 : At a u7 14 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let t := op4889542440 u7
  have sp : u7.regs.rsp = frameBase a.b := by
    change s.regs.rsp - 72 = _
    rw [c.sp]
    unfold frameBase buffers
    bv_omega
  have eq : frameBase a.b + 64 = a.b.fp os.profile + BitVec.ofNat 64 64 := by
    rw [frame_eq _ os]; rfl
  have cell := e.geometry.cell eq (by cases os <;> decide) (by decide)
  have out : u7.regs.rdx = a.b.output := (congrArg (·.rdx) c.regs).trans e.output
  obtain ⟨frame,mem⟩ := store_at e p7.frame (t := t) (w := a.b.output)
    (.inr cell.write) (by rw [←sp,←out]; rfl)
  have r7 := site7 e p7
  have run := r6.append r7
  simp only [observe,p.pc,p7.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,sp,List.cons_append,List.nil_append] at run
  refine ⟨t,run,⟨⟨?_,p7.live,frame⟩,sp,?_,c.ambient⟩,
    (congrArg (·.rdi) c.regs).trans e.base,(congrArg (·.rsi) c.regs).trans e.tlv⟩
  · change u7.rip + 5 = _
    rw [p7.pc,BitVec.add_assoc]; rfl
  · rw [mem]
    have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
    obtain ⟨view,spill⟩ := h.done
    refine ⟨view.stack e.geometry cell.read _,?_,?_⟩
    · intro j hj
      rw [wordPreserved]
      · exact spill j hj
      unfold buffers
      have pos := save_position a j
      rw [pos,eq]
      unfold buffers
      have bound : 72 + 8*j + 8 ≤ Registered.frame os.profile := by
        change j < 6 at hj
        rw [show Registered.frame os.profile = 120 by cases os <;> rfl]
        omega
      have q : (a.b.fp os.profile + BitVec.ofNat 64 (72+8*j)).toNat =
          (a.b.fp os.profile).toNat + (72+8*j) := offset_nat e.geometry.frameValid bound (by decide)
      have q' : (a.b.fp os.profile + BitVec.ofNat 64 64).toNat =
          (a.b.fp os.profile).toNat + 64 := offset_nat e.geometry.frameValid (w := 8) (by change 64 + 8 ≤ Registered.frame os.profile; cases os <;> decide) (by decide)
      rw [q,q']
      omega
    · intro _
      have same : a.b.stage os.profile = frameBase a.b := by
        cases os <;> simp [Buffers.stage,Buffers.fp,Registered.frame,frameBase,Quic.DerDigits.X86_64.OS.profile]
      rw [same]
      exact wordWritten _ _ _

end Quic.DerTime.X86_64
