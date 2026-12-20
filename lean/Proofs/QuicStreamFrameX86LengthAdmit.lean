import Proofs.QuicStreamFrameLength
import Expected.QuicStreamFrameX86LengthCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Plan

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (wordAt)

structure AtLength {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) []
  value : wordAt (bytes s.mem) (localPtr os.profile a.b 40) = lengthValue a.b.q fit
  pc : s.rip = (a.b.child .length)
  live : s.ms = none
  direction : s.flags.df = false
  sp : s.regs.rsp = (childSP os.profile a.b)
  arg : s.regs.rdi = (localPtr os.profile a.b 40)
  out : s.regs.rsi = (localPtr os.profile a.b 48)
  link : s.mem.readSize .q s.regs.rsp = (continuation (a.calls (lengthSite os.profile)))

variable {fit : representable a.b.q}

theorem AtLength.input (h : AtLength a fit s) (e : Loaded l a) :
    s.mem.readSize .q s.regs.rdi = lengthValue a.b.q fit := by
  rw [h.arg,read_word _ _ (lengthInput e.geometry)];exact h.value

theorem AtLength.image (h : AtLength a fit s) (z : LengthImage a) :
    ∀ i, i < Vput2.X86_64.bytes.length →
      s.mem.read (a.b.child .length + BitVec.ofNat 64 i) = Vput2.X86_64.bytes[i]!.toBitVec := by
  intro i hi
  have len : Vput2.X86_64.bytes.length = Vput2.Contract.textSize os.profile := by cases os <;> rfl
  rw [← z.image i hi]
  have hit := offset_in z.valid (a := a.b.child .length)
    (includes (Nat.le_refl (Vput2.Contract.textSize os.profile))) (len ▸ hi : i < Vput2.Contract.textSize os.profile)
  have eq := h.bank.outside _ (fun q => z.stack _ (submem (Geometry.scratchStack _ _) q) hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtLength.granted (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a) :
    LengthLoaded os (a.calls (lengthSite os.profile)) (lengthState a s) := by
  have g := e.geometry
  have site := lengthTarget e.located
  have span := lengthSpan g e.bound
  have next := lengthNext g e.bound
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  have len : Vput2.Contract.textSize os.profile = 19 := by cases os <;> rfl
  have valid := z.valid
  have sep := lengthAway g z.stack
  unfold lengthCode at valid sep
  rw [len] at valid sep
  have sp : s.regs.rsp.toNat%16 = 8 := by rw [h.sp,childSP,g.nested_aligned,stack]
  have small : (s.mem.readSize .q s.regs.rdi).toNat < 16384 := by
    rw [h.input e];exact lengthBound _ _
  have width : lengthWindow os.profile = 6 := by cases os <;> rfl
  rw [width] at span
  have extent := subvalid g.code span
  have ret := next.1
  rw [show lengthWindow os.profile - os.profile.callLength = 1 by cases os <;> rfl] at ret
  have inside9 : inside (a.b.stack os.profile) (childSP os.profile a.b) 9 := by
    have below := g.below
    have fp := g.fp_nat
    have fs : Quic.StreamFrame.Registered.frame os.profile = 184 := by cases os <;> rfl
    simp only [inside,Buffers.stack,childSP,g.nested_sp,g.stack_nat]
    unfold writable depth at below ⊢
    rw [stack] at below ⊢
    omega
  have stackFit := g.childStack
  have apart := lengthReturn g
  rw [stack] at stackFit apart
  have v8 := subvalid g.stack stackFit
  have v9 := subvalid g.stack inside9
  have reached := e.executable (continuation (a.calls (lengthSite os.profile))) (submem ret (by simp [Region.Contains]))
  have core : Vput2.X86_64.ScopedEntry (a.calls (lengthSite os.profile)).actualEntry s := by
    rw [site]
    refine ⟨h.pc,h.live,?_,?_,?_,valid,?_,?_,?_,?_,?_,small,?_⟩ <;>
      simp only [Vput2.X86_64.inputRegion,Vput2.X86_64.outputRegion,Vput2.X86_64.returnRegion,
        Vput2.X86_64.codeRegion,h.arg,h.out,h.link,h.sp]
    · exact lengthInput g
    · exact lengthValid g
    · exact v8
    · exact lengthApart g
    · exact sep
    · exact g.localAlign (off := 40) (by decide) (by decide)
    · exact g.localAlign (off := 48) (by decide) (by decide)
    · exact addrDistinct v8 (lengthValid g) apart
    · rw [← h.sp,h.link];exact reached.2
  have input := fun i (hi : i < 8) => e.readable _ (Or.inr (Or.inr (Or.inr (Or.inr
    (offset_in g.stack (g.localInside (off := 40) (n := 8) (by decide) (by decide)) hi)))))
  have output := fun i (hi : i < 8) => e.writable _ (Or.inr (Or.inr (Or.inr
    (offset_in g.scratch (lengthOutput g) hi))))
  have stk := fun i (hi : i < 9) => e.readable _ (Or.inr (Or.inr (Or.inr (Or.inr
    (offset_in g.stack inside9 hi)))))
  have code := fun i (hi : i < 19) => z.executable _ (offset_in z.valid (a := a.b.child .length)
    (includes (Nat.le_refl (Vput2.Contract.textSize os.profile))) (show i < Vput2.Contract.textSize os.profile by omega))
  rw [← h.arg] at input
  rw [← h.out] at output
  rw [← h.sp] at stk v9
  have img := h.image z
  rw [← site] at code img
  cases os <;> exact ⟨core,h.link,h.direction,sp,v9,fun i hi => (input i hi).1,
    fun i hi => (output i hi).1,fun i hi => (stk i (by omega)).1,fun i hi => (code i hi).1,img,
    fun i hi => (input i hi).2,fun i hi => (output i hi).2,fun i hi => (stk i hi).2,
    fun i hi => (code i hi).2,reached.1,extent⟩

end Quic.StreamFrame.X86_64
