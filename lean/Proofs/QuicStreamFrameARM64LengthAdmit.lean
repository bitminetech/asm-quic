import Proofs.QuicStreamFrameLength
import Expected.QuicStreamFrameARM64LengthCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Plan

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.StreamFree.Registered (wordAt)

structure AtLength {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) []
  value : wordAt (bytes s.mem) (localPtr os.profile a.b 40) = lengthValue a.b.q fit
  pc : s.pc = (a.b.child .length)
  live : s.status = .Running
  sp : s.sp = (childSP os.profile a.b)
  arg : s.readReg64 .x0 = (localPtr os.profile a.b 40)
  out : s.readReg64 .x1 = (localPtr os.profile a.b 48)
  link : s.readReg64 .lr = (continuation (a.calls (lengthSite os.profile)))

variable {fit : representable a.b.q}

theorem AtLength.input (h : AtLength a fit s) (e : Loaded l a) :
    s.mem.read64 (s.readReg64 .x0) = lengthValue a.b.q fit := by
  rw [h.arg,read_word _ _ (lengthInput e.geometry)];exact h.value

theorem AtLength.image (h : AtLength a fit s) (z : LengthImage a) :
    Vput2.ARM64.HasImage (a.b.child .length) s.mem := by
  apply z.image _ _ (MemoryFrame.perm h.frame)
  intro v hit
  have eq := h.bank.outside _ (fun q => z.stack _ (submem (Geometry.scratchStack _ _) q) hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtLength.granted (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a) :
    LengthLoaded os (a.calls (lengthSite os.profile)) s := by
  have g := e.geometry
  have site := lengthTarget e.located
  have span := lengthSpan g e.bound
  have next := lengthNext g e.bound
  have stack : os.profile.stack = 0 := by cases os <;> rfl
  have len : Vput2.Contract.textSize os.profile = 28 := by cases os <;> rfl
  have valid := z.valid
  have sep := lengthAway g z.stack
  unfold lengthCode at valid sep
  rw [len] at valid sep
  have sp : s.sp.toNat%16 = 0 := by rw [h.sp,childSP,g.nested_aligned,stack]
  have small : (s.mem.read64 (s.readReg64 .x0)).toNat < 16384 := by
    rw [h.input e];exact lengthBound _ _
  have width : lengthWindow os.profile = 8 := by cases os <;> rfl
  rw [width] at span
  have extent := subvalid g.code span
  have ret := next.1
  rw [show lengthWindow os.profile - os.profile.callLength = 4 by cases os <;> rfl] at ret
  have core : Vput2.ARM64.ScopedEntry (a.calls (lengthSite os.profile)).actualEntry s := by
    rw [site]
    refine ⟨h.live,h.pc,h.image z,?_,?_,?_,?_,valid,?_,?_,small,?_,?_⟩ <;> simp only [h.arg,h.out]
    · exact g.localAlign (off := 40) (by decide) (by decide)
    · exact g.localAlign (off := 48) (by decide) (by decide)
    · exact lengthInput g
    · exact lengthValid g
    · exact h.frame.read e _ _ (.inr (.inr (.inr (.inr (g.localInside (off := 40) (by decide) (by decide))))))
    · exact h.frame.write e _ _ (.inr (.inr (.inr (lengthOutput g))))
    · exact addrDistinct (lengthInput g) (lengthValid g) (lengthApart g)
    · exact addrDistinct (lengthValid g) valid (fun v hit text => sep v text hit)
  have align : (continuation (a.calls (lengthSite os.profile))).toNat % 4 = 0 := by
    rw [next.2]
    have := z.aligned
    cases os <;> simp only [Quic.HeapAlloc.ARM64.OS.profile,lengthCall,Profile.callLength] <;> omega
  have exec := (MemoryFrame.executable h.frame _ _).trans (e.executable _ _ ret)
  cases os <;> exact ⟨core,h.link,sp,align,extent,exec⟩

end Quic.StreamFrame.ARM64
