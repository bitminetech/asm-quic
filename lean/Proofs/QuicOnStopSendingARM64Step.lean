import Proofs.QuicOnStopSendingARM64Bytes
namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Runs (a : Invocation os) := Path engine os.profile (buffers a)

structure At (a : Invocation os) (s : State) (off : Nat) : Prop where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  live : s.status = .Running
  frame : Framed a s

theorem start (e : Loaded load a) : At a a.initial 0 := by
  refine ⟨?_, e.live, Framed.start _⟩
  change a.initial.pc = a.b.entry + 0#64
  rw [e.pc, BitVec.add_zero]

theorem site0 (e : Loaded load a) (h : At a s 0)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9ba7bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9ba7bfd_eq _ s h0 h1 h2) (.nil _)

theorem site1 (e : Loaded load a) (h : At a s 4) :
    Runs a [observe (buffers a).entry 1 s] s (op910003fd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨1, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003fd_eq _ s) (.nil _)

theorem site2 (e : Loaded load a) (h : At a s 8)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 2 s] s (opa90153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨2, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90153f3_eq _ s h0 h1 h2) (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 12)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 3 s] s (opa9025bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨3, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9025bf5_eq _ s h0 h1 h2) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 16)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 4 s] s (opa90363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨4, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90363f7_eq _ s h0 h1 h2) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe (buffers a).entry 5 s] s (opaa0003f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f3_eq _ s) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24) :
    Runs a [observe (buffers a).entry 6 s] s (opaa0203f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0203f4_eq _ s) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true) :
    Runs a [observe (buffers a).entry 7 s] s (opf9400835 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400835_eq _ s h0) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (op97fffeb0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffeb0_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36)
    (h0 : s.mem.canRead (reg s 20+8) 8 = true) :
    Runs a [observe (buffers a).entry 9 s] s (opf9400689 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400689_eq _ s h0) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe (buffers a).entry 10 s] s (opb4000209 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000209_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe (buffers a).entry 11 s] s (op8b09026a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b09026a_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48)
    (h0 : s.mem.canRead (reg s 10+48) 8 = true) :
    Runs a [observe (buffers a).entry 12 s] s (opf9401949 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9401949_eq _ s h0) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (opf275013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf275013f_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (op54000181 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000181_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60)
    (h0 : s.mem.canWrite (reg s 10+56) 8 = true) :
    Runs a [observe (buffers a).entry 15 s] s (opf9001d55 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9001d55_eq _ s h0) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64)
    (h0 : s.mem.canWrite (reg s 10+64) 8 = true) :
    Runs a [observe (buffers a).entry 16 s] s (opf9002155 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002155_eq _ s h0) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (opd281400b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd281400b_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (opaa0b0129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0b0129_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (opf272013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf272013f_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe (buffers a).entry 20 s] s (op54000041 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000041_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (opb27d0129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb27d0129_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88)
    (h0 : s.mem.canWrite (reg s 10+48) 8 = true) :
    Runs a [observe (buffers a).entry 22 s] s (opf9001949 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9001949_eq _ s h0) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (op91002281 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91002281_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op97fffd4b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffd4b_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 26 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 27 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 28 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 29 s] s (opa8c67bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c67bfd_eq _ s h0 h1 h2) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnStopSending.ARM64
