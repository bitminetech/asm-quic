import Proofs.QuicCertExtsARM64Scalar
import Proofs.QuicCertExtsARM64Bytes
namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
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

theorem site5 (e : Loaded load a) (h : At a s 20)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 5 s] s (opa9046bf9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9046bf9_eq _ s h0 h1 h2) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 6 s] s (opa90573fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90573fb_eq _ s h0 h1 h2) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe (buffers a).entry 7 s] s (opd113c3ff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd113c3ff_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (opaa0003f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f3_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe (buffers a).entry 9 s] s (opaa0203f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0203f7_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    Runs a [observe (buffers a).entry 10 s] s (opa9405035 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9405035_eq _ s h0 h1) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+40) 8 = true) :
    Runs a [observe (buffers a).entry 11 s] s (opf90017f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90017f4_eq _ s h0 h1) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 12 s] s (opa9037fff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9037fff_eq _ s h0 h1 h2) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (op8b150295 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b150295_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (op910183f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183f8_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (opcb1402a9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb1402a9_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 16 s] s (opa90053e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90053e9_eq _ s h0 h1 h2) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (op910003e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003e1_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (op910043e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910043e2_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe (buffers a).entry 20 s] s (op97fffcec s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffcec_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (opb5001420 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5001420_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 22 s] s (opa94113e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94113e3_eq _ s h0 h1 h2) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [observe (buffers a).entry 23 s] s (opf94013e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94013e5_eq _ s h0 h1) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (op8b040284 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040284_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op8b050285 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b050285_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opf100c07f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100c07f_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op54001361 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54001361_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (opeb1500bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1500bf_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (op54001321 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54001321_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (opaa0403f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0403f4_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe (buffers a).entry 31 s] s (opeb15029f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb15029f_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe (buffers a).entry 32 s] s (op54001240 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54001240_eq _ s) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (opcb1402a9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb1402a9_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 34 s] s (opa90053e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90053e9_eq _ s h0 h1 h2) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op910003e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003e1_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (op910043e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910043e2_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe (buffers a).entry 38 s] s (op97fffcda s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffcda_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe (buffers a).entry 39 s] s (opb50011e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb50011e0_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 40 s] s (opa94113e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94113e3_eq _ s h0 h1 h2) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [observe (buffers a).entry 41 s] s (opf94013e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94013e5_eq _ s h0 h1) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe (buffers a).entry 42 s] s (op8b040284 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040284_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe (buffers a).entry 43 s] s (op8b050285 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b050285_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe (buffers a).entry 44 s] s (opf100c07f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100c07f_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (op54001121 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54001121_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (opaa0503f6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0503f6_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (opaa0403f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0403f4_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe (buffers a).entry 48 s] s (opcb1402c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb1402c9_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 49 s] s (opa90053e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90053e9_eq _ s h0 h1 h2) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe (buffers a).entry 50 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe (buffers a).entry 51 s] s (op910003e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003e1_eq _ s) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (op910043e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910043e2_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe (buffers a).entry 53 s] s (op97fffccb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffccb_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe (buffers a).entry 54 s] s (opb5001000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5001000_eq _ s) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 55 s] s (opa94113e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94113e3_eq _ s h0 h1 h2) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [observe (buffers a).entry 56 s] s (opf94013e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94013e5_eq _ s h0 h1) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
    Runs a [observe (buffers a).entry 57 s] s (op8b040284 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040284_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (op8b050285 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b050285_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe (buffers a).entry 59 s] s (opf100187f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100187f_eq _ s) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe (buffers a).entry 60 s] s (op54000f41 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000f41_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe (buffers a).entry 61 s] s (opaa0403f9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0403f9_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe (buffers a).entry 62 s] s (opcb0400ba s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0400ba_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
    Runs a [observe (buffers a).entry 63 s] s (opb4000efa s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000efa_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe (buffers a).entry 64 s] s (opaa0503f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0503f4_eq _ s) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
    Runs a [observe (buffers a).entry 65 s] s (opaa1903e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1903e9_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe (buffers a).entry 66 s] s (opd280000a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280000a_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268) :
    Runs a [observe (buffers a).entry 67 s] s (opd280001c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280001c_eq _ s) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272)
    (h0 : s.mem.canRead (reg s 19+reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 68 s] s (op38696a6b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op38696a6b_eq _ s h0) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276) :
    Runs a [observe (buffers a).entry 69 s] s (op3738006a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3738006a_eq _ s) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280) :
    Runs a [observe (buffers a).entry 70 s] s (opf102017f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf102017f_eq _ s) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
    Runs a [observe (buffers a).entry 71 s] s (op54000de0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000de0_eq _ s) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
    Runs a [observe (buffers a).entry 72 s] s (opd378df9c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd378df9c_eq _ s) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
    Runs a [observe (buffers a).entry 73 s] s (opaa0b039c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0b039c_eq _ s) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296) :
    Runs a [observe (buffers a).entry 74 s] s (opaa0b03ea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨74, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0b03ea_eq _ s) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300) :
    Runs a [observe (buffers a).entry 75 s] s (op91000529 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨75, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304) :
    Runs a [observe (buffers a).entry 76 s] s (opeb14013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨76, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb14013f_eq _ s) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308) :
    Runs a [observe (buffers a).entry 77 s] s (op54fffee3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨77, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54fffee3_eq _ s) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312) :
    Runs a [observe (buffers a).entry 78 s] s (op37380d0a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨78, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op37380d0a_eq _ s) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
    Runs a [observe (buffers a).entry 79 s] s (op910183e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨79, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183e9_eq _ s) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 320) :
    Runs a [observe (buffers a).entry 80 s] s (opeb18013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨80, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb18013f_eq _ s) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 324) :
    Runs a [observe (buffers a).entry 81 s] s (op54000220 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨81, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000220_eq _ s) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 328)
    (h0 : s.mem.canRead (reg s 9) 2 = true) :
    Runs a [observe (buffers a).entry 82 s] s (op7940012a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨82, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op7940012a_eq _ s h0) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 332)
    (h0 : s.mem.canRead (reg s 9+2) 2 = true) :
    Runs a [observe (buffers a).entry 83 s] s (op7940052b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨83, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op7940052b_eq _ s h0) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 336) :
    Runs a [observe (buffers a).entry 84 s] s (op91001129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨84, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91001129_eq _ s) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 340) :
    Runs a [observe (buffers a).entry 85 s] s (opeb1a017f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨85, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1a017f_eq _ s) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 344) :
    Runs a [observe (buffers a).entry 86 s] s (op54ffff41 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨86, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54ffff41_eq _ s) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 348) :
    Runs a [observe (buffers a).entry 87 s] s (op8b0a026a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨87, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0a026a_eq _ s) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 352) :
    Runs a [observe (buffers a).entry 88 s] s (op8b19026b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨88, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b19026b_eq _ s) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 356) :
    Runs a [observe (buffers a).entry 89 s] s (opd280000c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨89, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280000c_eq _ s) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360)
    (h0 : s.mem.canRead (reg s 10+reg s 12) 1 = true) :
    Runs a [observe (buffers a).entry 90 s] s (op386c694d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨90, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op386c694d_eq _ s h0) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 364)
    (h0 : s.mem.canRead (reg s 11+reg s 12) 1 = true) :
    Runs a [observe (buffers a).entry 91 s] s (op386c696e s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨91, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op386c696e_eq _ s h0) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 368) :
    Runs a [observe (buffers a).entry 92 s] s (opeb0e01bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨92, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0e01bf_eq _ s) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 372) :
    Runs a [observe (buffers a).entry 93 s] s (op54fffe61 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨93, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54fffe61_eq _ s) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 376) :
    Runs a [observe (buffers a).entry 94 s] s (op9100058c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨94, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9100058c_eq _ s) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 380) :
    Runs a [observe (buffers a).entry 95 s] s (opeb1a019f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨95, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1a019f_eq _ s) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 384) :
    Runs a [observe (buffers a).entry 96 s] s (op54ffff43 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨96, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54ffff43_eq _ s) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 388) :
    Runs a [observe (buffers a).entry 97 s] s (op14000055 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨97, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000055_eq _ s) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 392) :
    Runs a [observe (buffers a).entry 98 s] s (opd280001b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨98, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280001b_eq _ s) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 396) :
    Runs a [observe (buffers a).entry 99 s] s (opcb1402c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨99, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb1402c9_eq _ s) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 100 s] s (opa90053e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨100, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90053e9_eq _ s h0 h1 h2) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404) :
    Runs a [observe (buffers a).entry 101 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨101, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 408) :
    Runs a [observe (buffers a).entry 102 s] s (op910003e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨102, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003e1_eq _ s) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 412) :
    Runs a [observe (buffers a).entry 103 s] s (op910043e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨103, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910043e2_eq _ s) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 416) :
    Runs a [observe (buffers a).entry 104 s] s (op97fffc98 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨104, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffc98_eq _ s) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 420) :
    Runs a [observe (buffers a).entry 105 s] s (opb50009a0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨105, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb50009a0_eq _ s) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 424)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 106 s] s (opa94113e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨106, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94113e3_eq _ s h0 h1 h2) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 428)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [observe (buffers a).entry 107 s] s (opf94013e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨107, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94013e5_eq _ s h0 h1) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 432) :
    Runs a [observe (buffers a).entry 108 s] s (op8b040284 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨108, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040284_eq _ s) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 436) :
    Runs a [observe (buffers a).entry 109 s] s (op8b050285 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨109, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b050285_eq _ s) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 440) :
    Runs a [observe (buffers a).entry 110 s] s (opf100047f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨110, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100047f_eq _ s) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 444) :
    Runs a [observe (buffers a).entry 111 s] s (op54000281 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨111, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000281_eq _ s) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 448) :
    Runs a [observe (buffers a).entry 112 s] s (opcb0400a9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨112, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0400a9_eq _ s) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 452) :
    Runs a [observe (buffers a).entry 113 s] s (opf100053f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨113, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100053f_eq _ s) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 456) :
    Runs a [observe (buffers a).entry 114 s] s (op54000881 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨114, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000881_eq _ s) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 460)
    (h0 : s.mem.canRead (reg s 19+reg s 4) 1 = true) :
    Runs a [observe (buffers a).entry 115 s] s (op38646a69 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨115, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op38646a69_eq _ s h0) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 464) :
    Runs a [observe (buffers a).entry 116 s] s (opf103fd3f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨116, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf103fd3f_eq _ s) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 468) :
    Runs a [observe (buffers a).entry 117 s] s (op54000821 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨117, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000821_eq _ s) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
    Runs a [observe (buffers a).entry 118 s] s (opd280003b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨118, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280003b_eq _ s) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 476) :
    Runs a [observe (buffers a).entry 119 s] s (opaa0503f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨119, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0503f4_eq _ s) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 480) :
    Runs a [observe (buffers a).entry 120 s] s (opcb1402c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨120, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb1402c9_eq _ s) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 484)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 121 s] s (opa90053e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨121, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90053e9_eq _ s h0 h1 h2) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 488) :
    Runs a [observe (buffers a).entry 122 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨122, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 492) :
    Runs a [observe (buffers a).entry 123 s] s (op910003e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨123, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910003e1_eq _ s) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 496) :
    Runs a [observe (buffers a).entry 124 s] s (op910043e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨124, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910043e2_eq _ s) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 500) :
    Runs a [observe (buffers a).entry 125 s] s (op97fffc83 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨125, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fffc83_eq _ s) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 504) :
    Runs a [observe (buffers a).entry 126 s] s (opb5000700 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨126, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5000700_eq _ s) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 508)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 127 s] s (opa94113e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨127, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94113e3_eq _ s h0 h1 h2) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 512)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [observe (buffers a).entry 128 s] s (opf94013e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨128, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94013e5_eq _ s h0 h1) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 516) :
    Runs a [observe (buffers a).entry 129 s] s (op8b040284 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨129, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040284_eq _ s) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 520) :
    Runs a [observe (buffers a).entry 130 s] s (op8b050285 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨130, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b050285_eq _ s) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 524) :
    Runs a [observe (buffers a).entry 131 s] s (opf100107f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨131, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100107f_eq _ s) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 528) :
    Runs a [observe (buffers a).entry 132 s] s (op54000641 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨132, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000641_eq _ s) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 532) :
    Runs a [observe (buffers a).entry 133 s] s (opeb1600bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨133, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1600bf_eq _ s) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 536) :
    Runs a [observe (buffers a).entry 134 s] s (op54000601 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨134, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000601_eq _ s) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 540)
    (h0 : s.mem.canWrite (reg s 24) 2 = true) :
    Runs a [observe (buffers a).entry 135 s] s (op79000319 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨135, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op79000319_eq _ s h0) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 544)
    (h0 : s.mem.canWrite (reg s 24+2) 2 = true) :
    Runs a [observe (buffers a).entry 136 s] s (op7900071a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨136, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op7900071a_eq _ s h0) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 548) :
    Runs a [observe (buffers a).entry 137 s] s (op91001318 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨137, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91001318_eq _ s) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 552) :
    Runs a [observe (buffers a).entry 138 s] s (opf1002b5f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨138, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1002b5f_eq _ s) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 556) :
    Runs a [observe (buffers a).entry 139 s] s (op54000261 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨139, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000261_eq _ s) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 560) :
    Runs a [observe (buffers a).entry 140 s] s (opd2802029 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨140, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2802029_eq _ s) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 564) :
    Runs a [observe (buffers a).entry 141 s] s (opf2b44b49 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨141, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2b44b49_eq _ s) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 568) :
    Runs a [observe (buffers a).entry 142 s] s (opf2c03069 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨142, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2c03069_eq _ s) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 572) :
    Runs a [observe (buffers a).entry 143 s] s (opf2e02089 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨143, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2e02089_eq _ s) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 576) :
    Runs a [observe (buffers a).entry 144 s] s (opeb09039f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨144, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb09039f_eq _ s) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 580) :
    Runs a [observe (buffers a).entry 145 s] s (op540001a1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨145, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540001a1_eq _ s) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 584) :
    Runs a [observe (buffers a).entry 146 s] s (op8b190269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨146, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b190269_eq _ s) (.nil _)

theorem site147 (e : Loaded load a) (h : At a s 588)
    (h0 : s.mem.canRead (reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 147 s] s (op3940012a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨147, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3940012a_eq _ s h0) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 592) :
    Runs a [observe (buffers a).entry 148 s] s (opf100ad5f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨148, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100ad5f_eq _ s) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 596) :
    Runs a [observe (buffers a).entry 149 s] s (op54000121 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨149, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000121_eq _ s) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 600)
    (h0 : s.mem.canRead (reg s 9+1) 1 = true) :
    Runs a [observe (buffers a).entry 150 s] s (op3940052a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨150, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3940052a_eq _ s h0) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 604) :
    Runs a [observe (buffers a).entry 151 s] s (opf100195f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨151, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100195f_eq _ s) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 608) :
    Runs a [observe (buffers a).entry 152 s] s (op540000c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨152, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000c1_eq _ s) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 612)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+40) 8 = true) :
    Runs a [observe (buffers a).entry 153 s] s (opf94017e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨153, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94017e9_eq _ s h0 h1) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 616) :
    Runs a [observe (buffers a).entry 154 s] s (opcb090084 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨154, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb090084_eq _ s) (.nil _)

theorem site155 (e : Loaded load a) (h : At a s 620) :
    Runs a [observe (buffers a).entry 155 s] s (opcb0900a5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨155, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0900a5_eq _ s) (.nil _)

theorem site156 (e : Loaded load a) (h : At a s 624)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 156 s] s (opa90317e4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨156, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90317e4_eq _ s h0 h1 h2) (.nil _)

theorem site157 (e : Loaded load a) (h : At a s 628) :
    Runs a [observe (buffers a).entry 157 s] s (op14000013 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨157, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000013_eq _ s) (.nil _)

theorem site158 (e : Loaded load a) (h : At a s 632) :
    Runs a [observe (buffers a).entry 158 s] s (opb400025b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨158, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb400025b_eq _ s) (.nil _)

theorem site159 (e : Loaded load a) (h : At a s 636) :
    Runs a [observe (buffers a).entry 159 s] s (opf1000f5f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨159, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1000f5f_eq _ s) (.nil _)

theorem site160 (e : Loaded load a) (h : At a s 640) :
    Runs a [observe (buffers a).entry 160 s] s (op540002c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨160, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540002c1_eq _ s) (.nil _)

theorem site161 (e : Loaded load a) (h : At a s 644) :
    Runs a [observe (buffers a).entry 161 s] s (op8b190269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨161, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b190269_eq _ s) (.nil _)

theorem site162 (e : Loaded load a) (h : At a s 648)
    (h0 : s.mem.canRead (reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 162 s] s (op3940012a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨162, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3940012a_eq _ s h0) (.nil _)

theorem site163 (e : Loaded load a) (h : At a s 652)
    (h0 : s.mem.canRead (reg s 9+1) 1 = true) :
    Runs a [observe (buffers a).entry 163 s] s (op3940052b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨163, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3940052b_eq _ s h0) (.nil _)

theorem site164 (e : Loaded load a) (h : At a s 656)
    (h0 : s.mem.canRead (reg s 9+2) 1 = true) :
    Runs a [observe (buffers a).entry 164 s] s (op3940092c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨164, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3940092c_eq _ s h0) (.nil _)

theorem site165 (e : Loaded load a) (h : At a s 660)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 1 = true) :
    Runs a [observe (buffers a).entry 165 s] s (op390103ea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨165, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op390103ea_eq _ s h0 h1) (.nil _)

theorem site166 (e : Loaded load a) (h : At a s 664)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+65) 1 = true) :
    Runs a [observe (buffers a).entry 166 s] s (op390107eb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨166, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op390107eb_eq _ s h0 h1) (.nil _)

theorem site167 (e : Loaded load a) (h : At a s 668)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+66) 1 = true) :
    Runs a [observe (buffers a).entry 167 s] s (op39010bec s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨167, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op39010bec_eq _ s h0 h1) (.nil _)

theorem site168 (e : Loaded load a) (h : At a s 672)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+72) 8 = true) :
    Runs a [observe (buffers a).entry 168 s] s (opf90027fa s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨168, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90027fa_eq _ s h0 h1) (.nil _)

theorem site169 (e : Loaded load a) (h : At a s 676) :
    Runs a [observe (buffers a).entry 169 s] s (op910103e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨169, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e0_eq _ s) (.nil _)

theorem site170 (e : Loaded load a) (h : At a s 680) :
    Runs a [observe (buffers a).entry 170 s] s (op910123e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨170, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910123e1_eq _ s) (.nil _)

theorem site171 (e : Loaded load a) (h : At a s 684) :
    Runs a [observe (buffers a).entry 171 s] s (op910143e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨171, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910143e2_eq _ s) (.nil _)

theorem site172 (e : Loaded load a) (h : At a s 688) :
    Runs a [observe (buffers a).entry 172 s] s (op94000020 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨172, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op94000020_eq _ s) (.nil _)

theorem site173 (e : Loaded load a) (h : At a s 692) :
    Runs a [observe (buffers a).entry 173 s] s (opb5000120 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨173, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5000120_eq _ s) (.nil _)

theorem site174 (e : Loaded load a) (h : At a s 696)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true) :
    Runs a [observe (buffers a).entry 174 s] s (opf9402be9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨174, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9402be9_eq _ s h0 h1) (.nil _)

theorem site175 (e : Loaded load a) (h : At a s 700) :
    Runs a [observe (buffers a).entry 175 s] s (opb40000e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨175, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb40000e9_eq _ s) (.nil _)

theorem site176 (e : Loaded load a) (h : At a s 704) :
    Runs a [observe (buffers a).entry 176 s] s (opaa1603f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨176, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1603f4_eq _ s) (.nil _)

theorem site177 (e : Loaded load a) (h : At a s 708) :
    Runs a [observe (buffers a).entry 177 s] s (op17ffff6e s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨177, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op17ffff6e_eq _ s) (.nil _)

theorem site178 (e : Loaded load a) (h : At a s 712)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 178 s] s (opa94317e4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨178, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94317e4_eq _ s h0 h1 h2) (.nil _)

theorem site179 (e : Loaded load a) (h : At a s 716) :
    Runs a [observe (buffers a).entry 179 s] s (opb4000064 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨179, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000064_eq _ s) (.nil _)

theorem site180 (e : Loaded load a) (h : At a s 720) :
    Runs a [observe (buffers a).entry 180 s] s (opd2800023 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨180, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800023_eq _ s) (.nil _)

theorem site181 (e : Loaded load a) (h : At a s 724) :
    Runs a [observe (buffers a).entry 181 s] s (op14000004 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨181, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000004_eq _ s) (.nil _)

theorem site182 (e : Loaded load a) (h : At a s 728) :
    Runs a [observe (buffers a).entry 182 s] s (opd2800003 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨182, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800003_eq _ s) (.nil _)

theorem site183 (e : Loaded load a) (h : At a s 732) :
    Runs a [observe (buffers a).entry 183 s] s (opd2800004 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨183, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800004_eq _ s) (.nil _)

theorem site184 (e : Loaded load a) (h : At a s 736) :
    Runs a [observe (buffers a).entry 184 s] s (opd2800005 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨184, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800005_eq _ s) (.nil _)

theorem site185 (e : Loaded load a) (h : At a s 740)
    (h0 : s.mem.canWrite (reg s 23) 8 = true)
    (h1 : s.mem.canWrite (reg s 23+8) 8 = true) :
    Runs a [observe (buffers a).entry 185 s] s (opa90012e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨185, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90012e3_eq _ s h0 h1) (.nil _)

theorem site186 (e : Loaded load a) (h : At a s 744)
    (h0 : s.mem.canWrite (reg s 23+16) 8 = true) :
    Runs a [observe (buffers a).entry 186 s] s (opf9000ae5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨186, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000ae5_eq _ s h0) (.nil _)

theorem site187 (e : Loaded load a) (h : At a s 748) :
    Runs a [observe (buffers a).entry 187 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨187, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site188 (e : Loaded load a) (h : At a s 752) :
    Runs a [observe (buffers a).entry 188 s] s (op9113c3ff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨188, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9113c3ff_eq _ s) (.nil _)

theorem site189 (e : Loaded load a) (h : At a s 756)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 189 s] s (opa94573fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨189, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94573fb_eq _ s h0 h1 h2) (.nil _)

theorem site190 (e : Loaded load a) (h : At a s 760)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 190 s] s (opa9446bf9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨190, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9446bf9_eq _ s h0 h1 h2) (.nil _)

theorem site191 (e : Loaded load a) (h : At a s 764)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 191 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨191, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site192 (e : Loaded load a) (h : At a s 768)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 192 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨192, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site193 (e : Loaded load a) (h : At a s 772)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 193 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨193, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site194 (e : Loaded load a) (h : At a s 776)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 194 s] s (opa8c67bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨194, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c67bfd_eq _ s h0 h1 h2) (.nil _)

theorem site195 (e : Loaded load a) (h : At a s 780) :
    Runs a [observe (buffers a).entry 195 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨195, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.CertExts.ARM64
