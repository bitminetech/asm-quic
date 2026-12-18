import Proofs.QuicOnStreamFrameARM64Bytes
namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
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
    (h1 : s.mem.canWrite (s.sp-128) 8 = true)
    (h2 : s.mem.canWrite (s.sp-128+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9b87bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9b87bfd_eq _ s h0 h1 h2) (.nil _)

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
    Runs a [observe (buffers a).entry 7 s] s (opaa0003f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f3_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (opaa0103f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0103f4_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe (buffers a).entry 9 s] s (opaa0203f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0203f5_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe (buffers a).entry 10 s] s (opaa0303f6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0303f6_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44)
    (h0 : s.mem.canRead (reg s 20+16) 8 = true)
    (h1 : s.mem.canRead (reg s 20+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 11 s] s (opa9412697 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9412697_eq _ s h0 h1) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (opab0902f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opab0902f8_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (op540004a2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540004a2_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (opd37eff09 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd37eff09_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (opb5000469 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5000469_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (opaa1603e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1603e2_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (op97ffff7b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffff7b_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72)
    (h0 : s.mem.canRead (reg s 22+8) 8 = true) :
    Runs a [observe (buffers a).entry 18 s] s (opf94006d9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94006d9_eq _ s h0) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (opb4000439 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000439_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe (buffers a).entry 20 s] s (op8b19027a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b19027a_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84)
    (h0 : s.mem.canRead (reg s 26+48) 8 = true) :
    Runs a [observe (buffers a).entry 21 s] s (opf9401b49 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9401b49_eq _ s h0) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (opf278013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf278013f_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (op540003a1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540003a1_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96)
    (h0 : s.mem.canRead (reg s 20+40) 8 = true) :
    Runs a [observe (buffers a).entry 24 s] s (opf9401689 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9401689_eq _ s h0) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    Runs a [observe (buffers a).entry 25 s] s (opa90627f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90627f8_eq _ s h0 h1 h2) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opaa1a03e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1a03e0_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108)
    (h0 : s.mem.canRead (reg s 20+0) 8 = true) :
    Runs a [observe (buffers a).entry 27 s] s (opf9400289 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400289_eq _ s h0) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (op8b090261 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b090261_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (op910183e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183e2_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (opaa1603e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1603e3_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe (buffers a).entry 31 s] s (op97ffffb9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffffb9_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.mem.canRead (reg s 22+0) 8 = true) :
    Runs a [observe (buffers a).entry 32 s] s (opf94002c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94002c9_eq _ s h0) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (opb5000269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5000269_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136)
    (h0 : s.mem.canRead (reg s 26+312) 8 = true) :
    Runs a [observe (buffers a).entry 34 s] s (opf9409f49 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9409f49_eq _ s h0) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (opeb0902ff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0902ff_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op9a8922e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a8922e9_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (opeb18013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb18013f_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe (buffers a).entry 38 s] s (op540001c2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540001c2_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe (buffers a).entry 39 s] s (opcb17012a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb17012a_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160)
    (h0 : s.mem.canRead (reg s 20+32) 8 = true) :
    Runs a [observe (buffers a).entry 40 s] s (opf940128b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf940128b_eq _ s h0) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe (buffers a).entry 41 s] s (op8b0a016a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0a016a_eq _ s) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    Runs a [observe (buffers a).entry 42 s] s (opa90627f9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa90627f9_eq _ s h0 h1 h2) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true)
    (h2 : s.mem.canWrite (s.sp+112+8) 8 = true) :
    Runs a [observe (buffers a).entry 43 s] s (opa9072bf8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9072bf8_eq _ s h0 h1 h2) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe (buffers a).entry 44 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (op910183e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (opaa1503e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1503e2_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (opaa1603e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1603e3_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe (buffers a).entry 48 s] s (op9400000c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9400000c_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe (buffers a).entry 49 s] s (op14000003 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000003_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe (buffers a).entry 50 s] s (opd2800069 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800069_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204)
    (h0 : s.mem.canWrite (reg s 22) 8 = true)
    (h1 : s.mem.canWrite (reg s 22+8) 8 = true) :
    Runs a [observe (buffers a).entry 51 s] s (opa9007ec9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9007ec9_eq _ s h0 h1) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 53 s] s (opa94573fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94573fb_eq _ s h0 h1 h2) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 54 s] s (opa9446bf9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9446bf9_eq _ s h0 h1 h2) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 55 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 56 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 57 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 58 s] s (opa8c87bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c87bfd_eq _ s h0 h1 h2) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe (buffers a).entry 59 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnStreamFrame.ARM64
