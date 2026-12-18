import Proofs.QuicDerTimeARM64Bytes
namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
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
    (h1 : s.mem.canWrite (s.sp-160) 8 = true)
    (h2 : s.mem.canWrite (s.sp-160+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9b67bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9b67bfd_eq _ s h0 h1 h2) (.nil _)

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
    Runs a [observe (buffers a).entry 7 s] s (opaa0203f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0203f8_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    Runs a [observe (buffers a).entry 8 s] s (opf9400037 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400037_eq _ s h0) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36)
    (h0 : s.mem.canRead (reg s 1+8) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8+8) 8 = true) :
    Runs a [observe (buffers a).entry 9 s] s (opa940a829 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa940a829_eq _ s h0 h1) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe (buffers a).entry 10 s] s (op8b090013 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b090013_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe (buffers a).entry 11 s] s (opcb09014a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb09014a_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (opf1005eff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1005eff_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (op540000e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000e0_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (opf10062ff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf10062ff_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (op54000ee1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000ee1_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (opf1003d5f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1003d5f_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (op54000ea1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000ea1_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (opd2800094 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800094_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (op14000004 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000004_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe (buffers a).entry 20 s] s (opf100355f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100355f_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (op54000e21 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000e21_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (opd2800054 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800054_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (op8b0a0269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0a0269_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96)
    (h0 : s.mem.canRead (reg s 9+(-1)) 1 = true) :
    Runs a [observe (buffers a).entry 24 s] s (op385ff129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op385ff129_eq _ s h0) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op7101693f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op7101693f_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (op54000d81 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000d81_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op9101c3f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9101c3f5_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (op910283f6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910283f6_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116)
    (h0 : s.mem.canRead (reg s 19+0) 1 = true) :
    Runs a [observe (buffers a).entry 29 s] s (op39400269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op39400269_eq _ s h0) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 1 = true) :
    Runs a [observe (buffers a).entry 30 s] s (op3901a3e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3901a3e9_eq _ s h0 h1) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124)
    (h0 : s.mem.canRead (reg s 19+1) 1 = true) :
    Runs a [observe (buffers a).entry 31 s] s (op39400669 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op39400669_eq _ s h0) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+105) 1 = true) :
    Runs a [observe (buffers a).entry 32 s] s (op3901a7e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3901a7e9_eq _ s h0 h1) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (opf100129f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100129f_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (op540000a1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000a1_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140)
    (h0 : s.mem.canRead (reg s 19+2) 1 = true) :
    Runs a [observe (buffers a).entry 35 s] s (op39400a69 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op39400a69_eq _ s h0) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+106) 1 = true) :
    Runs a [observe (buffers a).entry 36 s] s (op3901abe9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3901abe9_eq _ s h0 h1) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148)
    (h0 : s.mem.canRead (reg s 19+3) 1 = true) :
    Runs a [observe (buffers a).entry 37 s] s (op39400e69 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op39400e69_eq _ s h0) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+107) 1 = true) :
    Runs a [observe (buffers a).entry 38 s] s (op3901afe9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3901afe9_eq _ s h0 h1) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    Runs a [observe (buffers a).entry 39 s] s (opf90033f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90033f4_eq _ s h0 h1) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe (buffers a).entry 40 s] s (op9101a3e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9101a3e0_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe (buffers a).entry 41 s] s (op910183e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe (buffers a).entry 42 s] s (opaa1503e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1503e2_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe (buffers a).entry 43 s] s (op97ffffc5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffffc5_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe (buffers a).entry 44 s] s (op8b140273 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b140273_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (opd2800054 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800054_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (op910022b5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910022b5_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (opeb1602bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1602bf_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe (buffers a).entry 48 s] s (op54fffda1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54fffda1_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 49 s] s (opf9403bf4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9403bf4_eq _ s h0 h1) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe (buffers a).entry 50 s] s (opb100069f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb100069f_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe (buffers a).entry 51 s] s (op54000a60 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000a60_eq _ s) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (opf1005eff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1005eff_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe (buffers a).entry 53 s] s (op540000a1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000a1_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe (buffers a).entry 54 s] s (opf100ca9f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100ca9f_eq _ s) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
    Runs a [observe (buffers a).entry 55 s] s (op54000042 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000042_eq _ s) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224) :
    Runs a [observe (buffers a).entry 56 s] s (op91019294 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91019294_eq _ s) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
    Runs a [observe (buffers a).entry 57 s] s (op911db294 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op911db294_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (opb4000994 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000994_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true)
    (h2 : s.mem.canRead (s.sp+120+8) 8 = true) :
    Runs a [observe (buffers a).entry 59 s] s (opa947dbf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa947dbf5_eq _ s h0 h1 h2) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe (buffers a).entry 60 s] s (opd10006a9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd10006a9_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe (buffers a).entry 61 s] s (opf1002d3f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1002d3f_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe (buffers a).entry 62 s] s (op54000908 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000908_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
    Runs a [observe (buffers a).entry 63 s] s (opb40008f6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb40008f6_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe (buffers a).entry 64 s] s (opf1000abf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1000abf_eq _ s) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
    Runs a [observe (buffers a).entry 65 s] s (op540000a0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000a0_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe (buffers a).entry 66 s] s (opca550ea9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opca550ea9_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268) :
    Runs a [observe (buffers a).entry 67 s] s (op92400129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op92400129_eq _ s) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272) :
    Runs a [observe (buffers a).entry 68 s] s (op91007929 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91007929_eq _ s) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276) :
    Runs a [observe (buffers a).entry 69 s] s (op14000009 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000009_eq _ s) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280) :
    Runs a [observe (buffers a).entry 70 s] s (opd2800c89 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800c89_eq _ s) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
    Runs a [observe (buffers a).entry 71 s] s (op9ac90a8a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9ac90a8a_eq _ s) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
    Runs a [observe (buffers a).entry 72 s] s (op9b09d14b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b09d14b_eq _ s) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
    Runs a [observe (buffers a).entry 73 s] s (opf100017f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100017f_eq _ s) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296) :
    Runs a [observe (buffers a).entry 74 s] s (op9a94014a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨74, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a94014a_eq _ s) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300) :
    Runs a [observe (buffers a).entry 75 s] s (opf240055f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨75, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf240055f_eq _ s) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304) :
    Runs a [observe (buffers a).entry 76 s] s (op9a9f17e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨76, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a9f17e9_eq _ s) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308) :
    Runs a [observe (buffers a).entry 77 s] s (op91007129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨77, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91007129_eq _ s) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312) :
    Runs a [observe (buffers a).entry 78 s] s (opeb0902df s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨78, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0902df_eq _ s) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
    Runs a [observe (buffers a).entry 79 s] s (op540006e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨79, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540006e8_eq _ s) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 320)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+136) 8 = true)
    (h2 : s.mem.canRead (s.sp+136+8) 8 = true) :
    Runs a [observe (buffers a).entry 80 s] s (opa948abe9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨80, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa948abe9_eq _ s h0 h1 h2) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 324)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+152) 8 = true) :
    Runs a [observe (buffers a).entry 81 s] s (opf9404feb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨81, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9404feb_eq _ s h0 h1) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 328) :
    Runs a [observe (buffers a).entry 82 s] s (opf1005d3f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨82, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1005d3f_eq _ s) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 332) :
    Runs a [observe (buffers a).entry 83 s] s (op54000668 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨83, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000668_eq _ s) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 336) :
    Runs a [observe (buffers a).entry 84 s] s (opf100ed5f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨84, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100ed5f_eq _ s) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 340) :
    Runs a [observe (buffers a).entry 85 s] s (op54000628 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨85, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000628_eq _ s) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 344) :
    Runs a [observe (buffers a).entry 86 s] s (opf100ed7f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨86, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100ed7f_eq _ s) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 348) :
    Runs a [observe (buffers a).entry 87 s] s (op540005e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨87, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540005e8_eq _ s) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 352) :
    Runs a [observe (buffers a).entry 88 s] s (opd281c20c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨88, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd281c20c_eq _ s) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 356) :
    Runs a [observe (buffers a).entry 89 s] s (op9b0c2d37 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨89, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0c2d37_eq _ s) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360) :
    Runs a [observe (buffers a).entry 90 s] s (opd280078c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨90, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280078c_eq _ s) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 364) :
    Runs a [observe (buffers a).entry 91 s] s (op9b0c5d57 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨91, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0c5d57_eq _ s) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 368) :
    Runs a [observe (buffers a).entry 92 s] s (opf1000abf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨92, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf1000abf_eq _ s) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 372) :
    Runs a [observe (buffers a).entry 93 s] s (op9a9f87e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨93, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a9f87e9_eq _ s) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 376) :
    Runs a [observe (buffers a).entry 94 s] s (opcb090294 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨94, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb090294_eq _ s) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 380) :
    Runs a [observe (buffers a).entry 95 s] s (opd2803209 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨95, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2803209_eq _ s) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 384) :
    Runs a [observe (buffers a).entry 96 s] s (op9ac90a8a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨96, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9ac90a8a_eq _ s) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 388) :
    Runs a [observe (buffers a).entry 97 s] s (op9b09d14b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨97, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b09d14b_eq _ s) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 392) :
    Runs a [observe (buffers a).entry 98 s] s (op910026ac s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨98, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910026ac_eq _ s) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 396) :
    Runs a [observe (buffers a).entry 99 s] s (opd280018d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨99, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280018d_eq _ s) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400) :
    Runs a [observe (buffers a).entry 100 s] s (op9acd098e s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨100, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9acd098e_eq _ s) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404) :
    Runs a [observe (buffers a).entry 101 s] s (op9b0db1cc s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨101, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0db1cc_eq _ s) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 408) :
    Runs a [observe (buffers a).entry 102 s] s (opd280132d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨102, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280132d_eq _ s) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 412) :
    Runs a [observe (buffers a).entry 103 s] s (op9b0d7d8c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨103, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0d7d8c_eq _ s) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 416) :
    Runs a [observe (buffers a).entry 104 s] s (op9100098c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨104, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9100098c_eq _ s) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 420) :
    Runs a [observe (buffers a).entry 105 s] s (opd28000ad s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨105, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd28000ad_eq _ s) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 424) :
    Runs a [observe (buffers a).entry 106 s] s (op9acd098c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨106, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9acd098c_eq _ s) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 428) :
    Runs a [observe (buffers a).entry 107 s] s (op8b16018c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨107, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b16018c_eq _ s) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 432) :
    Runs a [observe (buffers a).entry 108 s] s (opd100058c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨108, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd100058c_eq _ s) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 436) :
    Runs a [observe (buffers a).entry 109 s] s (opd2802dad s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨109, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2802dad_eq _ s) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 440) :
    Runs a [observe (buffers a).entry 110 s] s (op9b0d7d6e s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨110, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0d7d6e_eq _ s) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 444) :
    Runs a [observe (buffers a).entry 111 s] s (op8b4b09ce s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨111, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b4b09ce_eq _ s) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 448) :
    Runs a [observe (buffers a).entry 112 s] s (opd2800c8d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨112, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800c8d_eq _ s) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 452) :
    Runs a [observe (buffers a).entry 113 s] s (op9acd096f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨113, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9acd096f_eq _ s) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 456) :
    Runs a [observe (buffers a).entry 114 s] s (opcb0f01ce s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨114, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0f01ce_eq _ s) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 460) :
    Runs a [observe (buffers a).entry 115 s] s (op8b0c01ce s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨115, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0c01ce_eq _ s) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 464) :
    Runs a [observe (buffers a).entry 116 s] s (opd287562d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨116, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd287562d_eq _ s) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 468) :
    Runs a [observe (buffers a).entry 117 s] s (opf2a0004d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨117, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2a0004d_eq _ s) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
    Runs a [observe (buffers a).entry 118 s] s (opf2c0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨118, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2c0000d_eq _ s) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 476) :
    Runs a [observe (buffers a).entry 119 s] s (opf2e0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨119, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2e0000d_eq _ s) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 480) :
    Runs a [observe (buffers a).entry 120 s] s (op9b0d7d4f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨120, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0d7d4f_eq _ s) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 484) :
    Runs a [observe (buffers a).entry 121 s] s (op8b0e01ef s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨121, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0e01ef_eq _ s) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 488) :
    Runs a [observe (buffers a).entry 122 s] s (opd29f4d8d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨122, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd29f4d8d_eq _ s) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 492) :
    Runs a [observe (buffers a).entry 123 s] s (opf2a0014d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨123, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2a0014d_eq _ s) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 496) :
    Runs a [observe (buffers a).entry 124 s] s (opf2c0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨124, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2c0000d_eq _ s) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 500) :
    Runs a [observe (buffers a).entry 125 s] s (opf2e0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨125, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2e0000d_eq _ s) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 504) :
    Runs a [observe (buffers a).entry 126 s] s (opcb0d01ef s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨126, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0d01ef_eq _ s) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 508) :
    Runs a [observe (buffers a).entry 127 s] s (opd28a300d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨127, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd28a300d_eq _ s) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 512) :
    Runs a [observe (buffers a).entry 128 s] s (opf2a0002d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨128, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2a0002d_eq _ s) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 516) :
    Runs a [observe (buffers a).entry 129 s] s (opf2c0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨129, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2c0000d_eq _ s) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 520) :
    Runs a [observe (buffers a).entry 130 s] s (opf2e0000d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨130, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf2e0000d_eq _ s) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 524) :
    Runs a [observe (buffers a).entry 131 s] s (op9b0d5de0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨131, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9b0d5de0_eq _ s) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 528) :
    Runs a [observe (buffers a).entry 132 s] s (opd2800029 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨132, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800029_eq _ s) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 532) :
    Runs a [observe (buffers a).entry 133 s] s (op14000003 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨133, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000003_eq _ s) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 536) :
    Runs a [observe (buffers a).entry 134 s] s (opd2800009 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨134, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800009_eq _ s) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 540) :
    Runs a [observe (buffers a).entry 135 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨135, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 544)
    (h0 : s.mem.canWrite (reg s 24) 8 = true)
    (h1 : s.mem.canWrite (reg s 24+8) 8 = true) :
    Runs a [observe (buffers a).entry 136 s] s (opa9000309 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨136, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9000309_eq _ s h0 h1) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 548) :
    Runs a [observe (buffers a).entry 137 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨137, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 552)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 138 s] s (opa94573fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨138, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94573fb_eq _ s h0 h1 h2) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 556)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 139 s] s (opa9446bf9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨139, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9446bf9_eq _ s h0 h1 h2) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 560)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 140 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨140, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 564)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 141 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨141, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 568)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 142 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨142, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 572)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 143 s] s (opa8ca7bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨143, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8ca7bfd_eq _ s h0 h1 h2) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 576) :
    Runs a [observe (buffers a).entry 144 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨144, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.DerTime.ARM64
