import Proofs.QuicFrameStreamARM64Bytes
namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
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
    (h1 : s.mem.canWrite (s.sp-112) 8 = true)
    (h2 : s.mem.canWrite (s.sp-112+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9b97bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9b97bfd_eq _ s h0 h1 h2) (.nil _)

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

theorem site7 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe (buffers a).entry 7 s] s (opaa0303f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0303f5_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    Runs a [observe (buffers a).entry 8 s] s (opa9402428 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9402428_eq _ s h0 h1) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true)
    (h1 : s.mem.canRead (reg s 1+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 9 s] s (opa9415821 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9415821_eq _ s h0 h1) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true) :
    Runs a [observe (buffers a).entry 10 s] s (opf90023e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90023e8_eq _ s h0 h1) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe (buffers a).entry 11 s] s (opaa1403e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1403e0_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (op910123e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910123e2_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (opd280010a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd280010a_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (opd2800006 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800006_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (opea0a02df s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opea0a02df_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (op54000260 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000260_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (opeb01013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb01013f_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (op54000522 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000522_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76)
    (h0 : s.mem.canRead (reg s 0+reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 19 s] s (op38696803 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op38696803_eq _ s h0) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe (buffers a).entry 20 s] s (opd346fc66 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd346fc66_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (opd2800024 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800024_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (op9ac62084 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9ac62084_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (opcb090025 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb090025_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (opeb0400bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0400bf_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op54000443 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000443_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (op8b040124 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b040124_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op92401466 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op92401466_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (op91000529 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (opeb04013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb04013f_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (op540000a2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540000a2_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124)
    (h0 : s.mem.canRead (reg s 0+reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 31 s] s (op38696803 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op38696803_eq _ s h0) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe (buffers a).entry 32 s] s (opaa062066 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa062066_eq _ s) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (op91000529 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (op17fffffb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op17fffffb_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140)
    (h0 : s.mem.canWrite (reg s 2+0) 8 = true) :
    Runs a [observe (buffers a).entry 35 s] s (opf9000046 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000046_eq _ s h0) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op91002042 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91002042_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (opd341fd4a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd341fd4a_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe (buffers a).entry 38 s] s (opf100055f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100055f_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe (buffers a).entry 39 s] s (op54fffce1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54fffce1_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe (buffers a).entry 40 s] s (opcb090028 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb090028_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+88) 8 = true) :
    Runs a [observe (buffers a).entry 41 s] s (opf9402feb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9402feb_eq _ s h0 h1) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe (buffers a).entry 42 s] s (opeb08017f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb08017f_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe (buffers a).entry 43 s] s (op54000208 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000208_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe (buffers a).entry 44 s] s (opf27f02df s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf27f02df_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (op9a8b010b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a8b010b_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+88) 8 = true) :
    Runs a [observe (buffers a).entry 46 s] s (opf9002feb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002feb_eq _ s h0 h1) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (op8b0b0137 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0b0137_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe (buffers a).entry 48 s] s (op92400928 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op92400928_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe (buffers a).entry 49 s] s (op924002ca s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op924002ca_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    Runs a [observe (buffers a).entry 50 s] s (opa9062be8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9062be8_eq _ s h0 h1 h2) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe (buffers a).entry 51 s] s (op927df129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op927df129_eq _ s) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe (buffers a).entry 53 s] s (op910103e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e1_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe (buffers a).entry 54 s] s (op8b090282 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b090282_eq _ s) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
    Runs a [observe (buffers a).entry 55 s] s (opaa1503e3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1503e3_eq _ s) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224) :
    Runs a [observe (buffers a).entry 56 s] s (op97fff54c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97fff54c_eq _ s) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    Runs a [observe (buffers a).entry 57 s] s (opf90006b7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90006b7_eq _ s h0) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (op14000002 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe (buffers a).entry 59 s] s (opd2800040 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800040_eq _ s) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 60 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 61 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 62 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 63 s] s (opa8c77bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c77bfd_eq _ s h0 h1 h2) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe (buffers a).entry 64 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.FrameStream.ARM64
