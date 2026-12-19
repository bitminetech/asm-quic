import Proofs.QuicFrameNewCidARM64Scalar
import Proofs.QuicFrameNewCidARM64Bytes
namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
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
    (h0 : s.mem.canRead (reg s 1+16) 8 = true) :
   Runs a [observe (buffers a).entry 9 s] s (opf9400821 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9400821_eq _ s h0) (.nil _)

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
   Runs a [observe (buffers a).entry 13 s] s (opd280020a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd280020a_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
   Runs a [observe (buffers a).entry 14 s] s (opeb01013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb01013f_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
   Runs a [observe (buffers a).entry 15 s] s (op540010c2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540010c2_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64)
    (h0 : s.mem.canRead (reg s 0+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 16 s] s (op38696803 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38696803_eq _ s h0) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
   Runs a [observe (buffers a).entry 17 s] s (opd346fc66 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd346fc66_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
   Runs a [observe (buffers a).entry 18 s] s (opd2800024 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800024_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
   Runs a [observe (buffers a).entry 19 s] s (op9ac62084 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9ac62084_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
   Runs a [observe (buffers a).entry 20 s] s (opcb090025 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opcb090025_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe (buffers a).entry 21 s] s (opeb0400bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0400bf_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
   Runs a [observe (buffers a).entry 22 s] s (op54000fe3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000fe3_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
   Runs a [observe (buffers a).entry 23 s] s (op8b040124 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b040124_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
   Runs a [observe (buffers a).entry 24 s] s (op92401466 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92401466_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
   Runs a [observe (buffers a).entry 25 s] s (op91000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
   Runs a [observe (buffers a).entry 26 s] s (opeb04013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb04013f_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe (buffers a).entry 27 s] s (op540000a2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540000a2_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112)
    (h0 : s.mem.canRead (reg s 0+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 28 s] s (op38696803 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38696803_eq _ s h0) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
   Runs a [observe (buffers a).entry 29 s] s (opaa062066 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa062066_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
   Runs a [observe (buffers a).entry 30 s] s (op91000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
   Runs a [observe (buffers a).entry 31 s] s (op17fffffb s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op17fffffb_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.mem.canWrite (reg s 2+0) 8 = true) :
   Runs a [observe (buffers a).entry 32 s] s (opf9000046 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9000046_eq _ s h0) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
   Runs a [observe (buffers a).entry 33 s] s (op91002042 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91002042_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
   Runs a [observe (buffers a).entry 34 s] s (opd341fd4a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd341fd4a_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
   Runs a [observe (buffers a).entry 35 s] s (opf100115f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf100115f_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
   Runs a [observe (buffers a).entry 36 s] s (op54fffd41 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54fffd41_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+72) 8 = true) :
   Runs a [observe (buffers a).entry 37 s] s (opf94027f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf94027f6_eq _ s h0 h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
   Runs a [observe (buffers a).entry 38 s] s (opf94023e8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf94023e8_eq _ s h0 h1) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
   Runs a [observe (buffers a).entry 39 s] s (op8b080273 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b080273_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
   Runs a [observe (buffers a).entry 40 s] s (opeb0602df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0602df_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
   Runs a [observe (buffers a).entry 41 s] s (op54000d83 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000d83_eq _ s) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
   Runs a [observe (buffers a).entry 42 s] s (opeb01013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb01013f_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
   Runs a [observe (buffers a).entry 43 s] s (op54000d42 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000d42_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176)
    (h0 : s.mem.canRead (reg s 20+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 44 s] s (op38696a83 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38696a83_eq _ s h0) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
   Runs a [observe (buffers a).entry 45 s] s (op91000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
   Runs a [observe (buffers a).entry 46 s] s (opb4000ce3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb4000ce3_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
   Runs a [observe (buffers a).entry 47 s] s (opd2800287 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800287_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
   Runs a [observe (buffers a).entry 48 s] s (opeb0300ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0300ff_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe (buffers a).entry 49 s] s (op54000c83 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000c83_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
   Runs a [observe (buffers a).entry 50 s] s (opcb090027 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opcb090027_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
   Runs a [observe (buffers a).entry 51 s] s (op91004061 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91004061_eq _ s) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
   Runs a [observe (buffers a).entry 52 s] s (opeb0100ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0100ff_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
   Runs a [observe (buffers a).entry 53 s] s (op54000c03 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000c03_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
   Runs a [observe (buffers a).entry 54 s] s (op8b090021 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b090021_eq _ s) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
   Runs a [observe (buffers a).entry 55 s] s (op8b090294 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b090294_eq _ s) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224)
    (h0 : s.mem.canRead (reg s 19+104) 8 = true) :
   Runs a [observe (buffers a).entry 56 s] s (opf9403667 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403667_eq _ s h0) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
   Runs a [observe (buffers a).entry 57 s] s (opb4000ac7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb4000ac7_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232)
    (h0 : s.mem.canRead (reg s 19+224) 8 = true) :
   Runs a [observe (buffers a).entry 58 s] s (opf9407262 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9407262_eq _ s h0) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : s.mem.canRead (reg s 19+216) 8 = true) :
   Runs a [observe (buffers a).entry 59 s] s (opf9406e67 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9406e67_eq _ s h0) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
   Runs a [observe (buffers a).entry 60 s] s (opeb0700df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0700df_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
   Runs a [observe (buffers a).entry 61 s] s (op54000042 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000042_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
   Runs a [observe (buffers a).entry 62 s] s (opaa0703e6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0703e6_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252)
    (h0 : s.mem.canRead (reg s 19+136) 8 = true) :
   Runs a [observe (buffers a).entry 63 s] s (opf9404664 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9404664_eq _ s h0) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256)
    (h0 : s.mem.canRead (reg s 19+192) 8 = true) :
   Runs a [observe (buffers a).entry 64 s] s (opf9406265 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9406265_eq _ s h0) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
   Runs a [observe (buffers a).entry 65 s] s (opeb0602df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0602df_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
   Runs a [observe (buffers a).entry 66 s] s (op540000e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540000e2_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268) :
   Runs a [observe (buffers a).entry 67 s] s (opb100045f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb100045f_eq _ s) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272) :
   Runs a [observe (buffers a).entry 68 s] s (op54000060 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000060_eq _ s) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276) :
   Runs a [observe (buffers a).entry 69 s] s (opeb16005f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb16005f_eq _ s) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280) :
   Runs a [observe (buffers a).entry 70 s] s (op54000961 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000961_eq _ s) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
   Runs a [observe (buffers a).entry 71 s] s (opaa1603e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1603e2_eq _ s) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
   Runs a [observe (buffers a).entry 72 s] s (op14000044 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000044_eq _ s) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
   Runs a [observe (buffers a).entry 73 s] s (opeb06009f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb06009f_eq _ s) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296) :
   Runs a [observe (buffers a).entry 74 s] s (op54000322 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨74, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000322_eq _ s) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300) :
   Runs a [observe (buffers a).entry 75 s] s (opeb0600bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨75, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0600bf_eq _ s) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304) :
   Runs a [observe (buffers a).entry 76 s] s (op540008a3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨76, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540008a3_eq _ s) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308) :
   Runs a [observe (buffers a).entry 77 s] s (opb100045f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨77, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb100045f_eq _ s) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312) :
   Runs a [observe (buffers a).entry 78 s] s (op54000060 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨78, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000060_eq _ s) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
   Runs a [observe (buffers a).entry 79 s] s (opeb04005f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨79, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb04005f_eq _ s) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 320) :
   Runs a [observe (buffers a).entry 80 s] s (op54000821 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨80, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000821_eq _ s) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 324) :
   Runs a [observe (buffers a).entry 81 s] s (opaa0403e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨81, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0403e2_eq _ s) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 328)
    (h0 : s.mem.canRead (reg s 19+72) 8 = true) :
   Runs a [observe (buffers a).entry 82 s] s (opf9402667 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨82, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9402667_eq _ s h0) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe (buffers a).entry 83 s] s (opb27000e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨83, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb27000e7_eq _ s) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 336)
    (h0 : s.mem.canWrite (reg s 19+72) 8 = true) :
   Runs a [observe (buffers a).entry 84 s] s (opf9002667 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨84, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9002667_eq _ s h0) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 340) :
   Runs a [observe (buffers a).entry 85 s] s (op9101a268 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨85, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101a268_eq _ s) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe (buffers a).entry 86 s] s (opb10004bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨86, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb10004bf_eq _ s) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 348) :
   Runs a [observe (buffers a).entry 87 s] s (op54000400 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨87, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000400_eq _ s) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 352)
    (h0 : s.mem.canRead (reg s 19+160) 8 = true)
    (h1 : s.mem.canRead (reg s 19+160+8) 8 = true) :
   Runs a [observe (buffers a).entry 88 s] s (opa94a2a67 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨88, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94a2a67_eq _ s h0 h1) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 356)
    (h0 : s.mem.canWrite (reg s 8) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+8) 8 = true) :
   Runs a [observe (buffers a).entry 89 s] s (opa9002907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨89, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9002907_eq _ s h0 h1) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360)
    (h0 : s.mem.canRead (reg s 19+176) 8 = true)
    (h1 : s.mem.canRead (reg s 19+176+8) 8 = true) :
   Runs a [observe (buffers a).entry 90 s] s (opa94b2a67 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨90, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94b2a67_eq _ s h0 h1) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 364)
    (h0 : s.mem.canWrite (reg s 8+16) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+16+8) 8 = true) :
   Runs a [observe (buffers a).entry 91 s] s (opa9012907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨91, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9012907_eq _ s h0 h1) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 368)
    (h0 : s.mem.canRead (reg s 19+192) 8 = true)
    (h1 : s.mem.canRead (reg s 19+192+8) 8 = true) :
   Runs a [observe (buffers a).entry 92 s] s (opa94c2a67 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨92, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94c2a67_eq _ s h0 h1) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 372)
    (h0 : s.mem.canWrite (reg s 8+32) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+32+8) 8 = true) :
   Runs a [observe (buffers a).entry 93 s] s (opa9022907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨93, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9022907_eq _ s h0 h1) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 376)
    (h0 : s.mem.canRead (reg s 19+208) 8 = true) :
   Runs a [observe (buffers a).entry 94 s] s (opf9406a67 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨94, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9406a67_eq _ s h0) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 380)
    (h0 : s.mem.canWrite (reg s 8+48) 8 = true) :
   Runs a [observe (buffers a).entry 95 s] s (opf9001907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨95, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9001907_eq _ s h0) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 384) :
   Runs a [observe (buffers a).entry 96 s] s (opeb0502df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨96, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0502df_eq _ s) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 388) :
   Runs a [observe (buffers a).entry 97 s] s (op54000160 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨97, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000160_eq _ s) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 392) :
   Runs a [observe (buffers a).entry 98 s] s (op14000014 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨98, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000014_eq _ s) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 396) :
   Runs a [observe (buffers a).entry 99 s] s (opeb0600bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨99, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0600bf_eq _ s) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe (buffers a).entry 100 s] s (op54000162 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨100, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000162_eq _ s) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404) :
   Runs a [observe (buffers a).entry 101 s] s (opb100045f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨101, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb100045f_eq _ s) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 408) :
   Runs a [observe (buffers a).entry 102 s] s (op54000060 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨102, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000060_eq _ s) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 412) :
   Runs a [observe (buffers a).entry 103 s] s (opeb05005f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨103, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb05005f_eq _ s) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 416) :
   Runs a [observe (buffers a).entry 104 s] s (op54000521 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨104, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000521_eq _ s) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 420) :
   Runs a [observe (buffers a).entry 105 s] s (opaa0503e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨105, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0503e2_eq _ s) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 424) :
   Runs a [observe (buffers a).entry 106 s] s (opeb0402df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨106, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0402df_eq _ s) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 428) :
   Runs a [observe (buffers a).entry 107 s] s (op54000161 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨107, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000161_eq _ s) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 432) :
   Runs a [observe (buffers a).entry 108 s] s (op92800007 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨108, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92800007_eq _ s) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 436)
    (h0 : s.mem.canWrite (reg s 19+192) 8 = true) :
   Runs a [observe (buffers a).entry 109 s] s (opf9006267 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨109, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9006267_eq _ s h0) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 440) :
   Runs a [observe (buffers a).entry 110 s] s (op1400001e s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨110, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op1400001e_eq _ s) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 444) :
   Runs a [observe (buffers a).entry 111 s] s (opeb0402df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨111, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0402df_eq _ s) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe (buffers a).entry 112 s] s (op54000380 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨112, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000380_eq _ s) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 452) :
   Runs a [observe (buffers a).entry 113 s] s (opeb0502df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨113, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0502df_eq _ s) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 456) :
   Runs a [observe (buffers a).entry 114 s] s (op54000340 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨114, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000340_eq _ s) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 460) :
   Runs a [observe (buffers a).entry 115 s] s (opb10004bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨115, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb10004bf_eq _ s) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 464) :
   Runs a [observe (buffers a).entry 116 s] s (op54000040 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨116, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000040_eq _ s) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 468) :
   Runs a [observe (buffers a).entry 117 s] s (op1400001c s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨117, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op1400001c_eq _ s) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
   Runs a [observe (buffers a).entry 118 s] s (op91028268 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨118, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91028268_eq _ s) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 476)
    (h0 : s.mem.canWrite (reg s 8) 8 = true) :
   Runs a [observe (buffers a).entry 119 s] s (opf9000103 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨119, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9000103_eq _ s h0) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 480)
    (h0 : s.mem.canWrite (reg s 8+8) 8 = true) :
   Runs a [observe (buffers a).entry 120 s] s (opf900051f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨120, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf900051f_eq _ s h0) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 484)
    (h0 : s.mem.canWrite (reg s 8+16) 8 = true) :
   Runs a [observe (buffers a).entry 121 s] s (opf900091f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨121, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf900091f_eq _ s h0) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 488)
    (h0 : s.mem.canWrite (reg s 8+24) 8 = true) :
   Runs a [observe (buffers a).entry 122 s] s (opf9000d1f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨122, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9000d1f_eq _ s h0) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 492)
    (h0 : s.mem.canWrite (reg s 8+32) 8 = true) :
   Runs a [observe (buffers a).entry 123 s] s (opf9001116 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨123, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9001116_eq _ s h0) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 496) :
   Runs a [observe (buffers a).entry 124 s] s (op91002108 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨124, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91002108_eq _ s) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 500) :
   Runs a [observe (buffers a).entry 125 s] s (opd2800009 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨125, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800009_eq _ s) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 504)
    (h0 : s.mem.canRead (reg s 20+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 126 s] s (op38696a87 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨126, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38696a87_eq _ s h0) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 508)
    (h0 : s.mem.canWrite (reg s 8+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 127 s] s (op38296907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨127, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38296907_eq _ s h0) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 512) :
   Runs a [observe (buffers a).entry 128 s] s (op91000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨128, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 516) :
   Runs a [observe (buffers a).entry 129 s] s (opeb03013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨129, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb03013f_eq _ s) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 520) :
   Runs a [observe (buffers a).entry 130 s] s (op54ffff83 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨130, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54ffff83_eq _ s) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 524) :
   Runs a [observe (buffers a).entry 131 s] s (op8b030294 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨131, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b030294_eq _ s) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 528) :
   Runs a [observe (buffers a).entry 132 s] s (op91008108 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨132, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91008108_eq _ s) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 532) :
   Runs a [observe (buffers a).entry 133 s] s (opd2800009 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨133, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800009_eq _ s) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 536) :
   Runs a [observe (buffers a).entry 134 s] s (opd2800203 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨134, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800203_eq _ s) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 540)
    (h0 : s.mem.canRead (reg s 20+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 135 s] s (op38696a87 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨135, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38696a87_eq _ s h0) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 544)
    (h0 : s.mem.canWrite (reg s 8+reg s 9) 1 = true) :
   Runs a [observe (buffers a).entry 136 s] s (op38296907 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨136, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38296907_eq _ s h0) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 548) :
   Runs a [observe (buffers a).entry 137 s] s (op91000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨137, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 552) :
   Runs a [observe (buffers a).entry 138 s] s (opeb03013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨138, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb03013f_eq _ s) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 556) :
   Runs a [observe (buffers a).entry 139 s] s (op54ffff83 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨139, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54ffff83_eq _ s) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 560)
    (h0 : s.mem.canWrite (reg s 19+216) 8 = true)
    (h1 : s.mem.canWrite (reg s 19+216+8) 8 = true) :
   Runs a [observe (buffers a).entry 140 s] s (opa90d8a66 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨140, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa90d8a66_eq _ s h0 h1) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 564) :
   Runs a [observe (buffers a).entry 141 s] s (opd2800007 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨141, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800007_eq _ s) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 568) :
   Runs a [observe (buffers a).entry 142 s] s (op14000004 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨142, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000004_eq _ s) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 572) :
   Runs a [observe (buffers a).entry 143 s] s (opd2800147 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨143, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800147_eq _ s) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 576) :
   Runs a [observe (buffers a).entry 144 s] s (op14000002 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨144, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 580) :
   Runs a [observe (buffers a).entry 145 s] s (opd2800127 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨145, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800127_eq _ s) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 584)
    (h0 : s.mem.canWrite (reg s 21) 8 = true)
    (h1 : s.mem.canWrite (reg s 21+8) 8 = true) :
   Runs a [observe (buffers a).entry 146 s] s (opa90006a7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨146, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa90006a7_eq _ s h0 h1) (.nil _)

theorem site147 (e : Loaded load a) (h : At a s 588) :
   Runs a [observe (buffers a).entry 147 s] s (opd2800000 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨147, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 592) :
   Runs a [observe (buffers a).entry 148 s] s (op14000002 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨148, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 596) :
   Runs a [observe (buffers a).entry 149 s] s (opd2800040 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨149, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800040_eq _ s) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 600)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
   Runs a [observe (buffers a).entry 150 s] s (opa94363f7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨150, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 604)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
   Runs a [observe (buffers a).entry 151 s] s (opa9425bf5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨151, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 608)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
   Runs a [observe (buffers a).entry 152 s] s (opa94153f3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨152, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 612)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
   Runs a [observe (buffers a).entry 153 s] s (opa8c77bfd s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨153, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa8c77bfd_eq _ s h0 h1 h2) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 616) :
   Runs a [observe (buffers a).entry 154 s] s (opd65f03c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨154, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.FrameNewCid.ARM64
