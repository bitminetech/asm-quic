import Proofs.QuicSegmentAddARM64Scalar
import Proofs.QuicSegmentAddARM64Bytes
namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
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
    Runs a [observe (buffers a).entry 7 s] s (opaa0003fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003fb_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (opaa0303f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0303f3_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    Runs a [observe (buffers a).entry 9 s] s (opa9405429 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9405429_eq _ s h0 h1) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true)
    (h1 : s.mem.canRead (reg s 1+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 10 s] s (opa9412837 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9412837_eq _ s h0 h1) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe (buffers a).entry 11 s] s (op8b0a0056 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0a0056_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (op8b090378 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b090378_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (op9104c318 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9104c318_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (opeb1702bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb1702bf_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (op54000622 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000622_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64)
    (h0 : s.mem.canRead (reg s 24+0) 8 = true) :
    Runs a [observe (buffers a).entry 16 s] s (opf9400319 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400319_eq _ s h0) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (opb4000279 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000279_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (op8b190369 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b190369_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76)
    (h0 : s.mem.canRead (reg s 9+8) 8 = true) :
    Runs a [observe (buffers a).entry 19 s] s (opf940052a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf940052a_eq _ s h0) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80)
    (h0 : s.mem.canRead (reg s 9+16) 8 = true) :
    Runs a [observe (buffers a).entry 20 s] s (opf940092b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf940092b_eq _ s h0) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (op8b0b014b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0b014b_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (opeb0b02bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0b02bf_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (op54000102 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000102_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (opeb0a02bf s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0a02bf_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op54000103 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000103_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opeb17017f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb17017f_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op540004a2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540004a2_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (opcb15016c s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb15016c_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (op8b0c02d6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0c02d6_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (opaa0b03f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0b03f5_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe (buffers a).entry 31 s] s (opaa0903f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0903f8_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe (buffers a).entry 32 s] s (op17ffffee s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op17ffffee_eq _ s) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (opeb0a02ff s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0a02ff_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (op9a8a32fa s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9a8a32fa_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (op14000002 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (opaa1703fa s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1703fa_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (opcb150340 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb150340_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe (buffers a).entry 38 s] s (op91006000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91006000_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    Runs a [observe (buffers a).entry 39 s] s (opf90033e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90033e0_eq _ s h0 h1) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe (buffers a).entry 40 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1b03e0_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe (buffers a).entry 41 s] s (op910183e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe (buffers a).entry 42 s] s (op9101a3e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9101a3e2_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe (buffers a).entry 43 s] s (op97ffcf2d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffcf2d_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    Runs a [observe (buffers a).entry 44 s] s (opf94037e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94037e0_eq _ s h0 h1) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (opb4000220 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000220_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (op8b000369 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b000369_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188)
    (h0 : s.mem.canWrite (reg s 9+0) 8 = true) :
    Runs a [observe (buffers a).entry 47 s] s (opf9000139 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000139_eq _ s h0) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192)
    (h0 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Runs a [observe (buffers a).entry 48 s] s (opf9000535 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000535_eq _ s h0) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe (buffers a).entry 49 s] s (opcb15034a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb15034a_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200)
    (h0 : s.mem.canWrite (reg s 9+16) 8 = true) :
    Runs a [observe (buffers a).entry 50 s] s (opf900092a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf900092a_eq _ s h0) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204)
    (h0 : s.mem.canWrite (reg s 24+0) 8 = true) :
    Runs a [observe (buffers a).entry 51 s] s (opf9000300 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000300_eq _ s h0) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (opaa0903f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0903f8_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe (buffers a).entry 53 s] s (op91006129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91006129_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216)
    (h0 : s.mem.canRead (reg s 22) 1 = true) :
    Runs a [observe (buffers a).entry 54 s] s (op394002cb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op394002cb_eq _ s h0) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220)
    (h0 : s.mem.canWrite (reg s 9) 1 = true) :
    Runs a [observe (buffers a).entry 55 s] s (op3900012b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op3900012b_eq _ s h0) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224) :
    Runs a [observe (buffers a).entry 56 s] s (op910006d6 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910006d6_eq _ s) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
    Runs a [observe (buffers a).entry 57 s] s (op91000529 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91000529_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (opd100054a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd100054a_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe (buffers a).entry 59 s] s (opb5ffff6a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb5ffff6a_eq _ s) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe (buffers a).entry 60 s] s (opaa1a03f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1a03f5_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe (buffers a).entry 61 s] s (op17ffffd1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op17ffffd1_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe (buffers a).entry 62 s] s (opd2800029 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800029_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
    Runs a [observe (buffers a).entry 63 s] s (op14000002 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe (buffers a).entry 64 s] s (opd2800009 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800009_eq _ s) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260)
    (h0 : s.mem.canWrite (reg s 19+0) 8 = true) :
    Runs a [observe (buffers a).entry 65 s] s (opf9000269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000269_eq _ s h0) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe (buffers a).entry 66 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 67 s] s (opa94573fb s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94573fb_eq _ s h0 h1 h2) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 68 s] s (opa9446bf9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9446bf9_eq _ s h0 h1 h2) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 69 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 70 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 71 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 72 s] s (opa8c77bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c77bfd_eq _ s h0 h1 h2) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
    Runs a [observe (buffers a).entry 73 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.SegmentAdd.ARM64
