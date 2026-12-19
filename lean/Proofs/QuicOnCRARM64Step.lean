import Proofs.QuicOnCRARM64Scalar
import Proofs.QuicOnCRARM64Bytes
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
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
    (h0 : s.mem.canRead (reg s 1+8) 8 = true) :
   Runs a [observe (buffers a).entry 0 s] s (opf9400423 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9400423_eq _ s h0) (.nil _)

theorem site1 (e : Loaded load a) (h : At a s 4)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
   Runs a [observe (buffers a).entry 1 s] s (opf9400021 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨1, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9400021_eq _ s h0) (.nil _)

theorem site2 (e : Loaded load a) (h : At a s 8) :
   Runs a [observe (buffers a).entry 2 s] s (opeb03003f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨2, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb03003f_eq _ s) (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 12) :
   Runs a [observe (buffers a).entry 3 s] s (op54000e22 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨3, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000e22_eq _ s) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 16)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
   Runs a [observe (buffers a).entry 4 s] s (op38616807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨4, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38616807_eq _ s h0) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 20) :
   Runs a [observe (buffers a).entry 5 s] s (opd2802da8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2802da8_eq _ s) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24) :
   Runs a [observe (buffers a).entry 6 s] s (opf10000ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf10000ff_eq _ s) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
   Runs a [observe (buffers a).entry 7 s] s (op54000040 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000040_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
   Runs a [observe (buffers a).entry 8 s] s (opd28025e8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd28025e8_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
   Runs a [observe (buffers a).entry 9 s] s (op8b070021 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b070021_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
   Runs a [observe (buffers a).entry 10 s] s (op91000421 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000421_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
   Runs a [observe (buffers a).entry 11 s] s (op91000824 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000824_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
   Runs a [observe (buffers a).entry 12 s] s (opeb03009f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb03009f_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
   Runs a [observe (buffers a).entry 13 s] s (op54000ce8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000ce8_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
   Runs a [observe (buffers a).entry 14 s] s (op38616806 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38616806_eq _ s h0) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
   Runs a [observe (buffers a).entry 15 s] s (opd378dcc6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dcc6_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
   Runs a [observe (buffers a).entry 16 s] s (op9100042b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100042b_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 17 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
   Runs a [observe (buffers a).entry 18 s] s (op8b0900c6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900c6_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
   Runs a [observe (buffers a).entry 19 s] s (op8b0400c6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0400c6_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
   Runs a [observe (buffers a).entry 20 s] s (opeb0300df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0300df_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe (buffers a).entry 21 s] s (op54000be8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000be8_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
   Runs a [observe (buffers a).entry 22 s] s (opeb0300df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0300df_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
   Runs a [observe (buffers a).entry 23 s] s (op54000040 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000040_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
   Runs a [observe (buffers a).entry 24 s] s (opd2800028 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800028_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
   Runs a [observe (buffers a).entry 25 s] s (opaa0603e3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0603e3_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
   Runs a [observe (buffers a).entry 26 s] s (opaa0403e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0403e1_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe (buffers a).entry 27 s] s (opeb03003f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb03003f_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
   Runs a [observe (buffers a).entry 28 s] s (op54000ac0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000ac0_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
   Runs a [observe (buffers a).entry 29 s] s (op91001026 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91001026_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
   Runs a [observe (buffers a).entry 30 s] s (opeb0300df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0300df_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
   Runs a [observe (buffers a).entry 31 s] s (op54000aa8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000aa8_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.mem.canRead (reg s 0+reg s 1) 1 = true) :
   Runs a [observe (buffers a).entry 32 s] s (op38616805 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op38616805_eq _ s h0) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
   Runs a [observe (buffers a).entry 33 s] s (opd378dca5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dca5_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
   Runs a [observe (buffers a).entry 34 s] s (op9100042b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100042b_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 35 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
   Runs a [observe (buffers a).entry 36 s] s (op8b0900a5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900a5_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
   Runs a [observe (buffers a).entry 37 s] s (op9100082b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100082b_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 38 s] s (op386b6807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6807_eq _ s h0) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
   Runs a [observe (buffers a).entry 39 s] s (opd378dce7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dce7_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
   Runs a [observe (buffers a).entry 40 s] s (op91000c2b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000c2b_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 41 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
   Runs a [observe (buffers a).entry 42 s] s (op8b0900e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900e7_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
   Runs a [observe (buffers a).entry 43 s] s (op8b0700c6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0700c6_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
   Runs a [observe (buffers a).entry 44 s] s (opeb0300df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0300df_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
   Runs a [observe (buffers a).entry 45 s] s (op540008e8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540008e8_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
   Runs a [observe (buffers a).entry 46 s] s (opf104bd1f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf104bd1f_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
   Runs a [observe (buffers a).entry 47 s] s (op54000820 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000820_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
   Runs a [observe (buffers a).entry 48 s] s (opaa0403ea s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0403ea_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe (buffers a).entry 49 s] s (opeb01015f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb01015f_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
   Runs a [observe (buffers a).entry 50 s] s (op54000220 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000220_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204)
    (h0 : s.mem.canRead (reg s 0+reg s 10) 1 = true) :
   Runs a [observe (buffers a).entry 51 s] s (op386a6807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386a6807_eq _ s h0) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
   Runs a [observe (buffers a).entry 52 s] s (opd378dce7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dce7_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
   Runs a [observe (buffers a).entry 53 s] s (op9100054b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100054b_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 54 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
   Runs a [observe (buffers a).entry 55 s] s (op8b0900e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900e7_eq _ s) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224) :
   Runs a [observe (buffers a).entry 56 s] s (opeb0500ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0500ff_eq _ s) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
   Runs a [observe (buffers a).entry 57 s] s (op540006c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540006c0_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
   Runs a [observe (buffers a).entry 58 s] s (op9100094b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100094b_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 59 s] s (op386b6807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6807_eq _ s h0) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
   Runs a [observe (buffers a).entry 60 s] s (opd378dce7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dce7_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
   Runs a [observe (buffers a).entry 61 s] s (op91000d4b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000d4b_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 62 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
   Runs a [observe (buffers a).entry 63 s] s (op8b0900e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900e7_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
   Runs a [observe (buffers a).entry 64 s] s (op8b07014a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b07014a_eq _ s) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
   Runs a [observe (buffers a).entry 65 s] s (op9100114a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100114a_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
   Runs a [observe (buffers a).entry 66 s] s (op17ffffef s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op17ffffef_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268) :
   Runs a [observe (buffers a).entry 67 s] s (opf100051f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf100051f_eq _ s) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272) :
   Runs a [observe (buffers a).entry 68 s] s (op54000580 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000580_eq _ s) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276) :
   Runs a [observe (buffers a).entry 69 s] s (opf10034bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf10034bf_eq _ s) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280) :
   Runs a [observe (buffers a).entry 70 s] s (op54000160 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000160_eq _ s) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
   Runs a [observe (buffers a).entry 71 s] s (opf100e4bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf100e4bf_eq _ s) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
   Runs a [observe (buffers a).entry 72 s] s (op54000508 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000508_eq _ s) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
   Runs a [observe (buffers a).entry 73 s] s (opd2988067 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2988067_eq _ s) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296) :
   Runs a [observe (buffers a).entry 74 s] s (opf2a00727 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨74, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf2a00727_eq _ s) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300) :
   Runs a [observe (buffers a).entry 75 s] s (opf2c7c007 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨75, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf2c7c007_eq _ s) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304) :
   Runs a [observe (buffers a).entry 76 s] s (opf2e04147 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨76, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf2e04147_eq _ s) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308) :
   Runs a [observe (buffers a).entry 77 s] s (op9ac524e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨77, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9ac524e7_eq _ s) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312) :
   Runs a [observe (buffers a).entry 78 s] s (opf24000ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨78, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf24000ff_eq _ s) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
   Runs a [observe (buffers a).entry 79 s] s (op54000401 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨79, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000401_eq _ s) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 320) :
   Runs a [observe (buffers a).entry 80 s] s (op14000020 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨80, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000020_eq _ s) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 324) :
   Runs a [observe (buffers a).entry 81 s] s (opd2802648 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨81, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2802648_eq _ s) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 328) :
   Runs a [observe (buffers a).entry 82 s] s (op9100202a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨82, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100202a_eq _ s) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe (buffers a).entry 83 s] s (opeb06015f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨83, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb06015f_eq _ s) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 336) :
   Runs a [observe (buffers a).entry 84 s] s (op54000388 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨84, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000388_eq _ s) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 340) :
   Runs a [observe (buffers a).entry 85 s] s (op9100102b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨85, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100102b_eq _ s) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 344)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 86 s] s (op386b6807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨86, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6807_eq _ s h0) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 348) :
   Runs a [observe (buffers a).entry 87 s] s (opd378dce7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨87, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dce7_eq _ s) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 352) :
   Runs a [observe (buffers a).entry 88 s] s (op9100142b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨88, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100142b_eq _ s) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 356)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 89 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨89, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360) :
   Runs a [observe (buffers a).entry 90 s] s (op8b0900e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨90, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900e7_eq _ s) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 364) :
   Runs a [observe (buffers a).entry 91 s] s (opf24000ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨91, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf24000ff_eq _ s) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 368) :
   Runs a [observe (buffers a).entry 92 s] s (op54000281 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨92, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000281_eq _ s) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 372) :
   Runs a [observe (buffers a).entry 93 s] s (op9100182a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨93, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100182a_eq _ s) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 376) :
   Runs a [observe (buffers a).entry 94 s] s (op8b0a00e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨94, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0a00e7_eq _ s) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 380) :
   Runs a [observe (buffers a).entry 95 s] s (opeb0600ff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨95, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb0600ff_eq _ s) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 384) :
   Runs a [observe (buffers a).entry 96 s] s (op54000201 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨96, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000201_eq _ s) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 388) :
   Runs a [observe (buffers a).entry 97 s] s (opd2802508 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨97, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2802508_eq _ s) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 392)
    (h0 : s.mem.canRead (reg s 0+reg s 10) 1 = true) :
   Runs a [observe (buffers a).entry 98 s] s (op386a6807 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨98, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386a6807_eq _ s h0) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 396) :
   Runs a [observe (buffers a).entry 99 s] s (opd378dce7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨99, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd378dce7_eq _ s) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe (buffers a).entry 100 s] s (op9100054b s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨100, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100054b_eq _ s) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404)
    (h0 : s.mem.canRead (reg s 0+reg s 11) 1 = true) :
   Runs a [observe (buffers a).entry 101 s] s (op386b6809 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨101, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op386b6809_eq _ s h0) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 408) :
   Runs a [observe (buffers a).entry 102 s] s (op8b0900e7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨102, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b0900e7_eq _ s) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 412) :
   Runs a [observe (buffers a).entry 103 s] s (opf1100cff s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨103, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf1100cff_eq _ s) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 416) :
   Runs a [observe (buffers a).entry 104 s] s (op540000a0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨104, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540000a0_eq _ s) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 420) :
   Runs a [observe (buffers a).entry 105 s] s (op9100094a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨105, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9100094a_eq _ s) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 424) :
   Runs a [observe (buffers a).entry 106 s] s (opeb06015f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨106, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb06015f_eq _ s) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 428) :
   Runs a [observe (buffers a).entry 107 s] s (op54fffee1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨107, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54fffee1_eq _ s) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 432) :
   Runs a [observe (buffers a).entry 108 s] s (op14000004 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨108, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000004_eq _ s) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 436) :
   Runs a [observe (buffers a).entry 109 s] s (opd2800008 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨109, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800008_eq _ s) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 440) :
   Runs a [observe (buffers a).entry 110 s] s (op14000002 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨110, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 444) :
   Runs a [observe (buffers a).entry 111 s] s (opd28025e8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨111, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd28025e8_eq _ s) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe (buffers a).entry 112 s] s (opaa0603e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨112, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0603e1_eq _ s) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 452) :
   Runs a [observe (buffers a).entry 113 s] s (op17ffffaa s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨113, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op17ffffaa_eq _ s) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 456) :
   Runs a [observe (buffers a).entry 114 s] s (opf100051f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨114, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf100051f_eq _ s) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 460) :
   Runs a [observe (buffers a).entry 115 s] s (op54000041 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨115, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000041_eq _ s) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 464) :
   Runs a [observe (buffers a).entry 116 s] s (opd2802648 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨116, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2802648_eq _ s) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 468)
    (h0 : s.mem.canWrite (reg s 2) 8 = true) :
   Runs a [observe (buffers a).entry 117 s] s (opf9000048 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨117, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9000048_eq _ s h0) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
   Runs a [observe (buffers a).entry 118 s] s (opd2800000 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨118, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 476) :
   Runs a [observe (buffers a).entry 119 s] s (opd65f03c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨119, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnCR.ARM64
