import Proofs.QuicOnStreamWriteARM64Bytes
namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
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
    Runs a [observe (buffers a).entry 5 s] s (opaa0103f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0103f3_eq _ s) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24) :
    Runs a [observe (buffers a).entry 6 s] s (opaa0003f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f7_eq _ s) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe (buffers a).entry 7 s] s (op91004001 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91004001_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe (buffers a).entry 9 s] s (op910103e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e2_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe (buffers a).entry 10 s] s (op97ffd32a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffd32a_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
    Runs a [observe (buffers a).entry 11 s] s (opf94023e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94023e0_eq _ s h0 h1) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (opb40006c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb40006c0_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (op8b000274 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b000274_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56)
    (h0 : s.mem.canRead (reg s 20+48) 8 = true) :
    Runs a [observe (buffers a).entry 14 s] s (opf9401a89 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9401a89_eq _ s h0) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe (buffers a).entry 15 s] s (opd281020a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd281020a_eq _ s) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (opea0a013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opea0a013f_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (op54000621 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op54000621_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72)
    (h0 : s.mem.canRead (reg s 23+24) 8 = true) :
    Runs a [observe (buffers a).entry 18 s] s (opf9400ef8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400ef8_eq _ s h0) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (opb40005f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb40005f8_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80)
    (h0 : s.mem.canRead (reg s 20+96) 8 = true) :
    Runs a [observe (buffers a).entry 20 s] s (opf9403289 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9403289_eq _ s h0) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (op92f8000b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op92f8000b_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (opcb09016b s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb09016b_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (opeb0b031f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0b031f_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (op540004a8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540004a8_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100)
    (h0 : s.mem.canRead (reg s 20+88) 8 = true) :
    Runs a [observe (buffers a).entry 25 s] s (opf9402e8a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9402e8a_eq _ s h0) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opcb0a0129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opcb0a0129_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op8b180129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b180129_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112)
    (h0 : s.mem.canRead (reg s 19+144) 8 = true) :
    Runs a [observe (buffers a).entry 28 s] s (opf9404a6a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9404a6a_eq _ s h0) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (opeb0a013f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opeb0a013f_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (op540003e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540003e8_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe (buffers a).entry 31 s] s (op91004300 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91004300_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    Runs a [observe (buffers a).entry 32 s] s (opf9002be0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002be0_eq _ s h0 h1) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (op910143e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910143e1_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (op910163e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910163e2_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op97ffd1d4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffd1d4_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+88) 8 = true) :
    Runs a [observe (buffers a).entry 37 s] s (opf9402fe0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9402fe0_eq _ s h0 h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe (buffers a).entry 38 s] s (opb40002e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb40002e0_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe (buffers a).entry 39 s] s (opaa0003f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f5_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe (buffers a).entry 40 s] s (op8b150276 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b150276_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164)
    (h0 : s.mem.canWrite (reg s 22+0) 8 = true) :
    Runs a [observe (buffers a).entry 41 s] s (opf90002df s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90002df_eq _ s h0) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168)
    (h0 : s.mem.canWrite (reg s 22+8) 8 = true) :
    Runs a [observe (buffers a).entry 42 s] s (opf90006d8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90006d8_eq _ s h0) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe (buffers a).entry 43 s] s (op910042c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910042c0_eq _ s) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe (buffers a).entry 44 s] s (op910082e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910082e1_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    Runs a [observe (buffers a).entry 45 s] s (opf9002bf8 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002bf8_eq _ s h0 h1) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (op910143e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910143e2_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (op97ffd199 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffd199_eq _ s) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192)
    (h0 : s.mem.canRead (reg s 20+80) 8 = true) :
    Runs a [observe (buffers a).entry 48 s] s (opf9402a89 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9402a89_eq _ s h0) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe (buffers a).entry 49 s] s (opb4000089 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000089_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe (buffers a).entry 50 s] s (op8b090269 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b090269_eq _ s) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204)
    (h0 : s.mem.canWrite (reg s 9+0) 8 = true) :
    Runs a [observe (buffers a).entry 51 s] s (opf9000135 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000135_eq _ s h0) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (op14000004 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000004_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212)
    (h0 : s.mem.canWrite (reg s 20+72) 8 = true) :
    Runs a [observe (buffers a).entry 53 s] s (opf9002695 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002695_eq _ s h0) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216)
    (h0 : s.mem.canRead (reg s 20+96) 8 = true) :
    Runs a [observe (buffers a).entry 54 s] s (opf9403289 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9403289_eq _ s h0) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220)
    (h0 : s.mem.canWrite (reg s 20+88) 8 = true) :
    Runs a [observe (buffers a).entry 55 s] s (opf9002e89 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002e89_eq _ s h0) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224)
    (h0 : s.mem.canWrite (reg s 20+80) 8 = true) :
    Runs a [observe (buffers a).entry 56 s] s (opf9002a95 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002a95_eq _ s h0) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228)
    (h0 : s.mem.canRead (reg s 20+96) 8 = true) :
    Runs a [observe (buffers a).entry 57 s] s (opf9403289 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9403289_eq _ s h0) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (op8b180129 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b180129_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : s.mem.canWrite (reg s 20+96) 8 = true) :
    Runs a [observe (buffers a).entry 59 s] s (opf9003289 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9003289_eq _ s h0) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe (buffers a).entry 60 s] s (op14000006 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op14000006_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe (buffers a).entry 61 s] s (opaa1303e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe (buffers a).entry 62 s] s (op910103e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e1_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
    Runs a [observe (buffers a).entry 63 s] s (op910123e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910123e2_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256)
    (h0 : s.mem.canWrite (reg s 2+0) 8 = true) :
    Runs a [observe (buffers a).entry 64 s] s (opf900005f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf900005f_eq _ s h0) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
    Runs a [observe (buffers a).entry 65 s] s (op9400003f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9400003f_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe (buffers a).entry 66 s] s (opd2800000 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800000_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 67 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 68 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 69 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 70 s] s (opa8c67bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c67bfd_eq _ s h0 h1 h2) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
    Runs a [observe (buffers a).entry 71 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnStreamWrite.ARM64
