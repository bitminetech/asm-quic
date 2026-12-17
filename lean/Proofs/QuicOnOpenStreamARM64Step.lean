import Proofs.QuicOnOpenStreamARM64Bytes
namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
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
    (h1 : s.mem.canWrite (s.sp-144) 8 = true)
    (h2 : s.mem.canWrite (s.sp-144+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9b77bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨0, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9b77bfd_eq _ s h0 h1 h2) (.nil _)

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
    Runs a [observe (buffers a).entry 5 s] s (opaa0003f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0003f7_eq _ s) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24) :
    Runs a [observe (buffers a).entry 6 s] s (opaa0103f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0103f4_eq _ s) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe (buffers a).entry 7 s] s (opaa0203f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa0203f5_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe (buffers a).entry 8 s] s (op91004001 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op91004001_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe (buffers a).entry 9 s] s (opaa1403e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1403e0_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe (buffers a).entry 10 s] s (op910103e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e2_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe (buffers a).entry 11 s] s (op97ffd34d s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffd34d_eq _ s) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
    Runs a [observe (buffers a).entry 12 s] s (opf94023e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94023e0_eq _ s h0 h1) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (opb4000220 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb4000220_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (op8b000293 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b000293_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60)
    (h0 : s.mem.canRead (reg s 19+8) 8 = true) :
    Runs a [observe (buffers a).entry 15 s] s (opf9400669 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400669_eq _ s h0) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (opf100093f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf100093f_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe (buffers a).entry 17 s] s (op540001a1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op540001a1_eq _ s) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (op92800009 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op92800009_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76)
    (h0 : s.mem.canRead (reg s 23+24) 8 = true) :
    Runs a [observe (buffers a).entry 19 s] s (opf9400eea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400eea_eq _ s h0) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+72) 8 = true) :
    Runs a [observe (buffers a).entry 20 s] s (opf90027e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf90027e9_eq _ s h0 h1) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    Runs a [observe (buffers a).entry 21 s] s (opf9002bea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9002bea_eq _ s h0 h1) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe (buffers a).entry 22 s] s (opaa1403e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1403e0_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (op910103e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e1_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (op97ffff28 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffff28_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (opb50000a0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb50000a0_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opaa1403e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1403e0_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe (buffers a).entry 27 s] s (op910103e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910103e1_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (op97ffffc4 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffffc4_eq _ s) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (op1400000f s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op1400000f_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (opd28000c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd28000c0_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe (buffers a).entry 31 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op9101c3e1_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe (buffers a).entry 32 s] s (opd2800509 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd2800509_eq _ s) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132)
    (h0 : s.mem.canWrite (reg s 1) 8 = true)
    (h1 : s.mem.canWrite (reg s 1+8) 8 = true) :
    Runs a [observe (buffers a).entry 33 s] s (opa9002420 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9002420_eq _ s h0 h1) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (opaa1503e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opaa1503e0_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (op910203e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op910203e2_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op97ffd2f0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op97ffd2f0_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (opb50000e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opb50000e0_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+128) 8 = true) :
    Runs a [observe (buffers a).entry 38 s] s (opf94043e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf94043e9_eq _ s h0 h1) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe (buffers a).entry 39 s] s (op8b0902a9 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (op8b0902a9_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160)
    (h0 : s.mem.canRead (reg s 23+16) 8 = true) :
    Runs a [observe (buffers a).entry 40 s] s (opf9400aea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400aea_eq _ s h0) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164)
    (h0 : s.mem.canWrite (reg s 9+24) 8 = true) :
    Runs a [observe (buffers a).entry 41 s] s (opf9000d2a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9000d2a_eq _ s h0) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168)
    (h0 : s.mem.canRead (reg s 23+24) 8 = true) :
    Runs a [observe (buffers a).entry 42 s] s (opf9400eea s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf9400eea_eq _ s h0) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172)
    (h0 : s.mem.canWrite (reg s 9+32) 8 = true) :
    Runs a [observe (buffers a).entry 43 s] s (opf900112a s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opf900112a_eq _ s h0) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 44 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 45 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 46 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 47 s] s (opa8c97bfd s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opa8c97bfd_eq _ s h0 h1 h2) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe (buffers a).entry 48 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
    h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnOpenStream.ARM64
