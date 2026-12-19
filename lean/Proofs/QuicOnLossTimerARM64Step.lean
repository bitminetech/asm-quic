import Proofs.QuicOnLossTimerARM64Scalar
import Proofs.QuicOnLossTimerARM64Bytes
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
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

theorem site5 (e : Loaded load a) (h : At a s 20) :
   Runs a [observe (buffers a).entry 5 s] s (opaa0003f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨5, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0003f8_eq _ s) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
   Runs a [observe (buffers a).entry 6 s] s (opf9400033 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨6, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9400033_eq _ s h0) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
   Runs a [observe (buffers a).entry 7 s] s (op8b130313 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨7, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b130313_eq _ s) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32) :
   Runs a [observe (buffers a).entry 8 s] s (op92800015 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨8, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92800015_eq _ s) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
   Runs a [observe (buffers a).entry 9 s] s (opd2800014 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨9, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800014_eq _ s) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40) :
   Runs a [observe (buffers a).entry 10 s] s (opaa1403e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨10, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1403e1_eq _ s) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
   Runs a [observe (buffers a).entry 11 s] s (opf9003be1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨11, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9003be1_eq _ s h0 h1) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
   Runs a [observe (buffers a).entry 12 s] s (op9101c3e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨12, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101c3e0_eq _ s) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
   Runs a [observe (buffers a).entry 13 s] s (op9101e3e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨13, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101e3e1_eq _ s) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
   Runs a [observe (buffers a).entry 14 s] s (op97fff9f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨14, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fff9f6_eq _ s) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true) :
   Runs a [observe (buffers a).entry 15 s] s (opf9403fe0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨15, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403fe0_eq _ s h0 h1) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
   Runs a [observe (buffers a).entry 16 s] s (op8b000260 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨16, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b000260_eq _ s) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68)
    (h0 : s.mem.canRead (reg s 0+56) 8 = true) :
   Runs a [observe (buffers a).entry 17 s] s (opf9401c09 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨17, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9401c09_eq _ s h0) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
   Runs a [observe (buffers a).entry 18 s] s (opeb15013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨18, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb15013f_eq _ s) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
   Runs a [observe (buffers a).entry 19 s] s (op54000062 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨19, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000062_eq _ s) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
   Runs a [observe (buffers a).entry 20 s] s (opaa0903f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨20, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0903f5_eq _ s) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe (buffers a).entry 21 s] s (opaa1403f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨21, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1403f6_eq _ s) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
   Runs a [observe (buffers a).entry 22 s] s (op91000694 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨22, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000694_eq _ s) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
   Runs a [observe (buffers a).entry 23 s] s (opf1000e9f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨23, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf1000e9f_eq _ s) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
   Runs a [observe (buffers a).entry 24 s] s (op54fffe43 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨24, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54fffe43_eq _ s) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
   Runs a [observe (buffers a).entry 25 s] s (opb10006bf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨25, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb10006bf_eq _ s) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
   Runs a [observe (buffers a).entry 26 s] s (op540001c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨26, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540001c0_eq _ s) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe (buffers a).entry 27 s] s (opcb180269 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨27, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opcb180269_eq _ s) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
   Runs a [observe (buffers a).entry 28 s] s (opa9065be9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨28, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9065be9_eq _ s h0 h1 h2) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
   Runs a [observe (buffers a).entry 29 s] s (opaa1803e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨29, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1803e0_eq _ s) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
   Runs a [observe (buffers a).entry 30 s] s (op910183e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨30, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
   Runs a [observe (buffers a).entry 31 s] s (op97fffe99 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨31, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fffe99_eq _ s) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
   Runs a [observe (buffers a).entry 32 s] s (op91226260 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨32, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91226260_eq _ s) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132)
    (h0 : s.mem.canRead (reg s 19+2192) 8 = true) :
   Runs a [observe (buffers a).entry 33 s] s (opf9444a61 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨33, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9444a61_eq _ s h0) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
   Runs a [observe (buffers a).entry 34 s] s (op8b010301 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨34, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b010301_eq _ s) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
   Runs a [observe (buffers a).entry 35 s] s (op97fffc8d s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨35, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fffc8d_eq _ s) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
   Runs a [observe (buffers a).entry 36 s] s (opaa1303e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨36, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
   Runs a [observe (buffers a).entry 37 s] s (op91034301 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨37, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91034301_eq _ s) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152) :
   Runs a [observe (buffers a).entry 38 s] s (op97ffff66 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨38, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97ffff66_eq _ s) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156) :
   Runs a [observe (buffers a).entry 39 s] s (op14000055 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨39, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000055_eq _ s) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
   Runs a [observe (buffers a).entry 40 s] s (op92800016 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨40, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92800016_eq _ s) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
   Runs a [observe (buffers a).entry 41 s] s (opd2800014 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨41, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800014_eq _ s) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
   Runs a [observe (buffers a).entry 42 s] s (opaa1403e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨42, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1403e1_eq _ s) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
   Runs a [observe (buffers a).entry 43 s] s (opf9003be1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨43, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9003be1_eq _ s h0 h1) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176) :
   Runs a [observe (buffers a).entry 44 s] s (op9101c3e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨44, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101c3e0_eq _ s) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
   Runs a [observe (buffers a).entry 45 s] s (op9101e3e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨45, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101e3e1_eq _ s) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
   Runs a [observe (buffers a).entry 46 s] s (op97fff9d6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨46, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fff9d6_eq _ s) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true) :
   Runs a [observe (buffers a).entry 47 s] s (opf9403fe0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨47, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403fe0_eq _ s h0 h1) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192) :
   Runs a [observe (buffers a).entry 48 s] s (op8b000260 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨48, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b000260_eq _ s) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe (buffers a).entry 49 s] s (opaa0003f7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨49, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0003f7_eq _ s) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200)
    (h0 : s.mem.canRead (reg s 23+488) 8 = true) :
   Runs a [observe (buffers a).entry 50 s] s (opf940f6e9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨50, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf940f6e9_eq _ s h0) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
   Runs a [observe (buffers a).entry 51 s] s (opb4000349 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨51, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb4000349_eq _ s) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
   Runs a [observe (buffers a).entry 52 s] s (opf1000a9f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨52, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf1000a9f_eq _ s) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212) :
   Runs a [observe (buffers a).entry 53 s] s (op54000081 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨53, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000081_eq _ s) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216)
    (h0 : s.mem.canRead (reg s 19+72) 8 = true) :
   Runs a [observe (buffers a).entry 54 s] s (opf9402669 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨54, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9402669_eq _ s h0) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
   Runs a [observe (buffers a).entry 55 s] s (opf27d013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨55, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf27d013f_eq _ s) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224) :
   Runs a [observe (buffers a).entry 56 s] s (op540002a0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨56, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540002a0_eq _ s) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
   Runs a [observe (buffers a).entry 57 s] s (opaa1303e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨57, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
   Runs a [observe (buffers a).entry 58 s] s (opaa1403e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨58, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1403e1_eq _ s) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
   Runs a [observe (buffers a).entry 59 s] s (opf90033e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨59, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf90033e1_eq _ s h0 h1) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
   Runs a [observe (buffers a).entry 60 s] s (op910183e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨60, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244) :
   Runs a [observe (buffers a).entry 61 s] s (op9101a3e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨61, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101a3e2_eq _ s) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
   Runs a [observe (buffers a).entry 62 s] s (op97fffa2a s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨62, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fffa2a_eq _ s) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
   Runs a [observe (buffers a).entry 63 s] s (opb5000060 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨63, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb5000060_eq _ s) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
   Runs a [observe (buffers a).entry 64 s] s (opf94037e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨64, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf94037e0_eq _ s h0 h1) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
   Runs a [observe (buffers a).entry 65 s] s (op14000002 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨65, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op14000002_eq _ s) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
   Runs a [observe (buffers a).entry 66 s] s (op92800000 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨66, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92800000_eq _ s) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268)
    (h0 : s.mem.canRead (reg s 23+64) 8 = true) :
   Runs a [observe (buffers a).entry 67 s] s (opf94022e9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨67, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf94022e9_eq _ s h0) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272) :
   Runs a [observe (buffers a).entry 68 s] s (opab000129 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨68, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opab000129_eq _ s) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276) :
   Runs a [observe (buffers a).entry 69 s] s (op54000062 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨69, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000062_eq _ s) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280) :
   Runs a [observe (buffers a).entry 70 s] s (opb100053f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨70, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb100053f_eq _ s) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284) :
   Runs a [observe (buffers a).entry 71 s] s (op54000041 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨71, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000041_eq _ s) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
   Runs a [observe (buffers a).entry 72 s] s (op92800029 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨72, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op92800029_eq _ s) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292) :
   Runs a [observe (buffers a).entry 73 s] s (opeb15013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨73, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opeb15013f_eq _ s) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296) :
   Runs a [observe (buffers a).entry 74 s] s (op54000062 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨74, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000062_eq _ s) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300) :
   Runs a [observe (buffers a).entry 75 s] s (opaa0903f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨75, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0903f5_eq _ s) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304) :
   Runs a [observe (buffers a).entry 76 s] s (opaa1403f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨76, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1403f6_eq _ s) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308) :
   Runs a [observe (buffers a).entry 77 s] s (op91000694 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨77, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91000694_eq _ s) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312) :
   Runs a [observe (buffers a).entry 78 s] s (opf1000e9f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨78, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf1000e9f_eq _ s) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
   Runs a [observe (buffers a).entry 79 s] s (op54fffb63 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨79, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54fffb63_eq _ s) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 320) :
   Runs a [observe (buffers a).entry 80 s] s (opb10006df s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨80, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb10006df_eq _ s) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 324) :
   Runs a [observe (buffers a).entry 81 s] s (op540001e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨81, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op540001e1_eq _ s) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 328) :
   Runs a [observe (buffers a).entry 82 s] s (opd2800016 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨82, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800016_eq _ s) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe (buffers a).entry 83 s] s (opd2800021 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨83, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800021_eq _ s) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 336)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
   Runs a [observe (buffers a).entry 84 s] s (opf9003be1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨84, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9003be1_eq _ s h0 h1) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 340) :
   Runs a [observe (buffers a).entry 85 s] s (op9101c3e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨85, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101c3e0_eq _ s) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe (buffers a).entry 86 s] s (op9101e3e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨86, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101e3e1_eq _ s) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 348) :
   Runs a [observe (buffers a).entry 87 s] s (op97fff9ad s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨87, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fff9ad_eq _ s) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 352)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true) :
   Runs a [observe (buffers a).entry 88 s] s (opf9403fe0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨88, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403fe0_eq _ s h0 h1) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 356) :
   Runs a [observe (buffers a).entry 89 s] s (op8b000260 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨89, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b000260_eq _ s) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360)
    (h0 : s.mem.canRead (reg s 0) 8 = true) :
   Runs a [observe (buffers a).entry 90 s] s (opf9400009 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨90, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9400009_eq _ s h0) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 364) :
   Runs a [observe (buffers a).entry 91 s] s (opf27f013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨91, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf27f013f_eq _ s) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 368) :
   Runs a [observe (buffers a).entry 92 s] s (op54000080 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨92, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000080_eq _ s) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 372) :
   Runs a [observe (buffers a).entry 93 s] s (opf27e013f s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨93, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf27e013f_eq _ s) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 376) :
   Runs a [observe (buffers a).entry 94 s] s (op54000041 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨94, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000041_eq _ s) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 380) :
   Runs a [observe (buffers a).entry 95 s] s (opd2800036 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨95, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd2800036_eq _ s) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 384) :
   Runs a [observe (buffers a).entry 96 s] s (opaa1603e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨96, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1603e1_eq _ s) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 388)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
   Runs a [observe (buffers a).entry 97 s] s (opf9003be1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨97, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9003be1_eq _ s h0 h1) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 392) :
   Runs a [observe (buffers a).entry 98 s] s (op9101c3e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨98, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101c3e0_eq _ s) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 396) :
   Runs a [observe (buffers a).entry 99 s] s (op9101e3e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨99, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101e3e1_eq _ s) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe (buffers a).entry 100 s] s (op97fff9a0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨100, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97fff9a0_eq _ s) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true) :
   Runs a [observe (buffers a).entry 101 s] s (opf9403fe0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨101, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403fe0_eq _ s h0 h1) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 408) :
   Runs a [observe (buffers a).entry 102 s] s (op8b000260 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨102, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op8b000260_eq _ s) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 412) :
   Runs a [observe (buffers a).entry 103 s] s (opaa0003f7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨103, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa0003f7_eq _ s) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 416)
    (h0 : s.mem.canRead (reg s 23) 8 = true) :
   Runs a [observe (buffers a).entry 104 s] s (opf94002e9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨104, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf94002e9_eq _ s h0) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 420) :
   Runs a [observe (buffers a).entry 105 s] s (opb27d0129 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨105, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb27d0129_eq _ s) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 424)
    (h0 : s.mem.canWrite (reg s 23) 8 = true) :
   Runs a [observe (buffers a).entry 106 s] s (opf90002e9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨106, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf90002e9_eq _ s h0) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 428) :
   Runs a [observe (buffers a).entry 107 s] s (opf1000adf s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨107, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf1000adf_eq _ s) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 432) :
   Runs a [observe (buffers a).entry 108 s] s (op54000120 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨108, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000120_eq _ s) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 436) :
   Runs a [observe (buffers a).entry 109 s] s (opcb180269 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨109, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opcb180269_eq _ s) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 440)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
   Runs a [observe (buffers a).entry 110 s] s (opa9065be9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨110, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9065be9_eq _ s h0 h1 h2) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 444) :
   Runs a [observe (buffers a).entry 111 s] s (opaa1803e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨111, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1803e0_eq _ s) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe (buffers a).entry 112 s] s (op910183e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨112, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op910183e1_eq _ s) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 452) :
   Runs a [observe (buffers a).entry 113 s] s (op9101c3e2 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨113, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op9101c3e2_eq _ s) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 456) :
   Runs a [observe (buffers a).entry 114 s] s (op94000012 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨114, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op94000012_eq _ s) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 460)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+112) 8 = true) :
   Runs a [observe (buffers a).entry 115 s] s (opf9403be9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨115, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9403be9_eq _ s h0 h1) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 464)
    (h0 : s.mem.canWrite (reg s 23+384) 8 = true) :
   Runs a [observe (buffers a).entry 116 s] s (opf900c2e9 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨116, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf900c2e9_eq _ s h0) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 468)
    (h0 : s.mem.canRead (reg s 19+2296) 8 = true) :
   Runs a [observe (buffers a).entry 117 s] s (opf9447e69 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨117, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9447e69_eq _ s h0) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
   Runs a [observe (buffers a).entry 118 s] s (opb1000529 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨118, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opb1000529_eq _ s) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 476) :
   Runs a [observe (buffers a).entry 119 s] s (op54000042 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨119, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op54000042_eq _ s) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 480)
    (h0 : s.mem.canWrite (reg s 19+2296) 8 = true) :
   Runs a [observe (buffers a).entry 120 s] s (opf9047e69 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨120, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opf9047e69_eq _ s h0) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 484) :
   Runs a [observe (buffers a).entry 121 s] s (opaa1303e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨121, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opaa1303e0_eq _ s) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 488) :
   Runs a [observe (buffers a).entry 122 s] s (op91034301 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨122, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op91034301_eq _ s) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 492) :
   Runs a [observe (buffers a).entry 123 s] s (op97ffff11 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨123, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (op97ffff11_eq _ s) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 496)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
   Runs a [observe (buffers a).entry 124 s] s (opa94363f7 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨124, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94363f7_eq _ s h0 h1 h2) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 500)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
   Runs a [observe (buffers a).entry 125 s] s (opa9425bf5 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨125, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 504)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
   Runs a [observe (buffers a).entry 126 s] s (opa94153f3 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨126, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa94153f3_eq _ s h0 h1 h2) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 508)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
   Runs a [observe (buffers a).entry 127 s] s (opa8c87bfd s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨127, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opa8c87bfd_eq _ s h0 h1 h2) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 512) :
   Runs a [observe (buffers a).entry 128 s] s (opd65f03c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) ⟨128, by decide⟩ (Framed.text e h.frame).wrapper
   h.live h.pc (opd65f03c0_eq _ s) (.nil _)

end Quic.OnLossTimer.ARM64
