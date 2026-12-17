import Proofs.QuicConnFreeARM64Bytes
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Runs (a : Invocation os) := Path engine os.profile (buffers a) (check a)

structure At (a : Invocation os) (s : State) (off : Nat) : Prop where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  live : s.status = .Running
  frame : Framed a s

theorem start (e : Loaded load a) : At a a.initial 0 := by
  refine ⟨?_, e.live, Framed.start _⟩
  change a.initial.pc = a.caller.actualEntry + 0#64
  rw [e.caller, e.pc, BitVec.add_zero]

theorem site0 (e : Loaded load a) (h : At a s 0)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-128) 8 = true)
    (h2 : s.mem.canWrite (s.sp-128+8) 8 = true) :
    Runs a [observe (buffers a).entry 0 s] s (opa9b87bfd s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨0, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa9b87bfd_eq _ s h0 h1 h2) trivial (.nil _)

theorem site1 (e : Loaded load a) (h : At a s 4) :
    Runs a [observe (buffers a).entry 1 s] s (op910003fd s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨1, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op910003fd_eq _ s) trivial (.nil _)

theorem site2 (e : Loaded load a) (h : At a s 8)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 2 s] s (opa90153f3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨2, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa90153f3_eq _ s h0 h1 h2) trivial (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 12)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 3 s] s (opa9025bf5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨3, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa9025bf5_eq _ s h0 h1 h2) trivial (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 16)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 4 s] s (opa90363f7 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨4, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa90363f7_eq _ s h0 h1 h2) trivial (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 20)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 5 s] s (opa9046bf9 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨5, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa9046bf9_eq _ s h0 h1 h2) trivial (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 24)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 6 s] s (opa90573fb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨6, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa90573fb_eq _ s h0 h1 h2) trivial (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe (buffers a).entry 7 s] s (opaa0003fb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨7, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa0003fb_eq _ s) trivial (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 32)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    Runs a [observe (buffers a).entry 8 s] s (opf9400033 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨8, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9400033_eq _ s h0) trivial (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe (buffers a).entry 9 s] s (op8b130373 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨9, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op8b130373_eq _ s) trivial (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 40)
    (h0 : s.mem.canRead (reg s 19+2032) 8 = true) :
    Runs a [observe (buffers a).entry 10 s] s (opf943fa60 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨10, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf943fa60_eq _ s h0) trivial (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 44)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 11 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨11, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe (buffers a).entry 12 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨12, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe (buffers a).entry 13 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨13, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe (buffers a).entry 14 s] s (op97ffda2e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨14, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda2e_eq _ s) trivial (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 60)
    (h0 : s.mem.canRead (reg s 19+2192) 8 = true) :
    Runs a [observe (buffers a).entry 15 s] s (opf9444a76 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨15, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9444a76_eq _ s h0) trivial (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe (buffers a).entry 16 s] s (opb40001f6 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨16, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opb40001f6_eq _ s) trivial (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 68)
    (h0 : s.mem.canRead (reg s 19+2200) 8 = true) :
    Runs a [observe (buffers a).entry 17 s] s (opf9444e69 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨17, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9444e69_eq _ s h0) trivial (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe (buffers a).entry 18 s] s (op8b16036a s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨18, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op8b16036a_eq _ s) trivial (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe (buffers a).entry 19 s] s (op8b091d4a s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨19, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op8b091d4a_eq _ s) trivial (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80)
    (h0 : s.mem.canRead (reg s 10+0) 8 = true) :
    Runs a [observe (buffers a).entry 20 s] s (opf9400140 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨20, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9400140_eq _ s h0) trivial (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
    Runs a [observe (buffers a).entry 21 s] s (opb40000a0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨21, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opb40000a0_eq _ s) trivial (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 22 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨22, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 92) :
    Runs a [observe (buffers a).entry 23 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨23, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe (buffers a).entry 24 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨24, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe (buffers a).entry 25 s] s (op97ffda23 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨25, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda23_eq _ s) trivial (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe (buffers a).entry 26 s] s (opaa1603e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨26, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1603e0_eq _ s) trivial (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 27 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨27, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe (buffers a).entry 28 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨28, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe (buffers a).entry 29 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨29, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe (buffers a).entry 30 s] s (op97ffda1e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨30, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda1e_eq _ s) trivial (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124)
    (h0 : s.mem.canRead (reg s 19+328) 8 = true) :
    Runs a [observe (buffers a).entry 31 s] s (opf940a660 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨31, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf940a660_eq _ s h0) trivial (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 32 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨32, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe (buffers a).entry 33 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨33, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe (buffers a).entry 34 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨34, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe (buffers a).entry 35 s] s (op97ffda19 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨35, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda19_eq _ s) trivial (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe (buffers a).entry 36 s] s (op91056274 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨36, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op91056274_eq _ s) trivial (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
    Runs a [observe (buffers a).entry 37 s] s (opd2800075 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨37, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opd2800075_eq _ s) trivial (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 152)
    (h0 : s.mem.canRead (reg s 20+368) 8 = true) :
    Runs a [observe (buffers a).entry 38 s] s (opf940ba80 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨38, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf940ba80_eq _ s h0) trivial (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 156)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 39 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨39, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe (buffers a).entry 40 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨40, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe (buffers a).entry 41 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨41, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe (buffers a).entry 42 s] s (op97ffda12 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨42, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda12_eq _ s) trivial (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172)
    (h0 : s.mem.canRead (reg s 20+392) 8 = true) :
    Runs a [observe (buffers a).entry 43 s] s (opf940c680 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨43, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf940c680_eq _ s h0) trivial (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 176)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    Runs a [observe (buffers a).entry 44 s] s (opf9003be0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨44, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9003be0_eq _ s h0 h1) trivial (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe (buffers a).entry 45 s] s (op9101c3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨45, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101c3e1_eq _ s) trivial (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe (buffers a).entry 46 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨46, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe (buffers a).entry 47 s] s (op97ffda0d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨47, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffda0d_eq _ s) trivial (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 192)
    (h0 : s.mem.canWrite (reg s 20+368) 8 = true) :
    Runs a [observe (buffers a).entry 48 s] s (opf900ba9f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨48, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf900ba9f_eq _ s h0) trivial (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 196)
    (h0 : s.mem.canWrite (reg s 20+392) 8 = true) :
    Runs a [observe (buffers a).entry 49 s] s (opf900c69f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨49, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf900c69f_eq _ s h0) trivial (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe (buffers a).entry 50 s] s (op9107c294 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨50, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9107c294_eq _ s) trivial (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe (buffers a).entry 51 s] s (opf10006b5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨51, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf10006b5_eq _ s) trivial (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe (buffers a).entry 52 s] s (op54fffe41 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨52, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op54fffe41_eq _ s) trivial (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 212)
    (h0 : s.mem.canRead (reg s 19+2184) 8 = true) :
    Runs a [observe (buffers a).entry 53 s] s (opf9444674 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨53, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9444674_eq _ s h0) trivial (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe (buffers a).entry 54 s] s (opb100069f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨54, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opb100069f_eq _ s) trivial (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 220) :
    Runs a [observe (buffers a).entry 55 s] s (op540001a0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨55, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op540001a0_eq _ s) trivial (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 224)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    Runs a [observe (buffers a).entry 56 s] s (opf90033f4 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨56, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf90033f4_eq _ s h0 h1) trivial (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 228) :
    Runs a [observe (buffers a).entry 57 s] s (op910e8360 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨57, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op910e8360_eq _ s) trivial (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe (buffers a).entry 58 s] s (op910183e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨58, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op910183e1_eq _ s) trivial (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe (buffers a).entry 59 s] s (op9101a3e2 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨59, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101a3e2_eq _ s) trivial (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe (buffers a).entry 60 s] s (op97ffdb70 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨60, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op97ffdb70_eq _ s) trivial (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 244)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    Runs a [observe (buffers a).entry 61 s] s (opf94037e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨61, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf94037e0_eq _ s h0 h1) trivial (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe (buffers a).entry 62 s] s (op8b000360 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨62, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op8b000360_eq _ s) trivial (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252)
    (h0 : s.mem.canRead (reg s 0+24) 8 = true) :
    Runs a [observe (buffers a).entry 63 s] s (opf9400c14 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨63, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9400c14_eq _ s h0) trivial (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe (buffers a).entry 64 s] s (op9101a3e1 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨64, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op9101a3e1_eq _ s) trivial (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 260) :
    Runs a [observe (buffers a).entry 65 s] s (opaa1b03e0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨65, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opaa1b03e0_eq _ s) trivial (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe (buffers a).entry 66 s] s (op94000716 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨66, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op94000716_eq _ s) trivial (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 268) :
    Runs a [observe (buffers a).entry 67 s] s (op17fffff3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨67, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (op17fffff3_eq _ s) trivial (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272)
    (h0 : s.mem.canWrite (reg s 19+2032) 8 = true) :
    Runs a [observe (buffers a).entry 68 s] s (opf903fa7f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨68, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf903fa7f_eq _ s h0) trivial (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 276)
    (h0 : s.mem.canWrite (reg s 19+2192) 8 = true) :
    Runs a [observe (buffers a).entry 69 s] s (opf9044a7f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨69, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf9044a7f_eq _ s h0) trivial (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 280)
    (h0 : s.mem.canWrite (reg s 19+328) 8 = true) :
    Runs a [observe (buffers a).entry 70 s] s (opf900a67f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨70, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opf900a67f_eq _ s h0) trivial (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 284)
    (h0 : s.mem.canWrite (reg s 19+4) 4 = true) :
    Runs a [observe (buffers a).entry 71 s] s (opb900067f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨71, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opb900067f_eq _ s h0) trivial (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
    Runs a [observe (buffers a).entry 72 s] s (opd2800000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨72, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opd2800000_eq _ s) trivial (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 292)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    Runs a [observe (buffers a).entry 73 s] s (opa94573fb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨73, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa94573fb_eq _ s h0 h1 h2) trivial (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 296)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    Runs a [observe (buffers a).entry 74 s] s (opa9446bf9 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨74, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa9446bf9_eq _ s h0 h1 h2) trivial (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 300)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    Runs a [observe (buffers a).entry 75 s] s (opa94363f7 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨75, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa94363f7_eq _ s h0 h1 h2) trivial (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 304)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    Runs a [observe (buffers a).entry 76 s] s (opa9425bf5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨76, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa9425bf5_eq _ s h0 h1 h2) trivial (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 308)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [observe (buffers a).entry 77 s] s (opa94153f3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨77, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa94153f3_eq _ s h0 h1 h2) trivial (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 312)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    Runs a [observe (buffers a).entry 78 s] s (opa8c87bfd s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨78, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opa8c87bfd_eq _ s h0 h1 h2) trivial (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 316) :
    Runs a [observe (buffers a).entry 79 s] s (opd65f03c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper ⟨79, by decide⟩ (Framed.image e h.frame)
    h.live h.pc (opd65f03c0_eq _ s) trivial (.nil _)

end Quic.ConnFree.ARM64
