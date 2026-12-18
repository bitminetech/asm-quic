import Proofs.QuicSegmentAddX86Scalar
import Proofs.QuicSegmentAddX86Bytes
namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

abbrev Runs (a : Invocation os) := Path engine os.profile (buffers a)

structure At (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  live : s.ms = none
  frame : Framed a s

theorem start (e : Loaded load a) : At a a.initial 0 := by
  refine ⟨?_, e.live, Framed.start _⟩
  change a.initial.rip = a.b.entry + 0#64
  rw [e.pc, BitVec.add_zero]

theorem site0 (e : Loaded load a) (h : At a s 0) :
    Runs a [observe s ⟨.push .q (.reg .rbx), 1⟩] s (op53 s) :=
  wrapperAt e.geometry (size os (buffers a)) 0
    ⟨.push .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op53_eq s h.live) (.nil _)

theorem site1 (e : Loaded load a) (h : At a s 1) :
    Runs a [observe s ⟨.push .q (.reg .rbp), 1⟩] s (op55 s) :=
  wrapperAt e.geometry (size os (buffers a)) 1
    ⟨.push .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op55_eq s h.live) (.nil _)

theorem site2 (e : Loaded load a) (h : At a s 2) :
    Runs a [observe s ⟨.push .q (.reg .r12), 2⟩] s (op4154 s) :=
  wrapperAt e.geometry (size os (buffers a)) 2
    ⟨.push .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4154_eq s h.live) (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 4) :
    Runs a [observe s ⟨.push .q (.reg .r13), 2⟩] s (op4155 s) :=
  wrapperAt e.geometry (size os (buffers a)) 4
    ⟨.push .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4155_eq s h.live) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 6) :
    Runs a [observe s ⟨.push .q (.reg .r14), 2⟩] s (op4156 s) :=
  wrapperAt e.geometry (size os (buffers a)) 6
    ⟨.push .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4156_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 8) :
    Runs a [observe s ⟨.push .q (.reg .r15), 2⟩] s (op4157 s) :=
  wrapperAt e.geometry (size os (buffers a)) 8
    ⟨.push .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4157_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 10) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩] s (op4883ec38 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ec38_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 14) :
    Runs a [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (op4989ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 14
    ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989ff_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩] s (op4889cb s) :=
  wrapperAt e.geometry (size os (buffers a)) 17
    ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889cb_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩] s (op488b2e s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b2e_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op4c8b6608 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6608_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 27) :
    Runs a [observe s ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 16}), 4⟩] s (op4c8b7610 s) :=
  wrapperAt e.geometry (size os (buffers a)) 27
    ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b7610_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 31) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩] s (op4c8b6e18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 31
    ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6e18_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 35) :
    Runs a [observe s ⟨.bin .add .q (.reg .r13) (.reg .rdx), 3⟩] s (op4901d5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 35
    ⟨.bin .add .q (.reg .r13) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901d5_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 38) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩] s (op4c01fd s) :=
  wrapperAt e.geometry (size os (buffers a)) 38
    ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01fd_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 41) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 304), 7⟩] s (op4881c530010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 41
    ⟨.bin .add .q (.reg .rbp) (.imm 304), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4881c530010000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩] s (op4d39f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 48
    ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39f4_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 51) :
    Runs a [observe s ⟨.jcc .ae 197, 6⟩] s (op0f83c5000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 51
    ⟨.jcc .ae 197, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f83c5000000_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 57) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}), 4⟩] s (op488b4d00 s) :=
  wrapperAt e.geometry (size os (buffers a)) 57
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4d00_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 61) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩] s (op48894c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 61
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894c2410_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 66) :
    Runs a [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩] s (op4885c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 66
    ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c9_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 69) :
    Runs a [observe s ⟨.jcc .e 51, 2⟩] s (op7433 s) :=
  wrapperAt e.geometry (size os (buffers a)) 69
    ⟨.jcc .e 51, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7433_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 71) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r15, index := some .rcx}, 4⟩] s (op498d040f s) :=
  wrapperAt e.geometry (size os (buffers a)) 71
    ⟨.lea .q .rax {base := some .r15, index := some .rcx}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d040f_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 75) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩] s (op488b5008 s) :=
  wrapperAt e.geometry (size os (buffers a)) 75
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5008_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 79) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 16}), 4⟩] s (op4c8b4010 s) :=
  wrapperAt e.geometry (size os (buffers a)) 79
    ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4010_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 83) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩] s (op4901d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 83
    ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901d0_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r8), 3⟩] s (op4d39c4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 86
    ⟨.bin .cmp .q (.reg .r12) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39c4_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 89) :
    Runs a [observe s ⟨.jcc .ae 26, 2⟩] s (op731a s) :=
  wrapperAt e.geometry (size os (buffers a)) 89
    ⟨.jcc .ae 26, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op731a_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 91) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩] s (op4939d4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 91
    ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4939d4_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 94) :
    Runs a [observe s ⟨.jcc .b 29, 2⟩] s (op721d s) :=
  wrapperAt e.geometry (size os (buffers a)) 94
    ⟨.jcc .b 29, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op721d_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .r14), 3⟩] s (op4d39f0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 96
    ⟨.bin .cmp .q (.reg .r8) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39f0_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 99) :
    Runs a [observe s ⟨.jcc .ae 149, 6⟩] s (op0f8395000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 99
    ⟨.jcc .ae 149, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8395000000_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 105) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩] s (op4c89c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 105
    ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c1_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩] s (op4c29e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 108
    ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29e1_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 111) :
    Runs a [observe s ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩] s (op4901cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 111
    ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901cd_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 114) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩] s (op4d89c4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 114
    ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d89c4_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 117) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (op4889c5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 117
    ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889c5_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 120)
    (h1 : canonical (s.rip+2+(-74)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-74)), 2⟩] s (opebb6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 120
    ⟨.jmp (.rel (-74)), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opebb6_eq s h.live h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 122) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩] s (op4c89f2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 122
    ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89f2_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 125) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r14), 3⟩] s (op4c39f2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 125
    ⟨.bin .cmp .q (.reg .rdx) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39f2_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.cmov .a .q .rdx (.reg .r14), 4⟩] s (op490f47d6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.cmov .a .q .rdx (.reg .r14), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op490f47d6_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩] s (op4889542418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 132
    ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889542418_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 137) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩] s (op4c29e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 137
    ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29e2_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rdx, disp := 24}, 4⟩] s (op488d7a18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 140
    ⟨.lea .q .rdi {base := some .rdx, disp := 24}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7a18_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩] s (op48897c2420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48897c2420_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 152
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 157) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 157
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 162)
    (h1 : canonical (s.rip+5+(-50359)) = true) :
    Runs a [observe s ⟨.call (.rel (-50359)), 5⟩] s (ope8493bffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 162
    ⟨.call (.rel (-50359)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8493bffff_eq s h.live h1) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 167) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 167
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 172
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 175) :
    Runs a [observe s ⟨.jcc .e 70, 2⟩] s (op7446 s) :=
  wrapperAt e.geometry (size os (buffers a)) 175
    ⟨.jcc .e 70, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7446_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 177) :
    Runs a [observe s ⟨.lea .q .rcx {base := some .r15, index := some .rax}, 4⟩] s (op498d0c07 s) :=
  wrapperAt e.geometry (size os (buffers a)) 177
    ⟨.lea .q .rcx {base := some .r15, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d0c07_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 181) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (op488b542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 181
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b542410_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 186) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdx), 3⟩] s (op488911 s) :=
  wrapperAt e.geometry (size os (buffers a)) 186
    ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488911_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 189) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .r12), 4⟩] s (op4c896108 s) :=
  wrapperAt e.geometry (size os (buffers a)) 189
    ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .r12), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896108_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 193) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op488b542418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 193
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b542418_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 198) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩] s (op4c29e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 198
    ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29e2_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 201) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx), 4⟩] s (op48895110 s) :=
  wrapperAt e.geometry (size os (buffers a)) 201
    ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895110_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 205) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp}) (.reg .rax), 4⟩] s (op48894500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 205
    ⟨.mov .q (.mem {base := some .rbp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894500_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 209) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩] s (op4889cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 209
    ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889cd_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩] s (op4883c118 s) :=
  wrapperAt e.geometry (size os (buffers a)) 212
    ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c118_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe s ⟨.movx .zero .q .b .rax (.mem {base := some .r13}), 5⟩] s (op490fb64500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 216
    ⟨.movx .zero .q .b .rax (.mem {base := some .r13}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op490fb64500_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 221) :
    Runs a [observe s ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩] s (op8801 s) :=
  wrapperAt e.geometry (size os (buffers a)) 221
    ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op8801_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 223) :
    Runs a [observe s ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩] s (op4983c501 s) :=
  wrapperAt e.geometry (size os (buffers a)) 223
    ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983c501_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 227) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩] s (op4883c101 s) :=
  wrapperAt e.geometry (size os (buffers a)) 227
    ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c101_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩] s (op4883ea01 s) :=
  wrapperAt e.geometry (size os (buffers a)) 231
    ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ea01_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 235) :
    Runs a [observe s ⟨.jcc .ne (-21), 2⟩] s (op75eb s) :=
  wrapperAt e.geometry (size os (buffers a)) 235
    ⟨.jcc .ne (-21), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op75eb_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 237) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op4c8b642418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 237
    ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b642418_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 242)
    (h1 : canonical (s.rip+5+(-199)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-199)), 5⟩] s (ope939ffffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 242
    ⟨.jmp (.rel (-199)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope939ffffff_eq s h.live h1) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 247) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (opb801000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 247
    ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb801000000_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 252)
    (h1 : canonical (s.rip+2+(2)) = true) :
    Runs a [observe s ⟨.jmp (.rel 2), 2⟩] s (opeb02 s) :=
  wrapperAt e.geometry (size os (buffers a)) 252
    ⟨.jmp (.rel 2), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb02_eq s h.live h1) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 254) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 254
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩] s (op488903 s) :=
  wrapperAt e.geometry (size os (buffers a)) 256
    ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488903_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 259) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 259
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 261) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩] s (op4883c438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 261
    ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c438_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 265) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (size os (buffers a)) 265
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 267) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (size os (buffers a)) 267
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 269) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 269
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 271) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 271
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 273) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 273
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 274) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 274
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 275)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 275
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.SegmentAdd.X86_64
