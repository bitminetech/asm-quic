import Proofs.QuicFrameNewCidX86Scalar
import Proofs.QuicFrameNewCidX86Bytes
namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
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
   Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩] s (op4883ec58 s) :=
 wrapperAt e.geometry (size os (buffers a)) 6
   ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883ec58_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 10) :
   Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4889fb s) :=
 wrapperAt e.geometry (size os (buffers a)) 10
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889fb_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩] s (op4889d5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 13
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d5_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩] s (op4989cc s) :=
 wrapperAt e.geometry (size os (buffers a)) 16
   ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989cc_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 19) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩] s (op488b06 s) :=
 wrapperAt e.geometry (size os (buffers a)) 19
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b06_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 22) :
   Runs a [observe s ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op4c8b5608 s) :=
 wrapperAt e.geometry (size os (buffers a)) 22
   ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b5608_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩] s (op488b7610 s) :=
 wrapperAt e.geometry (size os (buffers a)) 26
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7610_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 30
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 35) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (op4889ef s) :=
 wrapperAt e.geometry (size os (buffers a)) 35
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889ef_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 38) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 38
   ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 43) :
   Runs a [observe s ⟨.mov .d (.reg .r11) (.imm 16), 6⟩] s (op41bb10000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 43
   ⟨.mov .d (.reg .r11) (.imm 16), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op41bb10000000_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 49) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩] s (op4939f2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 49
   ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939f2_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 52) :
   Runs a [observe s ⟨.jcc .ae 625, 6⟩] s (op0f8371020000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 52
   ⟨.jcc .ae 625, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8371020000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 58) :
   Runs a [observe s ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩] s (op420fb60c17 s) :=
 wrapperAt e.geometry (size os (buffers a)) 58
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op420fb60c17_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 63) :
   Runs a [observe s ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩] s (op4189c9 s) :=
 wrapperAt e.geometry (size os (buffers a)) 63
   ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4189c9_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 66) :
   Runs a [observe s ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩] s (opc1e906 s) :=
 wrapperAt e.geometry (size os (buffers a)) 66
   ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc1e906_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 69) :
   Runs a [observe s ⟨.mov .d (.reg .r8) (.imm 1), 6⟩] s (op41b801000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 69
   ⟨.mov .d (.reg .r8) (.imm 1), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op41b801000000_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 75) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r8) .cl, 3⟩] s (op49d3e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 75
   ⟨.shift .shl .q (.reg .r8) .cl, 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49d3e0_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 78) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩] s (op4889f0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 78
   ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f0_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 81) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩] s (op4c29d0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 81
   ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29d0_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩] s (op4c39c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 84
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39c0_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 87) :
   Runs a [observe s ⟨.jcc .b 590, 6⟩] s (op0f824e020000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 87
   ⟨.jcc .b 590, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f824e020000_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 93) :
   Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩] s (op4d01d0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 93
   ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d01d0_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 96) :
   Runs a [observe s ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩] s (op4183e13f s) :=
 wrapperAt e.geometry (size os (buffers a)) 96
   ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4183e13f_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 100) :
   Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 100
   ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 103) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩] s (op4d39c2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 103
   ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39c2_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 106) :
   Runs a [observe s ⟨.jcc .ae 17, 2⟩] s (op7311 s) :=
 wrapperAt e.geometry (size os (buffers a)) 106
   ⟨.jcc .ae 17, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7311_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩] s (op49c1e108 s) :=
 wrapperAt e.geometry (size os (buffers a)) 108
   ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e108_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 112) :
   Runs a [observe s ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩] s (op420fb60c17 s) :=
 wrapperAt e.geometry (size os (buffers a)) 112
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op420fb60c17_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 117) :
   Runs a [observe s ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩] s (op4909c9 s) :=
 wrapperAt e.geometry (size os (buffers a)) 117
   ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4909c9_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 120) :
   Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 120
   ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 123)
    (h1 : canonical (s.rip+2+(-22)) = true) :
   Runs a [observe s ⟨.jmp (.rel (-22)), 2⟩] s (opebea s) :=
 wrapperAt e.geometry (size os (buffers a)) 123
   ⟨.jmp (.rel (-22)), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opebea_eq s h.live h1) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 125) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩] s (op4c890a s) :=
 wrapperAt e.geometry (size os (buffers a)) 125
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c890a_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 128) :
   Runs a [observe s ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩] s (op4883c208 s) :=
 wrapperAt e.geometry (size os (buffers a)) 128
   ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c208_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 132) :
   Runs a [observe s ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩] s (op49d1eb s) :=
 wrapperAt e.geometry (size os (buffers a)) 132
   ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49d1eb_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 135) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 4), 4⟩] s (op4983fb04 s) :=
 wrapperAt e.geometry (size os (buffers a)) 135
   ⟨.bin .cmp .q (.reg .r11) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fb04_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 139) :
   Runs a [observe s ⟨.jcc .ne (-92), 2⟩] s (op75a4 s) :=
 wrapperAt e.geometry (size os (buffers a)) 139
   ⟨.jcc .ne (-92), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op75a4_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 141) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op4c8b6c2428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 141
   ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b6c2428_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 146) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 146
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2420_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 151) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4801fb s) :=
 wrapperAt e.geometry (size os (buffers a)) 151
   ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801fb_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 154) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩] s (op4d39cd s) :=
 wrapperAt e.geometry (size os (buffers a)) 154
   ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39cd_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 157) :
   Runs a [observe s ⟨.jcc .b 520, 6⟩] s (op0f8208020000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 157
   ⟨.jcc .b 520, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8208020000_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 163) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩] s (op4939f2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 163
   ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939f2_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 166) :
   Runs a [observe s ⟨.jcc .ae 511, 6⟩] s (op0f83ff010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 166
   ⟨.jcc .ae 511, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f83ff010000_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 172) :
   Runs a [observe s ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, index := some .r10}), 6⟩] s (op420fb64c1500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 172
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, index := some .r10}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op420fb64c1500_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 178) :
   Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 178
   ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 181) :
   Runs a [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩] s (op4885c9 s) :=
 wrapperAt e.geometry (size os (buffers a)) 181
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4885c9_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 184) :
   Runs a [observe s ⟨.jcc .e 493, 6⟩] s (op0f84ed010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 184
   ⟨.jcc .e 493, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f84ed010000_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 190) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 20), 7⟩] s (op48c7c014000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 190
   ⟨.mov .q (.reg .rax) (.imm 20), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c014000000_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 197) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩] s (op4839c8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 197
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4839c8_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 200) :
   Runs a [observe s ⟨.jcc .b 477, 6⟩] s (op0f82dd010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 200
   ⟨.jcc .b 477, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f82dd010000_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 206) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩] s (op4889f0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 206
   ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f0_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 209) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩] s (op4c29d0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 209
   ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29d0_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 212) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rcx, disp := 16}, 4⟩] s (op488d7110 s) :=
 wrapperAt e.geometry (size os (buffers a)) 212
   ⟨.lea .q .rsi {base := some .rcx, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7110_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 216) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩] s (op4839f0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 216
   ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4839f0_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 219) :
   Runs a [observe s ⟨.jcc .b 458, 6⟩] s (op0f82ca010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 219
   ⟨.jcc .b 458, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f82ca010000_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 225) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r10), 3⟩] s (op4c01d6 s) :=
 wrapperAt e.geometry (size os (buffers a)) 225
   ⟨.bin .add .q (.reg .rsi) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01d6_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 228) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .r10), 3⟩] s (op4c01d5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 228
   ⟨.bin .add .q (.reg .rbp) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01d5_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 231) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 104}), 4⟩] s (op488b4368 s) :=
 wrapperAt e.geometry (size os (buffers a)) 231
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 104}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b4368_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 235) :
   Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 235
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 238) :
   Runs a [observe s ⟨.jcc .e 405, 6⟩] s (op0f8495010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 238
   ⟨.jcc .e 405, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8495010000_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 244) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 224}), 7⟩] s (op488b93e0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 244
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 224}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b93e0000000_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 251) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 216}), 7⟩] s (op488b83d8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 251
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 216}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83d8000000_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 258) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩] s (op4939c1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 258
   ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939c1_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 261) :
   Runs a [observe s ⟨.jcc .ae 3, 2⟩] s (op7303 s) :=
 wrapperAt e.geometry (size os (buffers a)) 261
   ⟨.jcc .ae 3, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7303_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 263) :
   Runs a [observe s ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩] s (op4989c1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 263
   ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989c1_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 266) :
   Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rbx, disp := 136}), 7⟩] s (op4c8b8388000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 266
   ⟨.mov .q (.reg .r8) (.mem {base := some .rbx, disp := 136}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b8388000000_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 273) :
   Runs a [observe s ⟨.mov .q (.reg .r11) (.mem {base := some .rbx, disp := 192}), 7⟩] s (op4c8b9bc0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 273
   ⟨.mov .q (.reg .r11) (.mem {base := some .rbx, disp := 192}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b9bc0000000_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 280) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩] s (op4d39cd s) :=
 wrapperAt e.geometry (size os (buffers a)) 280
   ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39cd_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 283) :
   Runs a [observe s ⟨.jcc .ae 23, 2⟩] s (op7317 s) :=
 wrapperAt e.geometry (size os (buffers a)) 283
   ⟨.jcc .ae 23, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7317_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 285) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩] s (op4883faff s) :=
 wrapperAt e.geometry (size os (buffers a)) 285
   ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883faff_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 289) :
   Runs a [observe s ⟨.jcc .e 9, 2⟩] s (op7409 s) :=
 wrapperAt e.geometry (size os (buffers a)) 289
   ⟨.jcc .e 9, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7409_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 291) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩] s (op4c39ea s) :=
 wrapperAt e.geometry (size os (buffers a)) 291
   ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39ea_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 294) :
   Runs a [observe s ⟨.jcc .ne 358, 6⟩] s (op0f8566010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 294
   ⟨.jcc .ne 358, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8566010000_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 300) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩] s (op4c89ea s) :=
 wrapperAt e.geometry (size os (buffers a)) 300
   ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89ea_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 303)
    (h1 : canonical (s.rip+5+(318)) = true) :
   Runs a [observe s ⟨.jmp (.rel 318), 5⟩] s (ope93e010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 303
   ⟨.jmp (.rel 318), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope93e010000_eq s h.live h1) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 308) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩] s (op4d39c8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 308
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39c8_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 311) :
   Runs a [observe s ⟨.jcc .ae 138, 6⟩] s (op0f838a000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 311
   ⟨.jcc .ae 138, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f838a000000_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 317) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩] s (op4d39cb s) :=
 wrapperAt e.geometry (size os (buffers a)) 317
   ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39cb_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 320) :
   Runs a [observe s ⟨.jcc .b 332, 6⟩] s (op0f824c010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 320
   ⟨.jcc .b 332, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f824c010000_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 326) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩] s (op4883faff s) :=
 wrapperAt e.geometry (size os (buffers a)) 326
   ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883faff_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 330) :
   Runs a [observe s ⟨.jcc .e 9, 2⟩] s (op7409 s) :=
 wrapperAt e.geometry (size os (buffers a)) 330
   ⟨.jcc .e 9, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7409_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩] s (op4c39c2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 332
   ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39c2_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 335) :
   Runs a [observe s ⟨.jcc .ne 317, 6⟩] s (op0f853d010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 335
   ⟨.jcc .ne 317, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f853d010000_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 341) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩] s (op4c89c2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 341
   ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89c2_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩] s (op488b4348 s) :=
 wrapperAt e.geometry (size os (buffers a)) 344
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b4348_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 348) :
   Runs a [observe s ⟨.bin .or .q (.reg .rax) (.imm 65536), 6⟩] s (op480d00000100 s) :=
 wrapperAt e.geometry (size os (buffers a)) 348
   ⟨.bin .or .q (.reg .rax) (.imm 65536), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480d00000100_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 354) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩] s (op48894348 s) :=
 wrapperAt e.geometry (size os (buffers a)) 354
   ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894348_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 358) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 104}, 4⟩] s (op488d7b68 s) :=
 wrapperAt e.geometry (size os (buffers a)) 358
   ⟨.lea .q .rdi {base := some .rbx, disp := 104}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7b68_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 362) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩] s (op4983fbff s) :=
 wrapperAt e.geometry (size os (buffers a)) 362
   ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fbff_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 366) :
   Runs a [observe s ⟨.jcc .e 155, 6⟩] s (op0f849b000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 366
   ⟨.jcc .e 155, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f849b000000_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 372) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 160}), 7⟩] s (op488b83a0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 372
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 160}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83a0000000_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 379) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩] s (op488907 s) :=
 wrapperAt e.geometry (size os (buffers a)) 379
   ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488907_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 382) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168}), 7⟩] s (op488b83a8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 382
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83a8000000_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 389) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩] s (op48894708 s) :=
 wrapperAt e.geometry (size os (buffers a)) 389
   ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894708_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 393) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 176}), 7⟩] s (op488b83b0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 393
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 176}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83b0000000_eq s h.live) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax), 4⟩] s (op48894710 s) :=
 wrapperAt e.geometry (size os (buffers a)) 400
   ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894710_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 404) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 184}), 7⟩] s (op488b83b8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 404
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 184}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83b8000000_eq s h.live) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 411) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩] s (op48894718 s) :=
 wrapperAt e.geometry (size os (buffers a)) 411
   ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894718_eq s h.live) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 415) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 192}), 7⟩] s (op488b83c0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 415
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 192}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83c0000000_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 422) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩] s (op48894720 s) :=
 wrapperAt e.geometry (size os (buffers a)) 422
   ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894720_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 426) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 200}), 7⟩] s (op488b83c8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 426
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 200}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83c8000000_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 433) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩] s (op48894728 s) :=
 wrapperAt e.geometry (size os (buffers a)) 433
   ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894728_eq s h.live) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 437) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 208}), 7⟩] s (op488b83d0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 437
   ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 208}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b83d0000000_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 444) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩] s (op48894730 s) :=
 wrapperAt e.geometry (size os (buffers a)) 444
   ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48894730_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩] s (op4d39dd s) :=
 wrapperAt e.geometry (size os (buffers a)) 448
   ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39dd_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 451) :
   Runs a [observe s ⟨.jcc .e 30, 2⟩] s (op741e s) :=
 wrapperAt e.geometry (size os (buffers a)) 451
   ⟨.jcc .e 30, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op741e_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 453)
    (h1 : canonical (s.rip+2+(65)) = true) :
   Runs a [observe s ⟨.jmp (.rel 65), 2⟩] s (opeb41 s) :=
 wrapperAt e.geometry (size os (buffers a)) 453
   ⟨.jmp (.rel 65), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb41_eq s h.live h1) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 455) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩] s (op4d39cb s) :=
 wrapperAt e.geometry (size os (buffers a)) 455
   ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39cb_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 458) :
   Runs a [observe s ⟨.jcc .ae 39, 2⟩] s (op7327 s) :=
 wrapperAt e.geometry (size os (buffers a)) 458
   ⟨.jcc .ae 39, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7327_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 460) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩] s (op4883faff s) :=
 wrapperAt e.geometry (size os (buffers a)) 460
   ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883faff_eq s h.live) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 464) :
   Runs a [observe s ⟨.jcc .e 9, 2⟩] s (op7409 s) :=
 wrapperAt e.geometry (size os (buffers a)) 464
   ⟨.jcc .e 9, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7409_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 466) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩] s (op4c39da s) :=
 wrapperAt e.geometry (size os (buffers a)) 466
   ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39da_eq s h.live) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 469) :
   Runs a [observe s ⟨.jcc .ne 183, 6⟩] s (op0f85b7000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 469
   ⟨.jcc .ne 183, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f85b7000000_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 475) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩] s (op4c89da s) :=
 wrapperAt e.geometry (size os (buffers a)) 475
   ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89da_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 478) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩] s (op4d39c5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 478
   ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39c5_eq s h.live) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 481) :
   Runs a [observe s ⟨.jcc .ne 37, 2⟩] s (op7525 s) :=
 wrapperAt e.geometry (size os (buffers a)) 481
   ⟨.jcc .ne 37, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7525_eq s h.live) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 483) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩] s (op48c7c0ffffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 483
   ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c0ffffffff_eq s h.live) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 490) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 192}) (.reg .rax), 7⟩] s (op488983c0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 490
   ⟨.mov .q (.mem {base := some .rbx, disp := 192}) (.reg .rax), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488983c0000000_eq s h.live) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 497)
    (h1 : canonical (s.rip+2+(127)) = true) :
   Runs a [observe s ⟨.jmp (.rel 127), 2⟩] s (opeb7f s) :=
 wrapperAt e.geometry (size os (buffers a)) 497
   ⟨.jmp (.rel 127), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb7f_eq s h.live h1) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 499) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩] s (op4d39c5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 499
   ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39c5_eq s h.live) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 502) :
   Runs a [observe s ⟨.jcc .e 122, 2⟩] s (op747a s) :=
 wrapperAt e.geometry (size os (buffers a)) 502
   ⟨.jcc .e 122, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op747a_eq s h.live) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 504) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩] s (op4d39dd s) :=
 wrapperAt e.geometry (size os (buffers a)) 504
   ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39dd_eq s h.live) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 507) :
   Runs a [observe s ⟨.jcc .e 117, 2⟩] s (op7475 s) :=
 wrapperAt e.geometry (size os (buffers a)) 507
   ⟨.jcc .e 117, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7475_eq s h.live) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 509) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩] s (op4983fbff s) :=
 wrapperAt e.geometry (size os (buffers a)) 509
   ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fbff_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 513) :
   Runs a [observe s ⟨.jcc .e 5, 2⟩] s (op7405 s) :=
 wrapperAt e.geometry (size os (buffers a)) 513
   ⟨.jcc .e 5, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7405_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 515)
    (h1 : canonical (s.rip+5+(138)) = true) :
   Runs a [observe s ⟨.jmp (.rel 138), 5⟩] s (ope98a000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 515
   ⟨.jmp (.rel 138), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope98a000000_eq s h.live h1) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 520) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 160}, 7⟩] s (op488dbba0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 520
   ⟨.lea .q .rdi {base := some .rbx, disp := 160}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488dbba0000000_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 527) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi}) (.reg .rcx), 3⟩] s (op48890f s) :=
 wrapperAt e.geometry (size os (buffers a)) 527
   ⟨.mov .q (.mem {base := some .rdi}) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48890f_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 530) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0), 8⟩] s (op48c7470800000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 530
   ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7470800000000_eq s h.live) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 538) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm 0), 8⟩] s (op48c7471000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 538
   ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7471000000000_eq s h.live) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 546) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm 0), 8⟩] s (op48c7471800000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 546
   ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7471800000000_eq s h.live) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 554) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .r13), 4⟩] s (op4c896f20 s) :=
 wrapperAt e.geometry (size os (buffers a)) 554
   ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .r13), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c896f20_eq s h.live) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 558) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩] s (op488d7f08 s) :=
 wrapperAt e.geometry (size os (buffers a)) 558
   ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7f08_eq s h.live) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 562) :
   Runs a [observe s ⟨.mov .q (.reg .r10) (.imm 0), 7⟩] s (op49c7c200000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 562
   ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c7c200000000_eq s h.live) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 569) :
   Runs a [observe s ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩] s (op420fb6441500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 569
   ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op420fb6441500_eq s h.live) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 575) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩] s (op42880417 s) :=
 wrapperAt e.geometry (size os (buffers a)) 575
   ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op42880417_eq s h.live) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 579) :
   Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 579
   ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 582) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩] s (op4939ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 582
   ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939ca_eq s h.live) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 585) :
   Runs a [observe s ⟨.jcc .b (-18), 2⟩] s (op72ee s) :=
 wrapperAt e.geometry (size os (buffers a)) 585
   ⟨.jcc .b (-18), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op72ee_eq s h.live) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 587) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .rcx), 3⟩] s (op4801cd s) :=
 wrapperAt e.geometry (size os (buffers a)) 587
   ⟨.bin .add .q (.reg .rbp) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801cd_eq s h.live) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 590) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩] s (op488d7f20 s) :=
 wrapperAt e.geometry (size os (buffers a)) 590
   ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7f20_eq s h.live) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 594) :
   Runs a [observe s ⟨.mov .q (.reg .r10) (.imm 0), 7⟩] s (op49c7c200000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 594
   ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c7c200000000_eq s h.live) (.nil _)

theorem site147 (e : Loaded load a) (h : At a s 601) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.imm 16), 7⟩] s (op48c7c110000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 601
   ⟨.mov .q (.reg .rcx) (.imm 16), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c110000000_eq s h.live) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 608) :
   Runs a [observe s ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩] s (op420fb6441500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 608
   ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op420fb6441500_eq s h.live) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 614) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩] s (op42880417 s) :=
 wrapperAt e.geometry (size os (buffers a)) 614
   ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op42880417_eq s h.live) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 618) :
   Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 618
   ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 621) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩] s (op4939ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 621
   ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939ca_eq s h.live) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 624) :
   Runs a [observe s ⟨.jcc .b (-18), 2⟩] s (op72ee s) :=
 wrapperAt e.geometry (size os (buffers a)) 624
   ⟨.jcc .b (-18), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op72ee_eq s h.live) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 626) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 216}) (.reg .r9), 7⟩] s (op4c898bd8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 626
   ⟨.mov .q (.mem {base := some .rbx, disp := 216}) (.reg .r9), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c898bd8000000_eq s h.live) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 633) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.reg .rdx), 7⟩] s (op488993e0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 633
   ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.reg .rdx), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488993e0000000_eq s h.live) (.nil _)

theorem site155 (e : Loaded load a) (h : At a s 640) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 0), 7⟩] s (op48c7c000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 640
   ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c000000000_eq s h.live) (.nil _)

theorem site156 (e : Loaded load a) (h : At a s 647)
    (h1 : canonical (s.rip+2+(16)) = true) :
   Runs a [observe s ⟨.jmp (.rel 16), 2⟩] s (opeb10 s) :=
 wrapperAt e.geometry (size os (buffers a)) 647
   ⟨.jmp (.rel 16), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb10_eq s h.live h1) (.nil _)

theorem site157 (e : Loaded load a) (h : At a s 649) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 10), 7⟩] s (op48c7c00a000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 649
   ⟨.mov .q (.reg .rax) (.imm 10), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c00a000000_eq s h.live) (.nil _)

theorem site158 (e : Loaded load a) (h : At a s 656)
    (h1 : canonical (s.rip+2+(7)) = true) :
   Runs a [observe s ⟨.jmp (.rel 7), 2⟩] s (opeb07 s) :=
 wrapperAt e.geometry (size os (buffers a)) 656
   ⟨.jmp (.rel 7), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb07_eq s h.live h1) (.nil _)

theorem site159 (e : Loaded load a) (h : At a s 658) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 9), 7⟩] s (op48c7c009000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 658
   ⟨.mov .q (.reg .rax) (.imm 9), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c009000000_eq s h.live) (.nil _)

theorem site160 (e : Loaded load a) (h : At a s 665) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩] s (op49890424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 665
   ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49890424_eq s h.live) (.nil _)

theorem site161 (e : Loaded load a) (h : At a s 669) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rsi), 5⟩] s (op4989742408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 669
   ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989742408_eq s h.live) (.nil _)

theorem site162 (e : Loaded load a) (h : At a s 674) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 0), 7⟩] s (op48c7c000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 674
   ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c000000000_eq s h.live) (.nil _)

theorem site163 (e : Loaded load a) (h : At a s 681)
    (h1 : canonical (s.rip+2+(7)) = true) :
   Runs a [observe s ⟨.jmp (.rel 7), 2⟩] s (opeb07 s) :=
 wrapperAt e.geometry (size os (buffers a)) 681
   ⟨.jmp (.rel 7), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb07_eq s h.live h1) (.nil _)

theorem site164 (e : Loaded load a) (h : At a s 683) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 2), 7⟩] s (op48c7c002000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 683
   ⟨.mov .q (.reg .rax) (.imm 2), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c002000000_eq s h.live) (.nil _)

theorem site165 (e : Loaded load a) (h : At a s 690) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩] s (op4883c458 s) :=
 wrapperAt e.geometry (size os (buffers a)) 690
   ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c458_eq s h.live) (.nil _)

theorem site166 (e : Loaded load a) (h : At a s 694) :
   Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
 wrapperAt e.geometry (size os (buffers a)) 694
   ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site167 (e : Loaded load a) (h : At a s 696) :
   Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
 wrapperAt e.geometry (size os (buffers a)) 696
   ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site168 (e : Loaded load a) (h : At a s 698) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 698
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site169 (e : Loaded load a) (h : At a s 699) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 699
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site170 (e : Loaded load a) (h : At a s 700)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 700
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.FrameNewCid.X86_64
