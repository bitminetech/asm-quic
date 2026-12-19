import Proofs.QuicFrameStreamX86Bytes
namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩] s (op4c8b6e18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6e18_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩] s (op488b7610 s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b7610_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 34) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 34
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 39) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (op4889ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 39
    ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889ef_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 42) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 42
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 47) :
    Runs a [observe s ⟨.mov .d (.reg .r11) (.imm 8), 6⟩] s (op41bb08000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 47
    ⟨.mov .d (.reg .r11) (.imm 8), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op41bb08000000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] s (op4531c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 53
    ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4531c9_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe s ⟨.bin .test .q (.reg .r13) (.reg .r11), 3⟩] s (op4d85dd s) :=
  wrapperAt e.geometry (size os (buffers a)) 56
    ⟨.bin .test .q (.reg .r13) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d85dd_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 59) :
    Runs a [observe s ⟨.jcc .e 76, 2⟩] s (op744c s) :=
  wrapperAt e.geometry (size os (buffers a)) 59
    ⟨.jcc .e 76, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op744c_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 61) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩] s (op4939f2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 61
    ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4939f2_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.jcc .ae 172, 6⟩] s (op0f83ac000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 64
    ⟨.jcc .ae 172, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f83ac000000_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 70) :
    Runs a [observe s ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩] s (op420fb60c17 s) :=
  wrapperAt e.geometry (size os (buffers a)) 70
    ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op420fb60c17_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 75) :
    Runs a [observe s ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩] s (op4189c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 75
    ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4189c9_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 78) :
    Runs a [observe s ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩] s (opc1e906 s) :=
  wrapperAt e.geometry (size os (buffers a)) 78
    ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc1e906_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 81) :
    Runs a [observe s ⟨.mov .d (.reg .r8) (.imm 1), 6⟩] s (op41b801000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 81
    ⟨.mov .d (.reg .r8) (.imm 1), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op41b801000000_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 87) :
    Runs a [observe s ⟨.shift .shl .q (.reg .r8) .cl, 3⟩] s (op49d3e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 87
    ⟨.shift .shl .q (.reg .r8) .cl, 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49d3e0_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 90) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩] s (op4889f0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889f0_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 93) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩] s (op4c29d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 93
    ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29d0_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩] s (op4c39c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 96
    ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39c0_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 99) :
    Runs a [observe s ⟨.jcc .b 137, 6⟩] s (op0f8289000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 99
    ⟨.jcc .b 137, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8289000000_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 105) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩] s (op4d01d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 105
    ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d01d0_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe s ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩] s (op4183e13f s) :=
  wrapperAt e.geometry (size os (buffers a)) 108
    ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4183e13f_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 112
    ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 115) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩] s (op4d39c2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 115
    ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39c2_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 118) :
    Runs a [observe s ⟨.jcc .ae 17, 2⟩] s (op7311 s) :=
  wrapperAt e.geometry (size os (buffers a)) 118
    ⟨.jcc .ae 17, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7311_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe s ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩] s (op49c1e108 s) :=
  wrapperAt e.geometry (size os (buffers a)) 120
    ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49c1e108_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe s ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩] s (op420fb60c17 s) :=
  wrapperAt e.geometry (size os (buffers a)) 124
    ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op420fb60c17_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 129) :
    Runs a [observe s ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩] s (op4909c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 129
    ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4909c9_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.un .inc .q (.reg .r10), 3⟩] s (op49ffc2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 132
    ⟨.un .inc .q (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49ffc2_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 135)
    (h1 : canonical (s.rip+2+(-22)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-22)), 2⟩] s (opebea s) :=
  wrapperAt e.geometry (size os (buffers a)) 135
    ⟨.jmp (.rel (-22)), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opebea_eq s h.live h1) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 137) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩] s (op4c890a s) :=
  wrapperAt e.geometry (size os (buffers a)) 137
    ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c890a_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩] s (op4883c208 s) :=
  wrapperAt e.geometry (size os (buffers a)) 140
    ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c208_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩] s (op49d1eb s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49d1eb_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 147) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩] s (op4983fb01 s) :=
  wrapperAt e.geometry (size os (buffers a)) 147
    ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fb01_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 151) :
    Runs a [observe s ⟨.jcc .ne (-100), 2⟩] s (op759c s) :=
  wrapperAt e.geometry (size os (buffers a)) 151
    ⟨.jcc .ne (-100), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op759c_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 153) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.reg .r10), 3⟩] s (op4c29d6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 153
    ⟨.bin .sub .q (.reg .rsi) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29d6_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 156
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442438_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 161) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩] s (op4839f0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 161
    ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839f0_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe s ⟨.jcc .a 76, 2⟩] s (op774c s) :=
  wrapperAt e.geometry (size os (buffers a)) 164
    ⟨.jcc .a 76, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op774c_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 166) :
    Runs a [observe s ⟨.bin .test .b (.reg .r13) (.imm 2), 4⟩] s (op41f6c502 s) :=
  wrapperAt e.geometry (size os (buffers a)) 166
    ⟨.bin .test .b (.reg .r13) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op41f6c502_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 170) :
    Runs a [observe s ⟨.cmov .e .q .rax (.reg .rsi), 4⟩] s (op480f44c6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 170
    ⟨.cmov .e .q .rax (.reg .rsi), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480f44c6_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 174) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩] s (op4889442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 174
    ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442438_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 179) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩] s (op4c01d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 179
    ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01d0_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 182) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (op48890424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 182
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48890424_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 186) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩] s (op4c89d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 186
    ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89d0_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 189) :
    Runs a [observe s ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩] s (op83e007 s) :=
  wrapperAt e.geometry (size os (buffers a)) 189
    ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op83e007_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe s ⟨.bin .and .d (.reg .r13) (.imm 1), 4⟩] s (op4183e501 s) :=
  wrapperAt e.geometry (size os (buffers a)) 192
    ⟨.bin .and .d (.reg .r13) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4183e501_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩] s (op4889442440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 196
    ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442440_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 201) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r13), 5⟩] s (op4c896c2448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 201
    ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r13), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896c2448_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 206) :
    Runs a [observe s ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩] s (op4983e2f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 206
    ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983e2f8_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 210) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 210
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 213) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 213
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 218) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rbp, index := some .r10}, 5⟩] s (op4a8d541500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 218
    ⟨.lea .q .rdx {base := some .rbp, index := some .r10}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4a8d541500_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 223) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] s (op4c89e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 223
    ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e1_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 226)
    (h1 : canonical (s.rip+5+(-11463)) = true) :
    Runs a [observe s ⟨.call (.rel (-11463)), 5⟩] s (ope839d3ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 226
    ⟨.call (.rel (-11463)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope839d3ffff_eq s h.live h1) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 231
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 235) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩] s (op49894c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 235
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49894c2408_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 240)
    (h1 : canonical (s.rip+2+(5)) = true) :
    Runs a [observe s ⟨.jmp (.rel 5), 2⟩] s (opeb05 s) :=
  wrapperAt e.geometry (size os (buffers a)) 240
    ⟨.jmp (.rel 5), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb05_eq s h.live h1) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 242) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 2), 5⟩] s (opb802000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 242
    ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb802000000_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 247) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩] s (op4883c458 s) :=
  wrapperAt e.geometry (size os (buffers a)) 247
    ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c458_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 251) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 251
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 253) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 253
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 255) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 255
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 256
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 257)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 257
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.FrameStream.X86_64
