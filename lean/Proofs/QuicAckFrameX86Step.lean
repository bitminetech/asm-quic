import Proofs.QuicAckFrameX86Scalar
import Proofs.QuicAckFrameX86Bytes
namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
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
   Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩] s (op4883ec38 s) :=
 wrapperAt e.geometry (size os (buffers a)) 6
   ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883ec38_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 10) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩] s (op4989d4 s) :=
 wrapperAt e.geometry (size os (buffers a)) 10
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989d4_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4889f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 13
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f5_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
   Runs a [observe s ⟨.lea .q .rbx {base := some .rdi, disp := 80}, 4⟩] s (op488d5f50 s) :=
 wrapperAt e.geometry (size os (buffers a)) 16
   ⟨.lea .q .rbx {base := some .rdi, disp := 80}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d5f50_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 20) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩] s (op4989cd s) :=
 wrapperAt e.geometry (size os (buffers a)) 20
   ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989cd_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 23) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩] s (op488b0e s) :=
 wrapperAt e.geometry (size os (buffers a)) 23
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b0e_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
   Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 1184), 5⟩] s (opb8a0040000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 26
   ⟨.mov .d (.reg .rax) (.imm 1184), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opb8a0040000_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 31) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩] s (op4829c8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 31
   ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4829c8_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 34) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩] s (op4883f828 s) :=
 wrapperAt e.geometry (size os (buffers a)) 34
   ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f828_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 38) :
   Runs a [observe s ⟨.jcc .b 565, 6⟩] s (op0f8235020000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 38
   ⟨.jcc .b 565, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8235020000_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 44) :
   Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩] s (op4c8b4748 s) :=
 wrapperAt e.geometry (size os (buffers a)) 44
   ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b4748_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 48) :
   Runs a [observe s ⟨.un .dec .q (.reg .r8), 3⟩] s (op49ffc8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 48
   ⟨.un .dec .q (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49ffc8_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 51) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩] s (op4883e820 s) :=
 wrapperAt e.geometry (size os (buffers a)) 51
   ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883e820_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 55) :
   Runs a [observe s ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩] s (op48c1e804 s) :=
 wrapperAt e.geometry (size os (buffers a)) 55
   ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c1e804_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 59) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩] s (op4c39c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 59
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39c0_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 62) :
   Runs a [observe s ⟨.jcc .ae 3, 2⟩] s (op7303 s) :=
 wrapperAt e.geometry (size os (buffers a)) 62
   ⟨.jcc .ae 3, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7303_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 64) :
   Runs a [observe s ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩] s (op4989c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 64
   ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989c0_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 67) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩] s (op4c89442408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 67
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89442408_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 72) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .r12, index := some .rcx}, 4⟩] s (op498d3c0c s) :=
 wrapperAt e.geometry (size os (buffers a)) 72
   ⟨.lea .q .rdi {base := some .r12, index := some .rcx}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498d3c0c_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 76) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rdi}) (.imm 2), 3⟩] s (opc60702 s) :=
 wrapperAt e.geometry (size os (buffers a)) 76
   ⟨.mov .b (.mem {base := some .rdi}) (.imm 2), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc60702_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 79) :
   Runs a [observe s ⟨.un .inc .q (.reg .rdi), 3⟩] s (op48ffc7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 79
   ⟨.un .inc .q (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48ffc7_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 82) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩] s (op488b7308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 82
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7308_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 86) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 86
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 91) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 91
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 100) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 100
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 105) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 105
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 110) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 110
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 115) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 115
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 120)
    (h1 : canonical (s.rip+5+(-65741)) = true) :
   Runs a [observe s ⟨.call (.rel (-65741)), 5⟩] s (ope833fffeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 120
   ⟨.call (.rel (-65741)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope833fffeff_eq s h.live h1) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 125) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 125
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 127) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 127
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 131) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 131
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 136) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 136
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 141) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 141
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 146) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 146
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 151) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 151
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 154) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (op31f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) 154
   ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31f6_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 156) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 2), 5⟩] s (op48837d1002 s) :=
 wrapperAt e.geometry (size os (buffers a)) 156
   ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48837d1002_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 161) :
   Runs a [observe s ⟨.jcc .ne 30, 2⟩] s (op751e s) :=
 wrapperAt e.geometry (size os (buffers a)) 161
   ⟨.jcc .ne 30, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op751e_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 163) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b7508 s) :=
 wrapperAt e.geometry (size os (buffers a)) 163
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7508_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 167) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := (-48)}), 4⟩] s (op482b73d0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 167
   ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := (-48)}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op482b73d0_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 171) :
   Runs a [observe s ⟨.jcc .ae 2, 2⟩] s (op7302 s) :=
 wrapperAt e.geometry (size os (buffers a)) 171
   ⟨.jcc .ae 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7302_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 173) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (op31f6 s) :=
 wrapperAt e.geometry (size os (buffers a)) 173
   ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31f6_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 175) :
   Runs a [observe s ⟨.shift .shr .q (.reg .rsi) (.imm8 3), 4⟩] s (op48c1ee03 s) :=
 wrapperAt e.geometry (size os (buffers a)) 175
   ⟨.shift .shr .q (.reg .rsi) (.imm8 3), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c1ee03_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 179) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rsi) (.imm 1073741823), 7⟩] s (op4881feffffff3f s) :=
 wrapperAt e.geometry (size os (buffers a)) 179
   ⟨.bin .cmp .q (.reg .rsi) (.imm 1073741823), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4881feffffff3f_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 186) :
   Runs a [observe s ⟨.jcc .be 5, 2⟩] s (op7605 s) :=
 wrapperAt e.geometry (size os (buffers a)) 186
   ⟨.jcc .be 5, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7605_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 188) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 1073741823), 5⟩] s (opbeffffff3f s) :=
 wrapperAt e.geometry (size os (buffers a)) 188
   ⟨.mov .d (.reg .rsi) (.imm 1073741823), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbeffffff3f_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 193) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 193
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 196
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 201) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 201
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 210) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 210
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 215) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 215
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 220) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 220
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 225) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 225
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 230)
    (h1 : canonical (s.rip+5+(-65851)) = true) :
   Runs a [observe s ⟨.call (.rel (-65851)), 5⟩] s (ope8c5fefeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 230
   ⟨.call (.rel (-65851)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8c5fefeff_eq s h.live h1) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 235) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 235
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 237) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 237
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 241) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 241
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 246) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 246
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 251) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 251
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 256) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 256
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 261) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 261
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 264) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 264
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 267) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b742408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 267
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b742408_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 272) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 272
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 277) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 277
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 286) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 286
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 291) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 291
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 296) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 296
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 301) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 301
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 306)
    (h1 : canonical (s.rip+5+(-65927)) = true) :
   Runs a [observe s ⟨.call (.rel (-65927)), 5⟩] s (ope879fefeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 306
   ⟨.call (.rel (-65927)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope879fefeff_eq s h.live h1) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 311) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 311
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 313) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 313
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 317) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 317
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 322) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 322
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 327) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 327
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 332
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 337) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 337
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 340) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩] s (op488b7308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 340
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7308_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩] s (op482b33 s) :=
 wrapperAt e.geometry (size os (buffers a)) 344
   ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op482b33_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 347) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 347
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 350) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 350
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 355) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 355
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 364) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 364
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 369) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 369
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 374) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 374
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 379) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 379
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 384)
    (h1 : canonical (s.rip+5+(-66005)) = true) :
   Runs a [observe s ⟨.call (.rel (-66005)), 5⟩] s (ope82bfefeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 384
   ⟨.call (.rel (-66005)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope82bfefeff_eq s h.live h1) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 389) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 389
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 391) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 391
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 395) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 395
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 400
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 405) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 405
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 410) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 410
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 415) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 415
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 418) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩] s (op48837c240800 s) :=
 wrapperAt e.geometry (size os (buffers a)) 418
   ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48837c240800_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 424) :
   Runs a [observe s ⟨.jcc .e 174, 6⟩] s (op0f84ae000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 424
   ⟨.jcc .e 174, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f84ae000000_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 430) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩] s (op488b33 s) :=
 wrapperAt e.geometry (size os (buffers a)) 430
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b33_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 433) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩] s (op4883c310 s) :=
 wrapperAt e.geometry (size os (buffers a)) 433
   ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c310_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 437) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩] s (op482b7308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 437
   ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op482b7308_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 441) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.imm 2), 4⟩] s (op4883ee02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 441
   ⟨.bin .sub .q (.reg .rsi) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883ee02_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 445) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 445
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 448
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 453) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 453
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 462) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 462
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 467) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 467
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 472) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 472
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 477) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 477
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 482)
    (h1 : canonical (s.rip+5+(-66103)) = true) :
   Runs a [observe s ⟨.call (.rel (-66103)), 5⟩] s (ope8c9fdfeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 482
   ⟨.call (.rel (-66103)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8c9fdfeff_eq s h.live h1) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 487) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 487
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 489) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 489
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 493) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 493
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 498) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 498
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 503) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 503
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 508) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 508
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 513) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 513
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 516) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩] s (op488b7308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 516
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7308_eq s h.live) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 520) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩] s (op482b33 s) :=
 wrapperAt e.geometry (size os (buffers a)) 520
   ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op482b33_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 523) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 523
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 526) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 526
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742410_eq s h.live) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 531) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 531
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744241808000000_eq s h.live) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 540) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 540
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 545) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 545
   ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2410_eq s h.live) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 550) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 550
   ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742418_eq s h.live) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 555) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 555
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 560)
    (h1 : canonical (s.rip+5+(-66181)) = true) :
   Runs a [observe s ⟨.call (.rel (-66181)), 5⟩] s (ope87bfdfeff s) :=
 wrapperAt e.geometry (size os (buffers a)) 560
   ⟨.call (.rel (-66181)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope87bfdfeff_eq s h.live h1) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 565) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 565
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 567) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 567
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 571) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 571
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2430_eq s h.live) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 576) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 576
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 581) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 581
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542420_eq s h.live) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 586) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 586
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 591) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 591
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 594) :
   Runs a [observe s ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩] s (op48ff4c2408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 594
   ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48ff4c2408_eq s h.live) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 599)
    (h1 : canonical (s.rip+5+(-186)) = true) :
   Runs a [observe s ⟨.jmp (.rel (-186)), 5⟩] s (ope946ffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 599
   ⟨.jmp (.rel (-186)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope946ffffff_eq s h.live h1) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 604) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (op4c29e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 604
   ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29e0_eq s h.live) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 607)
    (h1 : canonical (s.rip+2+(2)) = true) :
   Runs a [observe s ⟨.jmp (.rel 2), 2⟩] s (opeb02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 607
   ⟨.jmp (.rel 2), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb02_eq s h.live h1) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 609) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 609
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 611) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩] s (op49894500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 611
   ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49894500_eq s h.live) (.nil _)

theorem site155 (e : Loaded load a) (h : At a s 615) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 615
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site156 (e : Loaded load a) (h : At a s 617) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩] s (op4883c438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 617
   ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c438_eq s h.live) (.nil _)

theorem site157 (e : Loaded load a) (h : At a s 621) :
   Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
 wrapperAt e.geometry (size os (buffers a)) 621
   ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site158 (e : Loaded load a) (h : At a s 623) :
   Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
 wrapperAt e.geometry (size os (buffers a)) 623
   ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site159 (e : Loaded load a) (h : At a s 625) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 625
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site160 (e : Loaded load a) (h : At a s 626) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 626
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site161 (e : Loaded load a) (h : At a s 627)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 627
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.AckFrame.X86_64
