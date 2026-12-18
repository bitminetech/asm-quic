import Proofs.QuicCertExtsX86Scalar
import Proofs.QuicCertExtsX86Bytes
namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 1304), 7⟩] s (op4881ec18050000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 1304), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4881ec18050000_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4889fb s) :=
  wrapperAt e.geometry (size os (buffers a)) 17
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889fb_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩] s (op4989d6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989d6_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩] s (op4c8b26 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b26_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op488b6e08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b6e08_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rbp), 5⟩] s (op48896c2448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2448_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 35) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩] s (op48c744245000000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 35
    ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c744245000000000_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩] s (op48c744245800000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 44
    ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c744245800000000_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩] s (op4901ec s) :=
  wrapperAt e.geometry (size os (buffers a)) 53
    ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901ec_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 56) :
    Runs a [observe s ⟨.lea .q .r15 {base := some .rsp, disp := 128}, 8⟩] s (op4c8dbc2480000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 56
    ⟨.lea .q .r15 {base := some .rsp, disp := 128}, 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8dbc2480000000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (op4c89e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 64
    ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e0_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩] s (op4829e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 67
    ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829e8_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 70) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 70
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 75) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩] s (op48896c2428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 75
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2428_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 80
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 83) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 83
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 88
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 93)
    (h1 : canonical (s.rip+5+(-3170)) = true) :
    Runs a [observe s ⟨.call (.rel (-3170)), 5⟩] s (ope89ef3ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 93
    ⟨.call (.rel (-3170)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope89ef3ffff_eq s h.live h1) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 98) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 98
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 101) :
    Runs a [observe s ⟨.jcc .ne 757, 6⟩] s (op0f85f5020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.jcc .ne 757, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85f5020000_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 107) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b4c2430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 107
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2430_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op4c8b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 112
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442438_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 117) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op4c8b4c2440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 117
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2440_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 122) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩] s (op4901e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 122
    ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e8_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 125) :
    Runs a [observe s ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩] s (op4901e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 125
    ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e9_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩] s (op4883f930 s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f930_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.jcc .ne 726, 6⟩] s (op0f85d6020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 132
    ⟨.jcc .ne 726, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85d6020000_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 138) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r12), 3⟩] s (op4d39e1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 138
    ⟨.bin .cmp .q (.reg .r9) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39e1_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 141) :
    Runs a [observe s ⟨.jcc .ne 717, 6⟩] s (op0f85cd020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 141
    ⟨.jcc .ne 717, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85cd020000_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 147) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩] s (op4c89c5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 147
    ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c5_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 150) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩] s (op4c39e5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 150
    ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39e5_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 153) :
    Runs a [observe s ⟨.jcc .e 683, 6⟩] s (op0f84ab020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 153
    ⟨.jcc .e 683, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f84ab020000_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (op4c89e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e0_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 162) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩] s (op4829e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 162
    ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829e8_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 165) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 165
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 170) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩] s (op48896c2428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 170
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2428_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 175) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 175
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 178) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 178
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 183) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 183
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 188)
    (h1 : canonical (s.rip+5+(-3265)) = true) :
    Runs a [observe s ⟨.call (.rel (-3265)), 5⟩] s (ope83ff3ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 188
    ⟨.call (.rel (-3265)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope83ff3ffff_eq s h.live h1) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 193) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 193
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe s ⟨.jcc .ne 662, 6⟩] s (op0f8596020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 196
    ⟨.jcc .ne 662, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8596020000_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 202) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b4c2430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 202
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2430_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 207) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op4c8b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 207
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442438_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 212) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op4c8b4c2440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 212
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2440_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 217) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩] s (op4901e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 217
    ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e8_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 220) :
    Runs a [observe s ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩] s (op4901e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 220
    ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e9_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 223) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩] s (op4883f930 s) :=
  wrapperAt e.geometry (size os (buffers a)) 223
    ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f930_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 227) :
    Runs a [observe s ⟨.jcc .ne 631, 6⟩] s (op0f8577020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 227
    ⟨.jcc .ne 631, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8577020000_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 233) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .r9), 3⟩] s (op4d89cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 233
    ⟨.mov .q (.reg .r13) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d89cd_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩] s (op4c89c5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 236
    ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c5_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 239) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (op4c89e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 239
    ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e8_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 242) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩] s (op4829e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 242
    ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829e8_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 245) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 245
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 250) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩] s (op48896c2428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 250
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2428_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 255) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 255
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 258) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 258
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 263) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 263
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 268)
    (h1 : canonical (s.rip+5+(-3345)) = true) :
    Runs a [observe s ⟨.call (.rel (-3345)), 5⟩] s (ope8eff2ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 268
    ⟨.call (.rel (-3345)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8eff2ffff_eq s h.live h1) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 273) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 273
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 276) :
    Runs a [observe s ⟨.jcc .ne 582, 6⟩] s (op0f8546020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 276
    ⟨.jcc .ne 582, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8546020000_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 282) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b4c2430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 282
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2430_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 287) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op4c8b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 287
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442438_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 292) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op4c8b4c2440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 292
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2440_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 297) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩] s (op4901e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 297
    ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e8_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 300) :
    Runs a [observe s ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩] s (op4901e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 300
    ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e9_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 303) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩] s (op4883f906 s) :=
  wrapperAt e.geometry (size os (buffers a)) 303
    ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f906_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 307) :
    Runs a [observe s ⟨.jcc .ne 551, 6⟩] s (op0f8527020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 307
    ⟨.jcc .ne 551, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8527020000_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 313) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩] s (op4c890424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 313
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c890424_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 317) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩] s (op4c89cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 317
    ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89cd_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 320) :
    Runs a [observe s ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩] s (op4d29c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 320
    ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d29c1_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 323) :
    Runs a [observe s ⟨.jcc .e 535, 6⟩] s (op0f8417020000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 323
    ⟨.jcc .e 535, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8417020000_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 329) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩] s (op4c894c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 329
    ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c894c2408_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 334) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩] s (op4c89c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 334
    ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c0_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 337) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 337
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 339) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 339
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 341) :
    Runs a [observe s ⟨.movx .zero .q .b .r10 (.mem {base := some .rbx, index := some .rax}), 5⟩] s (op4c0fb61403 s) :=
  wrapperAt e.geometry (size os (buffers a)) 341
    ⟨.movx .zero .q .b .r10 (.mem {base := some .rbx, index := some .rax}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c0fb61403_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 346) :
    Runs a [observe s ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩] s (opf7c180000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 346
    ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opf7c180000000_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 352) :
    Runs a [observe s ⟨.jcc .ne 13, 2⟩] s (op750d s) :=
  wrapperAt e.geometry (size os (buffers a)) 352
    ⟨.jcc .ne 13, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op750d_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 354) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩] s (op4981fa80000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 354
    ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4981fa80000000_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 361) :
    Runs a [observe s ⟨.jcc .e 497, 6⟩] s (op0f84f1010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 361
    ⟨.jcc .e 497, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f84f1010000_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 367) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rdx) (.imm8 8), 4⟩] s (op48c1e208 s) :=
  wrapperAt e.geometry (size os (buffers a)) 367
    ⟨.shift .shl .q (.reg .rdx) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e208_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 371) :
    Runs a [observe s ⟨.bin .or .q (.reg .rdx) (.reg .r10), 3⟩] s (op4c09d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 371
    ⟨.bin .or .q (.reg .rdx) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c09d2_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 374) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩] s (op4c89d1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 374
    ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89d1_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 377) :
    Runs a [observe s ⟨.un .inc .q (.reg .rax), 3⟩] s (op48ffc0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 377
    ⟨.un .inc .q (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48ffc0_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 380) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩] s (op4839e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 380
    ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839e8_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 383) :
    Runs a [observe s ⟨.jcc .b (-44), 2⟩] s (op72d4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 383
    ⟨.jcc .b (-44), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op72d4_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 385) :
    Runs a [observe s ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩] s (opf7c180000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 385
    ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opf7c180000000_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 391) :
    Runs a [observe s ⟨.jcc .ne 467, 6⟩] s (op0f85d3010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 391
    ⟨.jcc .ne 467, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85d3010000_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 397) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩] s (op4889542418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 397
    ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889542418_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 402) :
    Runs a [observe s ⟨.lea .q .rax {base := some .rsp, disp := 128}, 8⟩] s (op488d842480000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 402
    ⟨.lea .q .rax {base := some .rsp, disp := 128}, 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d842480000000_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 410) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r15), 3⟩] s (op4c39f8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 410
    ⟨.bin .cmp .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39f8_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 413) :
    Runs a [observe s ⟨.jcc .e 55, 2⟩] s (op7437 s) :=
  wrapperAt e.geometry (size os (buffers a)) 413
    ⟨.jcc .e 55, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7437_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 415) :
    Runs a [observe s ⟨.movx .zero .q .w .rcx (.mem {base := some .rax}), 4⟩] s (op480fb708 s) :=
  wrapperAt e.geometry (size os (buffers a)) 415
    ⟨.movx .zero .q .w .rcx (.mem {base := some .rax}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480fb708_eq s h.live) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 419) :
    Runs a [observe s ⟨.movx .zero .q .w .rdx (.mem {base := some .rax, disp := 2}), 5⟩] s (op480fb75002 s) :=
  wrapperAt e.geometry (size os (buffers a)) 419
    ⟨.movx .zero .q .w .rdx (.mem {base := some .rax, disp := 2}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480fb75002_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 424) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.imm 4), 4⟩] s (op4883c004 s) :=
  wrapperAt e.geometry (size os (buffers a)) 424
    ⟨.bin .add .q (.reg .rax) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c004_eq s h.live) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 428) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩] s (op4c39ca s) :=
  wrapperAt e.geometry (size os (buffers a)) 428
    ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39ca_eq s h.live) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 431) :
    Runs a [observe s ⟨.jcc .ne (-23), 2⟩] s (op75e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 431
    ⟨.jcc .ne (-23), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op75e9_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 433) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩] s (op4801d9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 433
    ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801d9_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 436) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rbx, index := some .r8}, 4⟩] s (op4a8d1403 s) :=
  wrapperAt e.geometry (size os (buffers a)) 436
    ⟨.lea .q .rdx {base := some .rbx, index := some .r8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4a8d1403_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 440) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (op31f6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 440
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31f6_eq s h.live) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 442) :
    Runs a [observe s ⟨.movx .zero .q .b .r10 (.mem {base := some .rcx, index := some .rsi}), 5⟩] s (op4c0fb61431 s) :=
  wrapperAt e.geometry (size os (buffers a)) 442
    ⟨.movx .zero .q .b .r10 (.mem {base := some .rcx, index := some .rsi}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c0fb61431_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 447) :
    Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdx, index := some .rsi}), 5⟩] s (op4c0fb61c32 s) :=
  wrapperAt e.geometry (size os (buffers a)) 447
    ⟨.movx .zero .q .b .r11 (.mem {base := some .rdx, index := some .rsi}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c0fb61c32_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 452) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩] s (op4d39d3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 452
    ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39d3_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 455) :
    Runs a [observe s ⟨.jcc .ne (-47), 2⟩] s (op75d1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 455
    ⟨.jcc .ne (-47), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op75d1_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 457) :
    Runs a [observe s ⟨.un .inc .q (.reg .rsi), 3⟩] s (op48ffc6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 457
    ⟨.un .inc .q (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48ffc6_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 460) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩] s (op4c39ce s) :=
  wrapperAt e.geometry (size os (buffers a)) 460
    ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c39ce_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 463) :
    Runs a [observe s ⟨.jcc .b (-23), 2⟩] s (op72e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 463
    ⟨.jcc .b (-23), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op72e9_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 465)
    (h1 : canonical (s.rip+5+(394)) = true) :
    Runs a [observe s ⟨.jmp (.rel 394), 5⟩] s (ope98a010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 465
    ⟨.jmp (.rel 394), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope98a010000_eq s h.live h1) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 470) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩] s (op48c744241000000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 470
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c744241000000000_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 479) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (op4c89e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 479
    ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e8_eq s h.live) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 482) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩] s (op4829e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 482
    ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829e8_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 485) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 485
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 490) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩] s (op48896c2428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 490
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2428_eq s h.live) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 495) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 495
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 498) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 498
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 503) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 503
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 508)
    (h1 : canonical (s.rip+5+(-3585)) = true) :
    Runs a [observe s ⟨.call (.rel (-3585)), 5⟩] s (ope8fff1ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 508
    ⟨.call (.rel (-3585)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8fff1ffff_eq s h.live h1) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 513) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 513
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 516) :
    Runs a [observe s ⟨.jcc .ne 342, 6⟩] s (op0f8556010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 516
    ⟨.jcc .ne 342, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8556010000_eq s h.live) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 522) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b4c2430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 522
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2430_eq s h.live) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 527) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op4c8b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 527
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442438_eq s h.live) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 532) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op4c8b4c2440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 532
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2440_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 537) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩] s (op4901e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 537
    ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e8_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 540) :
    Runs a [observe s ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩] s (op4901e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 540
    ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e9_eq s h.live) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 543) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩] s (op4883f901 s) :=
  wrapperAt e.geometry (size os (buffers a)) 543
    ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f901_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 547) :
    Runs a [observe s ⟨.jcc .ne 103, 2⟩] s (op7567 s) :=
  wrapperAt e.geometry (size os (buffers a)) 547
    ⟨.jcc .ne 103, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7567_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 549) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩] s (op4c89c8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 549
    ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c8_eq s h.live) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 552) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩] s (op4c29c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 552
    ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c29c0_eq s h.live) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 555) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩] s (op4883f801 s) :=
  wrapperAt e.geometry (size os (buffers a)) 555
    ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f801_eq s h.live) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 559) :
    Runs a [observe s ⟨.jcc .ne 299, 6⟩] s (op0f852b010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 559
    ⟨.jcc .ne 299, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f852b010000_eq s h.live) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 565) :
    Runs a [observe s ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r8}) (.imm (-1)), 5⟩] s (op42803c03ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 565
    ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r8}) (.imm (-1)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op42803c03ff_eq s h.live) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 570) :
    Runs a [observe s ⟨.jcc .ne 288, 6⟩] s (op0f8520010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 570
    ⟨.jcc .ne 288, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8520010000_eq s h.live) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 576) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩] s (op48c744241001000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 576
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c744241001000000_eq s h.live) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 585) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩] s (op4c89cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 585
    ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89cd_eq s h.live) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 588) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (op4c89e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 588
    ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e8_eq s h.live) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 591) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩] s (op4829e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 591
    ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829e8_eq s h.live) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 594) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 594
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 599) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩] s (op48896c2428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 599
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48896c2428_eq s h.live) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 604) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 604
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 607) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 607
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site147 (e : Loaded load a) (h : At a s 612) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 612
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 617)
    (h1 : canonical (s.rip+5+(-3694)) = true) :
    Runs a [observe s ⟨.call (.rel (-3694)), 5⟩] s (ope892f1ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 617
    ⟨.call (.rel (-3694)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope892f1ffff_eq s h.live h1) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 622) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 622
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 625) :
    Runs a [observe s ⟨.jcc .ne 233, 6⟩] s (op0f85e9000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 625
    ⟨.jcc .ne 233, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85e9000000_eq s h.live) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 631) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b4c2430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 631
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2430_eq s h.live) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 636) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op4c8b442438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 636
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442438_eq s h.live) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 641) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op4c8b4c2440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 641
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2440_eq s h.live) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 646) :
    Runs a [observe s ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩] s (op4901e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 646
    ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e8_eq s h.live) (.nil _)

theorem site155 (e : Loaded load a) (h : At a s 649) :
    Runs a [observe s ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩] s (op4901e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 649
    ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901e9_eq s h.live) (.nil _)

theorem site156 (e : Loaded load a) (h : At a s 652) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩] s (op4883f904 s) :=
  wrapperAt e.geometry (size os (buffers a)) 652
    ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f904_eq s h.live) (.nil _)

theorem site157 (e : Loaded load a) (h : At a s 656) :
    Runs a [observe s ⟨.jcc .ne 202, 6⟩] s (op0f85ca000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 656
    ⟨.jcc .ne 202, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85ca000000_eq s h.live) (.nil _)

theorem site158 (e : Loaded load a) (h : At a s 662) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r13), 3⟩] s (op4d39e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 662
    ⟨.bin .cmp .q (.reg .r9) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39e9_eq s h.live) (.nil _)

theorem site159 (e : Loaded load a) (h : At a s 665) :
    Runs a [observe s ⟨.jcc .ne 193, 6⟩] s (op0f85c1000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 665
    ⟨.jcc .ne 193, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85c1000000_eq s h.live) (.nil _)

theorem site160 (e : Loaded load a) (h : At a s 671) :
    Runs a [observe s ⟨.mov .q (.reg .r10) (.mem {base := some .rsp}), 4⟩] s (op4c8b1424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 671
    ⟨.mov .q (.reg .r10) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b1424_eq s h.live) (.nil _)

theorem site161 (e : Loaded load a) (h : At a s 675) :
    Runs a [observe s ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op4c8b5c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 675
    ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b5c2408_eq s h.live) (.nil _)

theorem site162 (e : Loaded load a) (h : At a s 680) :
    Runs a [observe s ⟨.mov .w (.mem {base := some .r15}) (.reg .r10), 4⟩] s (op66458917 s) :=
  wrapperAt e.geometry (size os (buffers a)) 680
    ⟨.mov .w (.mem {base := some .r15}) (.reg .r10), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op66458917_eq s h.live) (.nil _)

theorem site163 (e : Loaded load a) (h : At a s 684) :
    Runs a [observe s ⟨.mov .w (.mem {base := some .r15, disp := 2}) (.reg .r11), 5⟩] s (op6645895f02 s) :=
  wrapperAt e.geometry (size os (buffers a)) 684
    ⟨.mov .w (.mem {base := some .r15, disp := 2}) (.reg .r11), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op6645895f02_eq s h.live) (.nil _)

theorem site164 (e : Loaded load a) (h : At a s 689) :
    Runs a [observe s ⟨.bin .add .q (.reg .r15) (.imm 4), 4⟩] s (op4983c704 s) :=
  wrapperAt e.geometry (size os (buffers a)) 689
    ⟨.bin .add .q (.reg .r15) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983c704_eq s h.live) (.nil _)

theorem site165 (e : Loaded load a) (h : At a s 693) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩] s (op4983fb0a s) :=
  wrapperAt e.geometry (size os (buffers a)) 693
    ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fb0a_eq s h.live) (.nil _)

theorem site166 (e : Loaded load a) (h : At a s 697) :
    Runs a [observe s ⟨.jcc .ne 54, 2⟩] s (op7536 s) :=
  wrapperAt e.geometry (size os (buffers a)) 697
    ⟨.jcc .ne 54, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7536_eq s h.live) (.nil _)

theorem site167 (e : Loaded load a) (h : At a s 699) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 73185158820921601), 10⟩] s (op48b801015aa283010401 s) :=
  wrapperAt e.geometry (size os (buffers a)) 699
    ⟨.mov .q (.reg .rax) (.imm 73185158820921601), 10⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48b801015aa283010401_eq s h.live) (.nil _)

theorem site168 (e : Loaded load a) (h : At a s 709) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (op4839442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 709
    ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839442418_eq s h.live) (.nil _)

theorem site169 (e : Loaded load a) (h : At a s 714) :
    Runs a [observe s ⟨.jcc .ne 37, 2⟩] s (op7525 s) :=
  wrapperAt e.geometry (size os (buffers a)) 714
    ⟨.jcc .ne 37, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7525_eq s h.live) (.nil _)

theorem site170 (e : Loaded load a) (h : At a s 716) :
    Runs a [observe s ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10}) (.imm 43), 5⟩] s (op42803c132b s) :=
  wrapperAt e.geometry (size os (buffers a)) 716
    ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10}) (.imm 43), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op42803c132b_eq s h.live) (.nil _)

theorem site171 (e : Loaded load a) (h : At a s 721) :
    Runs a [observe s ⟨.jcc .ne 30, 2⟩] s (op751e s) :=
  wrapperAt e.geometry (size os (buffers a)) 721
    ⟨.jcc .ne 30, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op751e_eq s h.live) (.nil _)

theorem site172 (e : Loaded load a) (h : At a s 723) :
    Runs a [observe s ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10, disp := 1}) (.imm 6), 6⟩] s (op42807c130106 s) :=
  wrapperAt e.geometry (size os (buffers a)) 723
    ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10, disp := 1}) (.imm 6), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op42807c130106_eq s h.live) (.nil _)

theorem site173 (e : Loaded load a) (h : At a s 729) :
    Runs a [observe s ⟨.jcc .ne 22, 2⟩] s (op7516 s) :=
  wrapperAt e.geometry (size os (buffers a)) 729
    ⟨.jcc .ne 22, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7516_eq s h.live) (.nil _)

theorem site174 (e : Loaded load a) (h : At a s 731) :
    Runs a [observe s ⟨.bin .sub .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩] s (op4c2b442448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 731
    ⟨.bin .sub .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c2b442448_eq s h.live) (.nil _)

theorem site175 (e : Loaded load a) (h : At a s 736) :
    Runs a [observe s ⟨.bin .sub .q (.reg .r9) (.mem {base := some .rsp, disp := 72}), 5⟩] s (op4c2b4c2448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 736
    ⟨.bin .sub .q (.reg .r9) (.mem {base := some .rsp, disp := 72}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c2b4c2448_eq s h.live) (.nil _)

theorem site176 (e : Loaded load a) (h : At a s 741) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r8), 5⟩] s (op4c89442450 s) :=
  wrapperAt e.geometry (size os (buffers a)) 741
    ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r8), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89442450_eq s h.live) (.nil _)

theorem site177 (e : Loaded load a) (h : At a s 746) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩] s (op4c894c2458 s) :=
  wrapperAt e.geometry (size os (buffers a)) 746
    ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c894c2458_eq s h.live) (.nil _)

theorem site178 (e : Loaded load a) (h : At a s 751)
    (h1 : canonical (s.rip+2+(81)) = true) :
    Runs a [observe s ⟨.jmp (.rel 81), 2⟩] s (opeb51 s) :=
  wrapperAt e.geometry (size os (buffers a)) 751
    ⟨.jmp (.rel 81), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb51_eq s h.live h1) (.nil _)

theorem site179 (e : Loaded load a) (h : At a s 753) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩] s (op48837c241000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 753
    ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48837c241000_eq s h.live) (.nil _)

theorem site180 (e : Loaded load a) (h : At a s 759) :
    Runs a [observe s ⟨.jcc .e 73, 2⟩] s (op7449 s) :=
  wrapperAt e.geometry (size os (buffers a)) 759
    ⟨.jcc .e 73, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7449_eq s h.live) (.nil _)

theorem site181 (e : Loaded load a) (h : At a s 761) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩] s (op4983fb03 s) :=
  wrapperAt e.geometry (size os (buffers a)) 761
    ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fb03_eq s h.live) (.nil _)

theorem site182 (e : Loaded load a) (h : At a s 765) :
    Runs a [observe s ⟨.jcc .ne 97, 2⟩] s (op7561 s) :=
  wrapperAt e.geometry (size os (buffers a)) 765
    ⟨.jcc .ne 97, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7561_eq s h.live) (.nil _)

theorem site183 (e : Loaded load a) (h : At a s 767) :
    Runs a [observe s ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩] s (op4901da s) :=
  wrapperAt e.geometry (size os (buffers a)) 767
    ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901da_eq s h.live) (.nil _)

theorem site184 (e : Loaded load a) (h : At a s 770) :
    Runs a [observe s ⟨.movx .zero .q .b .rax (.mem {base := some .r10}), 4⟩] s (op490fb602 s) :=
  wrapperAt e.geometry (size os (buffers a)) 770
    ⟨.movx .zero .q .b .rax (.mem {base := some .r10}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op490fb602_eq s h.live) (.nil _)

theorem site185 (e : Loaded load a) (h : At a s 774) :
    Runs a [observe s ⟨.movx .zero .q .b .rcx (.mem {base := some .r10, disp := 1}), 5⟩] s (op490fb64a01 s) :=
  wrapperAt e.geometry (size os (buffers a)) 774
    ⟨.movx .zero .q .b .rcx (.mem {base := some .r10, disp := 1}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op490fb64a01_eq s h.live) (.nil _)

theorem site186 (e : Loaded load a) (h : At a s 779) :
    Runs a [observe s ⟨.movx .zero .q .b .rdx (.mem {base := some .r10, disp := 2}), 5⟩] s (op490fb65202 s) :=
  wrapperAt e.geometry (size os (buffers a)) 779
    ⟨.movx .zero .q .b .rdx (.mem {base := some .r10, disp := 2}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op490fb65202_eq s h.live) (.nil _)

theorem site187 (e : Loaded load a) (h : At a s 784) :
    Runs a [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 96}) (.reg .rax), 4⟩] s (op88442460 s) :=
  wrapperAt e.geometry (size os (buffers a)) 784
    ⟨.mov .b (.mem {base := some .rsp, disp := 96}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op88442460_eq s h.live) (.nil _)

theorem site188 (e : Loaded load a) (h : At a s 788) :
    Runs a [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 97}) (.reg .rcx), 4⟩] s (op884c2461 s) :=
  wrapperAt e.geometry (size os (buffers a)) 788
    ⟨.mov .b (.mem {base := some .rsp, disp := 97}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op884c2461_eq s h.live) (.nil _)

theorem site189 (e : Loaded load a) (h : At a s 792) :
    Runs a [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 98}) (.reg .rdx), 4⟩] s (op88542462 s) :=
  wrapperAt e.geometry (size os (buffers a)) 792
    ⟨.mov .b (.mem {base := some .rsp, disp := 98}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op88542462_eq s h.live) (.nil _)

theorem site190 (e : Loaded load a) (h : At a s 796) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩] s (op4c895c2468 s) :=
  wrapperAt e.geometry (size os (buffers a)) 796
    ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c895c2468_eq s h.live) (.nil _)

theorem site191 (e : Loaded load a) (h : At a s 801) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩] s (op488d7c2460 s) :=
  wrapperAt e.geometry (size os (buffers a)) 801
    ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7c2460_eq s h.live) (.nil _)

theorem site192 (e : Loaded load a) (h : At a s 806) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩] s (op488d742468 s) :=
  wrapperAt e.geometry (size os (buffers a)) 806
    ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742468_eq s h.live) (.nil _)

theorem site193 (e : Loaded load a) (h : At a s 811) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩] s (op488d542470 s) :=
  wrapperAt e.geometry (size os (buffers a)) 811
    ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542470_eq s h.live) (.nil _)

theorem site194 (e : Loaded load a) (h : At a s 816)
    (h1 : canonical (s.rip+5+(-885)) = true) :
    Runs a [observe s ⟨.call (.rel (-885)), 5⟩] s (ope88bfcffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 816
    ⟨.call (.rel (-885)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope88bfcffff_eq s h.live h1) (.nil _)

theorem site195 (e : Loaded load a) (h : At a s 821) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 821
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site196 (e : Loaded load a) (h : At a s 824) :
    Runs a [observe s ⟨.jcc .ne 38, 2⟩] s (op7526 s) :=
  wrapperAt e.geometry (size os (buffers a)) 824
    ⟨.jcc .ne 38, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7526_eq s h.live) (.nil _)

theorem site197 (e : Loaded load a) (h : At a s 826) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 6⟩] s (op48837c247000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 826
    ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48837c247000_eq s h.live) (.nil _)

theorem site198 (e : Loaded load a) (h : At a s 832) :
    Runs a [observe s ⟨.jcc .e 30, 2⟩] s (op741e s) :=
  wrapperAt e.geometry (size os (buffers a)) 832
    ⟨.jcc .e 30, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op741e_eq s h.live) (.nil _)

theorem site199 (e : Loaded load a) (h : At a s 834) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r13), 3⟩] s (op4c89ed s) :=
  wrapperAt e.geometry (size os (buffers a)) 834
    ⟨.mov .q (.reg .rbp) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ed_eq s h.live) (.nil _)

theorem site200 (e : Loaded load a) (h : At a s 837)
    (h1 : canonical (s.rip+5+(-692)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-692)), 5⟩] s (ope94cfdffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 837
    ⟨.jmp (.rel (-692)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope94cfdffff_eq s h.live h1) (.nil _)

theorem site201 (e : Loaded load a) (h : At a s 842) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩] s (op4c8b442450 s) :=
  wrapperAt e.geometry (size os (buffers a)) 842
    ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b442450_eq s h.live) (.nil _)

theorem site202 (e : Loaded load a) (h : At a s 847) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 88}), 5⟩] s (op4c8b4c2458 s) :=
  wrapperAt e.geometry (size os (buffers a)) 847
    ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 88}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b4c2458_eq s h.live) (.nil _)

theorem site203 (e : Loaded load a) (h : At a s 852) :
    Runs a [observe s ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩] s (op4d85c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 852
    ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d85c0_eq s h.live) (.nil _)

theorem site204 (e : Loaded load a) (h : At a s 855) :
    Runs a [observe s ⟨.jcc .e 7, 2⟩] s (op7407 s) :=
  wrapperAt e.geometry (size os (buffers a)) 855
    ⟨.jcc .e 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7407_eq s h.live) (.nil _)

theorem site205 (e : Loaded load a) (h : At a s 857) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩] s (opb901000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 857
    ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb901000000_eq s h.live) (.nil _)

theorem site206 (e : Loaded load a) (h : At a s 862)
    (h1 : canonical (s.rip+2+(8)) = true) :
    Runs a [observe s ⟨.jmp (.rel 8), 2⟩] s (opeb08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 862
    ⟨.jmp (.rel 8), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb08_eq s h.live h1) (.nil _)

theorem site207 (e : Loaded load a) (h : At a s 864) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 864
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site208 (e : Loaded load a) (h : At a s 866) :
    Runs a [observe s ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩] s (op4531c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 866
    ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4531c0_eq s h.live) (.nil _)

theorem site209 (e : Loaded load a) (h : At a s 869) :
    Runs a [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] s (op4531c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 869
    ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4531c9_eq s h.live) (.nil _)

theorem site210 (e : Loaded load a) (h : At a s 872) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r14}) (.reg .rcx), 3⟩] s (op49890e s) :=
  wrapperAt e.geometry (size os (buffers a)) 872
    ⟨.mov .q (.mem {base := some .r14}) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49890e_eq s h.live) (.nil _)

theorem site211 (e : Loaded load a) (h : At a s 875) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .r8), 4⟩] s (op4d894608 s) :=
  wrapperAt e.geometry (size os (buffers a)) 875
    ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .r8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d894608_eq s h.live) (.nil _)

theorem site212 (e : Loaded load a) (h : At a s 879) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r9), 4⟩] s (op4d894e10 s) :=
  wrapperAt e.geometry (size os (buffers a)) 879
    ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r9), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d894e10_eq s h.live) (.nil _)

theorem site213 (e : Loaded load a) (h : At a s 883) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 883
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site214 (e : Loaded load a) (h : At a s 885) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 1304), 7⟩] s (op4881c418050000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 885
    ⟨.bin .add .q (.reg .rsp) (.imm 1304), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4881c418050000_eq s h.live) (.nil _)

theorem site215 (e : Loaded load a) (h : At a s 892) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (size os (buffers a)) 892
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site216 (e : Loaded load a) (h : At a s 894) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (size os (buffers a)) 894
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site217 (e : Loaded load a) (h : At a s 896) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 896
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site218 (e : Loaded load a) (h : At a s 898) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 898
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site219 (e : Loaded load a) (h : At a s 900) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 900
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site220 (e : Loaded load a) (h : At a s 901) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 901
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site221 (e : Loaded load a) (h : At a s 902)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 902
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.CertExts.X86_64
