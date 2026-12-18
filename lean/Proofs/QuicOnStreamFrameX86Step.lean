import Proofs.QuicOnStreamFrameX86Bytes
namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩] s (op4883ec28 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ec28_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 14) :
    Runs a [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (op4989ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 14
    ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989ff_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩] s (op4989f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 17
    ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989f4_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩] s (op4989d5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989d5_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩] s (op4989ce s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989ce_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 26) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .r12, disp := 16}), 5⟩] s (op498b5c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.mov .q (.reg .rbx) (.mem {base := some .r12, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b5c2410_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 31) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.mem {base := some .r12, disp := 24}), 5⟩] s (op49035c2418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 31
    ⟨.bin .add .q (.reg .rbx) (.mem {base := some .r12, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49035c2418_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe s ⟨.jcc .b 164, 6⟩] s (op0f82a4000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 36
    ⟨.jcc .b 164, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f82a4000000_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 42) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (op4889d8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 42
    ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889d8_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 45) :
    Runs a [observe s ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩] s (op48c1e83e s) :=
  wrapperAt e.geometry (size os (buffers a)) 45
    ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e83e_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 49) :
    Runs a [observe s ⟨.jcc .ne 151, 6⟩] s (op0f8597000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 49
    ⟨.jcc .ne 151, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8597000000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 55) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩] s (op4c89f2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 55
    ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89f2_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 58)
    (h1 : canonical (s.rip+5+(-527)) = true) :
    Runs a [observe s ⟨.call (.rel (-527)), 5⟩] s (ope8f1fdffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 58
    ⟨.call (.rel (-527)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8f1fdffff_eq s h.live h1) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 63) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 8}), 4⟩] s (op498b6e08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 63
    ⟨.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b6e08_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩] s (op4885ed s) :=
  wrapperAt e.geometry (size os (buffers a)) 67
    ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885ed_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 70) :
    Runs a [observe s ⟨.jcc .e 145, 6⟩] s (op0f8491000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 70
    ⟨.jcc .e 145, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8491000000_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩] s (op4c01fd s) :=
  wrapperAt e.geometry (size os (buffers a)) 76
    ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01fd_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 79) :
    Runs a [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 256), 8⟩] s (op48f7453000010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 79
    ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 256), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7453000010000_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 87) :
    Runs a [observe s ⟨.jcc .ne 128, 6⟩] s (op0f8580000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 87
    ⟨.jcc .ne 128, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8580000000_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 93) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 40}), 5⟩] s (op498b442428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 93
    ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 40}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b442428_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 98) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩] s (op48895c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 98
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895c2410_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 103) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (op4889442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 103
    ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442418_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (op4889ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 108
    ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889ef_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 111) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩] s (op498b3424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 111
    ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b3424_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 115) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩] s (op4c01fe s) :=
  wrapperAt e.geometry (size os (buffers a)) 115
    ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01fe_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 118) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (op488d542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 118
    ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542410_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 123) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (op4c89f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 123
    ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89f1_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 126)
    (h1 : canonical (s.rip+5+(-291)) = true) :
    Runs a [observe s ⟨.call (.rel (-291)), 5⟩] s (ope8ddfeffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 126
    ⟨.call (.rel (-291)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8ddfeffff_eq s h.live h1) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 131) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .r14}) (.imm 0), 4⟩] s (op49833e00 s) :=
  wrapperAt e.geometry (size os (buffers a)) 131
    ⟨.bin .cmp .q (.mem {base := some .r14}) (.imm 0), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49833e00_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 135) :
    Runs a [observe s ⟨.jcc .ne 84, 2⟩] s (op7554 s) :=
  wrapperAt e.geometry (size os (buffers a)) 135
    ⟨.jcc .ne 84, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7554_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 137) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩] s (op488b8538010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 137
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b8538010000_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 16}), 5⟩] s (op498b542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b542410_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩] s (op4839d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839d0_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe s ⟨.cmov .b .q .rax (.reg .rdx), 4⟩] s (op480f42c2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 152
    ⟨.cmov .b .q .rax (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480f42c2_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rbx), 3⟩] s (op4839d8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 156
    ⟨.bin .cmp .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839d8_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.jcc .ae 60, 2⟩] s (op733c s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.jcc .ae 60, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op733c_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 161) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (op4889442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 161
    ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442408_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 166) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩] s (op4829d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 166
    ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829d0_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 169) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .r12, disp := 32}), 5⟩] s (op4903442420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 169
    ⟨.bin .add .q (.reg .rax) (.mem {base := some .r12, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4903442420_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 174) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (op4889442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 174
    ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442418_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 179) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩] s (op498b4608 s) :=
  wrapperAt e.geometry (size os (buffers a)) 179
    ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b4608_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 183) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (op48890424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 183
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48890424_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 187) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 187
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 190) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩] s (op4889e6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 190
    ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e6_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 193) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩] s (op4c89ea s) :=
  wrapperAt e.geometry (size os (buffers a)) 193
    ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ea_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩] s (op4c89f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 196
    ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89f1_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 199)
    (h1 : canonical (s.rip+5+(36)) = true) :
    Runs a [observe s ⟨.call (.rel 36), 5⟩] s (ope824000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 199
    ⟨.call (.rel 36), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope824000000_eq s h.live h1) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 204)
    (h1 : canonical (s.rip+2+(15)) = true) :
    Runs a [observe s ⟨.jmp (.rel 15), 2⟩] s (opeb0f s) :=
  wrapperAt e.geometry (size os (buffers a)) 204
    ⟨.jmp (.rel 15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb0f_eq s h.live h1) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 206) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r14}) (.imm 3), 7⟩] s (op49c70603000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 206
    ⟨.mov .q (.mem {base := some .r14}) (.imm 3), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49c70603000000_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 213) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 0), 8⟩] s (op49c7460800000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 213
    ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49c7460800000000_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 221) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 221
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 223) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 223
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 227) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (size os (buffers a)) 227
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 229) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (size os (buffers a)) 229
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 231
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 233) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 233
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 235) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 235
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 236) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 236
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 237)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 237
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnStreamFrame.X86_64
