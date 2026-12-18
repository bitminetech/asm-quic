import Proofs.QuicDerTimeX86Bytes
namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩] s (op4883ec48 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ec48_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 14) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩] s (op4889542440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 14
    ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889542440_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 19) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi}), 3⟩] s (op4c8b2e s) :=
  wrapperAt e.geometry (size os (buffers a)) 19
    ⟨.mov .q (.reg .r13) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b2e_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 22) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op488b4608 s) :=
  wrapperAt e.geometry (size os (buffers a)) 22
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4608_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩] s (op488b5610 s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5610_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.lea .q .rbx {base := some .rdi, index := some .rax}, 4⟩] s (op488d1c07 s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.lea .q .rbx {base := some .rdi, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d1c07_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 34) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩] s (op4829c2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 34
    ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829c2_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 37) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩] s (op4983fd17 s) :=
  wrapperAt e.geometry (size os (buffers a)) 37
    ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fd17_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 41) :
    Runs a [observe s ⟨.jcc .e 27, 2⟩] s (op741b s) :=
  wrapperAt e.geometry (size os (buffers a)) 41
    ⟨.jcc .e 27, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op741b_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 43) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.imm 24), 4⟩] s (op4983fd18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 43
    ⟨.bin .cmp .q (.reg .r13) (.imm 24), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fd18_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 47) :
    Runs a [observe s ⟨.jcc .ne 470, 6⟩] s (op0f85d6010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 47
    ⟨.jcc .ne 470, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85d6010000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 15), 4⟩] s (op4883fa0f s) :=
  wrapperAt e.geometry (size os (buffers a)) 53
    ⟨.bin .cmp .q (.reg .rdx) (.imm 15), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fa0f_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 57) :
    Runs a [observe s ⟨.jcc .ne 460, 6⟩] s (op0f85cc010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 57
    ⟨.jcc .ne 460, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85cc010000_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 63) :
    Runs a [observe s ⟨.mov .d (.reg .rbp) (.imm 4), 5⟩] s (opbd04000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 63
    ⟨.mov .d (.reg .rbp) (.imm 4), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opbd04000000_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 68)
    (h1 : canonical (s.rip+2+(15)) = true) :
    Runs a [observe s ⟨.jmp (.rel 15), 2⟩] s (opeb0f s) :=
  wrapperAt e.geometry (size os (buffers a)) 68
    ⟨.jmp (.rel 15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb0f_eq s h.live h1) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 70) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 13), 4⟩] s (op4883fa0d s) :=
  wrapperAt e.geometry (size os (buffers a)) 70
    ⟨.bin .cmp .q (.reg .rdx) (.imm 13), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fa0d_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 74) :
    Runs a [observe s ⟨.jcc .ne 443, 6⟩] s (op0f85bb010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 74
    ⟨.jcc .ne 443, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85bb010000_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe s ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩] s (opbd02000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 80
    ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opbd02000000_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 85) :
    Runs a [observe s ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .rdx, disp := (-1)}) (.imm 90), 5⟩] s (op807c13ff5a s) :=
  wrapperAt e.geometry (size os (buffers a)) 85
    ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .rdx, disp := (-1)}) (.imm 90), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op807c13ff5a_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 90) :
    Runs a [observe s ⟨.jcc .ne 427, 6⟩] s (op0f85ab010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.jcc .ne 427, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85ab010000_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe s ⟨.lea .q .r12 {base := some .rsp, disp := 16}, 5⟩] s (op4c8d642410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 96
    ⟨.lea .q .r12 {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8d642410_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 101) :
    Runs a [observe s ⟨.mov .w (.reg .rax) (.mem {base := some .rbx}), 3⟩] s (op668b03 s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.mov .w (.reg .rax) (.mem {base := some .rbx}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op668b03_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe s ⟨.mov .w (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (op6689442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 104
    ⟨.mov .w (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op6689442408_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 109) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 4), 4⟩] s (op4883fd04 s) :=
  wrapperAt e.geometry (size os (buffers a)) 109
    ⟨.bin .cmp .q (.reg .rbp) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fd04_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 113) :
    Runs a [observe s ⟨.jcc .ne 9, 2⟩] s (op7509 s) :=
  wrapperAt e.geometry (size os (buffers a)) 113
    ⟨.jcc .ne 9, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7509_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 115) :
    Runs a [observe s ⟨.mov .w (.reg .rax) (.mem {base := some .rbx, disp := 2}), 4⟩] s (op668b4302 s) :=
  wrapperAt e.geometry (size os (buffers a)) 115
    ⟨.mov .w (.reg .rax) (.mem {base := some .rbx, disp := 2}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op668b4302_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 119) :
    Runs a [observe s ⟨.mov .w (.mem {base := some .rsp, disp := 10}) (.reg .rax), 5⟩] s (op668944240a s) :=
  wrapperAt e.geometry (size os (buffers a)) 119
    ⟨.mov .w (.mem {base := some .rsp, disp := 10}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op668944240a_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩] s (op48892c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 124
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48892c24_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 8}, 5⟩] s (op488d7c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.lea .q .rdi {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7c2408_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 133) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩] s (op4889e6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 133
    ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e6_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩] s (op4c89e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 136
    ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e2_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 139)
    (h1 : canonical (s.rip+5+(-208)) = true) :
    Runs a [observe s ⟨.call (.rel (-208)), 5⟩] s (ope830ffffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 139
    ⟨.call (.rel (-208)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope830ffffff_eq s h.live h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩] s (op4801eb s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801eb_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 147) :
    Runs a [observe s ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩] s (opbd02000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 147
    ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opbd02000000_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe s ⟨.bin .add .q (.reg .r12) (.imm 8), 4⟩] s (op4983c408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 152
    ⟨.bin .add .q (.reg .r12) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983c408_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe s ⟨.lea .q .rax {base := some .rsp, disp := 64}, 5⟩] s (op488d442440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 156
    ⟨.lea .q .rax {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d442440_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 161) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩] s (op4939c4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 161
    ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4939c4_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe s ⟨.jcc .ne (-65), 2⟩] s (op75bf s) :=
  wrapperAt e.geometry (size os (buffers a)) 164
    ⟨.jcc .ne (-65), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op75bf_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 166) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 16}), 5⟩] s (op488b6c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 166
    ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b6c2410_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 171) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩] s (op4883fdff s) :=
  wrapperAt e.geometry (size os (buffers a)) 171
    ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fdff_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 175) :
    Runs a [observe s ⟨.jcc .e 342, 6⟩] s (op0f8456010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 175
    ⟨.jcc .e 342, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8456010000_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 181) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩] s (op4983fd17 s) :=
  wrapperAt e.geometry (size os (buffers a)) 181
    ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fd17_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 185) :
    Runs a [observe s ⟨.jcc .ne 17, 2⟩] s (op7511 s) :=
  wrapperAt e.geometry (size os (buffers a)) 185
    ⟨.jcc .ne 17, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7511_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 187) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 50), 4⟩] s (op4883fd32 s) :=
  wrapperAt e.geometry (size os (buffers a)) 187
    ⟨.bin .cmp .q (.reg .rbp) (.imm 50), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fd32_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 191) :
    Runs a [observe s ⟨.jcc .ae 4, 2⟩] s (op7304 s) :=
  wrapperAt e.geometry (size os (buffers a)) 191
    ⟨.jcc .ae 4, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7304_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 193) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 100), 4⟩] s (op4883c564 s) :=
  wrapperAt e.geometry (size os (buffers a)) 193
    ⟨.bin .add .q (.reg .rbp) (.imm 100), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c564_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 197) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 1900), 7⟩] s (op4881c56c070000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 197
    ⟨.bin .add .q (.reg .rbp) (.imm 1900), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4881c56c070000_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe s ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩] s (op4885ed s) :=
  wrapperAt e.geometry (size os (buffers a)) 204
    ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885ed_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 207) :
    Runs a [observe s ⟨.jcc .e 310, 6⟩] s (op0f8436010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 207
    ⟨.jcc .e 310, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8436010000_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 213) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op4c8b642418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 213
    ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b642418_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 218) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op4c8b6c2420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 218
    ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 32}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6c2420_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 223) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r12, disp := (-1)}, 5⟩] s (op498d4424ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 223
    ⟨.lea .q .rax {base := some .r12, disp := (-1)}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d4424ff_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 228) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 11), 4⟩] s (op4883f80b s) :=
  wrapperAt e.geometry (size os (buffers a)) 228
    ⟨.bin .cmp .q (.reg .rax) (.imm 11), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f80b_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe s ⟨.jcc .a 285, 6⟩] s (op0f871d010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 232
    ⟨.jcc .a 285, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f871d010000_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 238) :
    Runs a [observe s ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩] s (op4d85ed s) :=
  wrapperAt e.geometry (size os (buffers a)) 238
    ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d85ed_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 241) :
    Runs a [observe s ⟨.jcc .e 276, 6⟩] s (op0f8414010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 241
    ⟨.jcc .e 276, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f8414010000_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 247) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩] s (op4983fc02 s) :=
  wrapperAt e.geometry (size os (buffers a)) 247
    ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fc02_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 251) :
    Runs a [observe s ⟨.jcc .e 18, 2⟩] s (op7412 s) :=
  wrapperAt e.geometry (size os (buffers a)) 251
    ⟨.jcc .e 18, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7412_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 253) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (op4c89e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 253
    ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e0_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 256) :
    Runs a [observe s ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩] s (op48c1e803 s) :=
  wrapperAt e.geometry (size os (buffers a)) 256
    ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e803_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 260) :
    Runs a [observe s ⟨.bin .xor .q (.reg .rax) (.reg .r12), 3⟩] s (op4c31e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 260
    ⟨.bin .xor .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c31e0_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 263) :
    Runs a [observe s ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩] s (op83e001 s) :=
  wrapperAt e.geometry (size os (buffers a)) 263
    ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op83e001_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 266) :
    Runs a [observe s ⟨.bin .add .d (.reg .rax) (.imm 30), 3⟩] s (op83c01e s) :=
  wrapperAt e.geometry (size os (buffers a)) 266
    ⟨.bin .add .d (.reg .rax) (.imm 30), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op83c01e_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 269)
    (h1 : canonical (s.rip+2+(34)) = true) :
    Runs a [observe s ⟨.jmp (.rel 34), 2⟩] s (opeb22 s) :=
  wrapperAt e.geometry (size os (buffers a)) 269
    ⟨.jmp (.rel 34), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb22_eq s h.live h1) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 271) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩] s (op4889e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 271
    ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e8_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 274) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 274
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 276) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩] s (opb964000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 276
    ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb964000000_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 281)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    Runs a [observe s ⟨.muldiv .div .q (.reg .rcx), 3⟩] s (op48f7f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 281
    ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7f1_eq s h.live h1) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 284) :
    Runs a [observe s ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩] s (op4885d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 284
    ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885d2_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 287) :
    Runs a [observe s ⟨.cmov .ne .q .rax (.reg .rbp), 4⟩] s (op480f45c5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 287
    ⟨.cmov .ne .q .rax (.reg .rbp), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480f45c5_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 291) :
    Runs a [observe s ⟨.bin .test .d (.reg .rax) (.imm 3), 5⟩] s (opa903000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 291
    ⟨.bin .test .d (.reg .rax) (.imm 3), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opa903000000_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 296) :
    Runs a [observe s ⟨.setcc .e (.reg .rax), 3⟩] s (op0f94c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 296
    ⟨.setcc .e (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f94c0_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 299) :
    Runs a [observe s ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩] s (op0fb6c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 299
    ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0fb6c0_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 302) :
    Runs a [observe s ⟨.bin .add .d (.reg .rax) (.imm 28), 3⟩] s (op83c01c s) :=
  wrapperAt e.geometry (size os (buffers a)) 302
    ⟨.bin .add .d (.reg .rax) (.imm 28), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op83c01c_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 305) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩] s (op4939c5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 305
    ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4939c5_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 308) :
    Runs a [observe s ⟨.jcc .a 209, 6⟩] s (op0f87d1000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 308
    ⟨.jcc .a 209, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f87d1000000_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 314) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 314
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 319) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 319
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b542430_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 324) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b4c2438 s) :=
  wrapperAt e.geometry (size os (buffers a)) 324
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2438_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 329) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 23), 4⟩] s (op4883f817 s) :=
  wrapperAt e.geometry (size os (buffers a)) 329
    ⟨.bin .cmp .q (.reg .rax) (.imm 23), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f817_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 333) :
    Runs a [observe s ⟨.jcc .a 184, 6⟩] s (op0f87b8000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 333
    ⟨.jcc .a 184, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f87b8000000_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 339) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 59), 4⟩] s (op4883fa3b s) :=
  wrapperAt e.geometry (size os (buffers a)) 339
    ⟨.bin .cmp .q (.reg .rdx) (.imm 59), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883fa3b_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 343) :
    Runs a [observe s ⟨.jcc .a 174, 6⟩] s (op0f87ae000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 343
    ⟨.jcc .a 174, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f87ae000000_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 349) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 59), 4⟩] s (op4883f93b s) :=
  wrapperAt e.geometry (size os (buffers a)) 349
    ⟨.bin .cmp .q (.reg .rcx) (.imm 59), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f93b_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 353) :
    Runs a [observe s ⟨.jcc .a 164, 6⟩] s (op0f87a4000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 353
    ⟨.jcc .a 164, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f87a4000000_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 359) :
    Runs a [observe s ⟨.imulr .q .rax (.reg .rax) (some 3600), 7⟩] s (op4869c0100e0000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 359
    ⟨.imulr .q .rax (.reg .rax) (some 3600), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4869c0100e0000_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 366) :
    Runs a [observe s ⟨.imulr .q .rdx (.reg .rdx) (some 60), 4⟩] s (op486bd23c s) :=
  wrapperAt e.geometry (size os (buffers a)) 366
    ⟨.imulr .q .rdx (.reg .rdx) (some 60), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op486bd23c_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 370) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩] s (op4801d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 370
    ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801d0_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 373) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩] s (op4801c8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 373
    ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801c8_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 376) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (op48890424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 376
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48890424_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 380) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩] s (op4983fc02 s) :=
  wrapperAt e.geometry (size os (buffers a)) 380
    ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4983fc02_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 384) :
    Runs a [observe s ⟨.jcc .a 3, 2⟩] s (op7703 s) :=
  wrapperAt e.geometry (size os (buffers a)) 384
    ⟨.jcc .a 3, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7703_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 386) :
    Runs a [observe s ⟨.un .dec .q (.reg .rbp), 3⟩] s (op48ffcd s) :=
  wrapperAt e.geometry (size os (buffers a)) 386
    ⟨.un .dec .q (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48ffcd_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 389) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩] s (op4889e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 389
    ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e8_eq s h.live) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 392) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 392
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 394) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 400), 5⟩] s (opb990010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 394
    ⟨.mov .d (.reg .rcx) (.imm 400), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb990010000_eq s h.live) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 399)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    Runs a [observe s ⟨.muldiv .div .q (.reg .rcx), 3⟩] s (op48f7f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 399
    ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7f1_eq s h.live h1) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 402) :
    Runs a [observe s ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩] s (op4989c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 402
    ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989c0_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 405) :
    Runs a [observe s ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩] s (op4989d1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 405
    ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989d1_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 408) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r12, disp := 9}, 5⟩] s (op498d442409 s) :=
  wrapperAt e.geometry (size os (buffers a)) 408
    ⟨.lea .q .rax {base := some .r12, disp := 9}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d442409_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 413) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 413
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 415) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 12), 5⟩] s (opb90c000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 415
    ⟨.mov .d (.reg .rcx) (.imm 12), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb90c000000_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 420)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    Runs a [observe s ⟨.muldiv .div .q (.reg .rcx), 3⟩] s (op48f7f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 420
    ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7f1_eq s h.live h1) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 423) :
    Runs a [observe s ⟨.imulr .q .rax (.reg .rdx) (some 153), 7⟩] s (op4869c299000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 423
    ⟨.imulr .q .rax (.reg .rdx) (some 153), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4869c299000000_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 430) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩] s (op4883c002 s) :=
  wrapperAt e.geometry (size os (buffers a)) 430
    ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c002_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 434) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 434
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 436) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 5), 5⟩] s (opb905000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 436
    ⟨.mov .d (.reg .rcx) (.imm 5), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb905000000_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 441)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    Runs a [observe s ⟨.muldiv .div .q (.reg .rcx), 3⟩] s (op48f7f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 441
    ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7f1_eq s h.live h1) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 444) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩] s (op4c01e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 444
    ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01e8_eq s h.live) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 447) :
    Runs a [observe s ⟨.un .dec .q (.reg .rax), 3⟩] s (op48ffc8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 447
    ⟨.un .dec .q (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48ffc8_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 450) :
    Runs a [observe s ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩] s (op4989c2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 450
    ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989c2_eq s h.live) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 453) :
    Runs a [observe s ⟨.imulr .q .r11 (.reg .r9) (some 365), 7⟩] s (op4d69d96d010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 453
    ⟨.imulr .q .r11 (.reg .r9) (some 365), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d69d96d010000_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 460) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩] s (op4c89c8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 460
    ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c8_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 463) :
    Runs a [observe s ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩] s (op48c1e802 s) :=
  wrapperAt e.geometry (size os (buffers a)) 463
    ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e802_eq s h.live) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 467) :
    Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩] s (op4901c3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 467
    ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901c3_eq s h.live) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 470) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩] s (op4c89c8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 470
    ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89c8_eq s h.live) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 473) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (op31d2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 473
    ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31d2_eq s h.live) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 475) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩] s (opb964000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 475
    ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb964000000_eq s h.live) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 480)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    Runs a [observe s ⟨.muldiv .div .q (.reg .rcx), 3⟩] s (op48f7f1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 480
    ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7f1_eq s h.live h1) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 483) :
    Runs a [observe s ⟨.bin .sub .q (.reg .r11) (.reg .rax), 3⟩] s (op4929c3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 483
    ⟨.bin .sub .q (.reg .r11) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4929c3_eq s h.live) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 486) :
    Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩] s (op4d01d3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 486
    ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d01d3_eq s h.live) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 489) :
    Runs a [observe s ⟨.imulr .q .rax (.reg .r8) (some 146097), 7⟩] s (op4969c0b13a0200 s) :=
  wrapperAt e.geometry (size os (buffers a)) 489
    ⟨.imulr .q .rax (.reg .r8) (some 146097), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4969c0b13a0200_eq s h.live) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 496) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩] s (op4c01d8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 496
    ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01d8_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 499) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.imm 719468), 6⟩] s (op482d6cfa0a00 s) :=
  wrapperAt e.geometry (size os (buffers a)) 499
    ⟨.bin .sub .q (.reg .rax) (.imm 719468), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op482d6cfa0a00_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 505) :
    Runs a [observe s ⟨.imulr .q .rax (.reg .rax) (some 86400), 7⟩] s (op4869c080510100 s) :=
  wrapperAt e.geometry (size os (buffers a)) 505
    ⟨.imulr .q .rax (.reg .rax) (some 86400), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4869c080510100_eq s h.live) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 512) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (op48030424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 512
    ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48030424_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 516) :
    Runs a [observe s ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩] s (opb901000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 516
    ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb901000000_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 521)
    (h1 : canonical (s.rip+2+(4)) = true) :
    Runs a [observe s ⟨.jmp (.rel 4), 2⟩] s (opeb04 s) :=
  wrapperAt e.geometry (size os (buffers a)) 521
    ⟨.jmp (.rel 4), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb04_eq s h.live h1) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 523) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 523
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 525) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 525
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 527) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
  wrapperAt e.geometry (size os (buffers a)) 527
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site137 (e : Loaded load a) (h : At a s 532) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩] s (op48890a s) :=
  wrapperAt e.geometry (size os (buffers a)) 532
    ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48890a_eq s h.live) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 535) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rax), 4⟩] s (op48894208 s) :=
  wrapperAt e.geometry (size os (buffers a)) 535
    ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894208_eq s h.live) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 539) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 539
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 541) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩] s (op4883c448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 541
    ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c448_eq s h.live) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 545) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (size os (buffers a)) 545
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 547) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (size os (buffers a)) 547
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 549) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 549
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 551) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 551
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 553) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 553
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 554) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 554
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site147 (e : Loaded load a) (h : At a s 555)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 555
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.DerTime.X86_64
