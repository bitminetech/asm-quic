import Proofs.QuicPeerStreamX86Bytes
namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩] s (op4989d5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 17
    ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989d5_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (op488b1e s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b1e_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbx), 4⟩] s (op48891c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48891c24_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 27) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4801fb s) :=
  wrapperAt e.geometry (size os (buffers a)) 27
    ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801fb_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op488b6e08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b6e08_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 34) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 34
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 36) :
    Runs a [observe s ⟨.bin .test .b (.reg .rbp) (.imm 2), 4⟩] s (op40f6c502 s) :=
  wrapperAt e.geometry (size os (buffers a)) 36
    ⟨.bin .test .b (.reg .rbp) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op40f6c502_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe s ⟨.jcc .ne 70, 2⟩] s (op7546 s) :=
  wrapperAt e.geometry (size os (buffers a)) 40
    ⟨.jcc .ne 70, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7546_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 42) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩] s (op488d5608 s) :=
  wrapperAt e.geometry (size os (buffers a)) 42
    ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d5608_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 46) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 2184}, 7⟩] s (op488db388080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 46
    ⟨.lea .q .rsi {base := some .rbx, disp := 2184}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488db388080000_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 8}, 5⟩] s (op488d4c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 53
    ⟨.lea .q .rcx {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d4c2408_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 58)
    (h1 : canonical (s.rip+5+(-2127)) = true) :
    Runs a [observe s ⟨.call (.rel (-2127)), 5⟩] s (ope8b1f7ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 58
    ⟨.call (.rel (-2127)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8b1f7ffff_eq s h.live h1) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 63) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b4c2408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 63
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4c2408_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 68) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩] s (op4883f9ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 68
    ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883f9ff_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe s ⟨.jcc .ne 139, 6⟩] s (op0f858b000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 72
    ⟨.jcc .ne 139, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f858b000000_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 78) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 78
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩] s (op4989ec s) :=
  wrapperAt e.geometry (size os (buffers a)) 80
    ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989ec_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 83) :
    Runs a [observe s ⟨.shift .shr .q (.reg .r12) (.imm8 2), 4⟩] s (op49c1ec02 s) :=
  wrapperAt e.geometry (size os (buffers a)) 83
    ⟨.shift .shr .q (.reg .r12) (.imm8 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49c1ec02_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 87) :
    Runs a [observe s ⟨.bin .and .d (.reg .rbp) (.imm 1), 3⟩] s (op83e501 s) :=
  wrapperAt e.geometry (size os (buffers a)) 87
    ⟨.bin .and .d (.reg .rbp) (.imm 1), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op83e501_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 90) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.mem {base := some .rbx, disp := 16}), 4⟩] s (op483b6b10 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.bin .cmp .q (.reg .rbp) (.mem {base := some .rbx, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op483b6b10_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 94) :
    Runs a [observe s ⟨.jcc .ne 23, 2⟩] s (op7517 s) :=
  wrapperAt e.geometry (size os (buffers a)) 94
    ⟨.jcc .ne 23, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7517_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2152}), 7⟩] s (op4c3ba368080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 96
    ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2152}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c3ba368080000_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 103) :
    Runs a [observe s ⟨.jcc .b 112, 2⟩] s (op7270 s) :=
  wrapperAt e.geometry (size os (buffers a)) 103
    ⟨.jcc .b 112, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7270_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 105) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 5), 5⟩] s (opb805000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 105
    ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb805000000_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 110)
    (h1 : canonical (s.rip+2+(105)) = true) :
    Runs a [observe s ⟨.jmp (.rel 105), 2⟩] s (opeb69 s) :=
  wrapperAt e.geometry (size os (buffers a)) 110
    ⟨.jmp (.rel 105), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb69_eq s h.live h1) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 4), 5⟩] s (opb804000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 112
    ⟨.mov .d (.reg .rax) (.imm 4), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb804000000_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 117)
    (h1 : canonical (s.rip+2+(98)) = true) :
    Runs a [observe s ⟨.jmp (.rel 98), 2⟩] s (opeb62 s) :=
  wrapperAt e.geometry (size os (buffers a)) 117
    ⟨.jmp (.rel 98), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb62_eq s h.live h1) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 119) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2168}), 7⟩] s (op4c3ba378080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 119
    ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2168}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c3ba378080000_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 126) :
    Runs a [observe s ⟨.jcc .ae (-16), 2⟩] s (op73f0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 126
    ⟨.jcc .ae (-16), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op73f0_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, disp := 2160}), 7⟩] s (op4c8bb370080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, disp := 2160}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8bb370080000_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 135) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩] s (op4d39f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 135
    ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39f4_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 138) :
    Runs a [observe s ⟨.jcc .b 77, 2⟩] s (op724d s) :=
  wrapperAt e.geometry (size os (buffers a)) 138
    ⟨.jcc .b 77, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op724d_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.lea .q .rax {base := some .rbp, index := some .r14, scale := .s4}, 5⟩] s (op4a8d44b500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 140
    ⟨.lea .q .rax {base := some .rbp, index := some .r14, scale := .s4}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4a8d44b500_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 145) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (op4889442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 145
    ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442408_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 150) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩] s (op48c744241000000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 150
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c744241000000000_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 162) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩] s (op4889e6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 162
    ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e6_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 165)
    (h1 : canonical (s.rip+5+(-2810)) = true) :
    Runs a [observe s ⟨.call (.rel (-2810)), 5⟩] s (ope806f5ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 165
    ⟨.call (.rel (-2810)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope806f5ffff_eq s h.live h1) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 170) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 170
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 173) :
    Runs a [observe s ⟨.jcc .ne 35, 2⟩] s (op7523 s) :=
  wrapperAt e.geometry (size os (buffers a)) 173
    ⟨.jcc .ne 35, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7523_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 175) :
    Runs a [observe s ⟨.un .inc .q (.reg .r14), 3⟩] s (op49ffc6 s) :=
  wrapperAt e.geometry (size os (buffers a)) 175
    ⟨.un .inc .q (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49ffc6_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 178) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2160}) (.reg .r14), 7⟩] s (op4c89b370080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 178
    ⟨.mov .q (.mem {base := some .rbx, disp := 2160}) (.reg .r14), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89b370080000_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 185) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩] s (op4d39f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 185
    ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d39f4_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe s ⟨.jcc .ae (-50), 2⟩] s (op73ce s) :=
  wrapperAt e.geometry (size os (buffers a)) 188
    ⟨.jcc .ae (-50), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op73ce_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 190) :
    Runs a [observe s ⟨.imulr .q .rcx (.mem {base := some .rbx, disp := 2184}) (some 352), 11⟩] s (op48698b8808000060010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 190
    ⟨.imulr .q .rcx (.mem {base := some .rbx, disp := 2184}) (some 352), 11⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48698b8808000060010000_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 201) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r15, disp := 928}), 7⟩] s (op49038fa0030000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 201
    ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r15, disp := 928}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49038fa0030000_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 208)
    (h1 : canonical (s.rip+2+(7)) = true) :
    Runs a [observe s ⟨.jmp (.rel 7), 2⟩] s (opeb07 s) :=
  wrapperAt e.geometry (size os (buffers a)) 208
    ⟨.jmp (.rel 7), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb07_eq s h.live h1) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 210) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (opb801000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 210
    ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb801000000_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 215) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] s (op31c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 215
    ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c9_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 217) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩] s (op49894500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 217
    ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49894500_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 221) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rcx), 4⟩] s (op49894d08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 221
    ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49894d08_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 225) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 225
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 227) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 227
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (size os (buffers a)) 231
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 233) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (size os (buffers a)) 233
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 235) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 235
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 237) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 237
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 239) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 239
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 240) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 240
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 241)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 241
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.PeerStream.X86_64
