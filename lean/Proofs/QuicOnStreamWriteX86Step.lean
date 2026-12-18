import Proofs.QuicOnStreamWriteX86Bytes
namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩] s (op4883ec28 s) :=
  wrapperAt e.geometry (size os (buffers a)) 6
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ec28_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 10) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩] s (op4989f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989f5_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩] s (op48893c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 13
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48893c24_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩] s (op488d7710 s) :=
  wrapperAt e.geometry (size os (buffers a)) 17
    ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7710_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 21) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩] s (op4c89ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 21
    ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ef_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 24) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (op488d542408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 24
    ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542408_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 29)
    (h1 : canonical (s.rip+5+(-46626)) = true) :
    Runs a [observe s ⟨.call (.rel (-46626)), 5⟩] s (ope8de49ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 29
    ⟨.call (.rel (-46626)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8de49ffff_eq s h.live h1) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 34) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 34
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442408_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 39) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 39
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 42) :
    Runs a [observe s ⟨.jcc .e 229, 6⟩] s (op0f84e5000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 42
    ⟨.jcc .e 229, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f84e5000000_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe s ⟨.lea .q .rbp {base := some .r13, index := some .rax}, 5⟩] s (op498d6c0500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 48
    ⟨.lea .q .rbp {base := some .r13, index := some .rax}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d6c0500_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2064), 8⟩] s (op48f7453010080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 53
    ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2064), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7453010080000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 61) :
    Runs a [observe s ⟨.jcc .ne 210, 6⟩] s (op0f85d2000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 61
    ⟨.jcc .ne 210, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f85d2000000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 67
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 71) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩] s (op488b4118 s) :=
  wrapperAt e.geometry (size os (buffers a)) 71
    ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4118_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 75) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩] s (op4889c3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 75
    ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889c3_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 78) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 78
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 81) :
    Runs a [observe s ⟨.jcc .e 190, 6⟩] s (op0f84be000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 81
    ⟨.jcc .e 190, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f84be000000_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 87) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 96}), 4⟩] s (op488b4d60 s) :=
  wrapperAt e.geometry (size os (buffers a)) 87
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 96}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4d60_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 91) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.imm 4611686018427387903), 10⟩] s (op48baffffffffffffff3f s) :=
  wrapperAt e.geometry (size os (buffers a)) 91
    ⟨.mov .q (.reg .rdx) (.imm 4611686018427387903), 10⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48baffffffffffffff3f_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 101) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩] s (op4829ca s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4829ca_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩] s (op4839d0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 104
    ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839d0_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 107) :
    Runs a [observe s ⟨.jcc .a 140, 6⟩] s (op0f878c000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 107
    ⟨.jcc .a 140, 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op0f878c000000_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 113) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩] s (op482b4d58 s) :=
  wrapperAt e.geometry (size os (buffers a)) 113
    ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op482b4d58_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 117) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩] s (op4801c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 117
    ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801c1_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 144}), 7⟩] s (op498b9590000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 120
    ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 144}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b9590000000_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 127) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4839d1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 127
    ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4839d1_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 130) :
    Runs a [observe s ⟨.jcc .a 121, 2⟩] s (op7779 s) :=
  wrapperAt e.geometry (size os (buffers a)) 130
    ⟨.jcc .a 121, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7779_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩] s (op488d7810 s) :=
  wrapperAt e.geometry (size os (buffers a)) 132
    ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7810_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩] s (op48897c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 136
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48897c2410_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 141) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩] s (op4c89ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 141
    ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ef_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩] s (op488d742410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742410_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩] s (op488d542418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542418_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 154)
    (h1 : canonical (s.rip+5+(-47951)) = true) :
    Runs a [observe s ⟨.call (.rel (-47951)), 5⟩] s (ope8b144ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 154
    ⟨.call (.rel (-47951)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8b144ffff_eq s h.live h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op488b442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442418_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 164) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 164
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 167) :
    Runs a [observe s ⟨.jcc .e 84, 2⟩] s (op7454 s) :=
  wrapperAt e.geometry (size os (buffers a)) 167
    ⟨.jcc .e 84, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7454_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 169) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (op4989c4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 169
    ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989c4_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r13, index := some .r12}, 5⟩] s (op4b8d442500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 172
    ⟨.lea .q .rax {base := some .r13, index := some .r12}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4b8d442500_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 177) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩] s (op48c70000000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 177
    ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c70000000000_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 184) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rbx), 4⟩] s (op48895808 s) :=
  wrapperAt e.geometry (size os (buffers a)) 184
    ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rbx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895808_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩] s (op488d7810 s) :=
  wrapperAt e.geometry (size os (buffers a)) 188
    ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7810_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩] s (op488b3424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 192
    ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b3424_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 196) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩] s (op4883c620 s) :=
  wrapperAt e.geometry (size os (buffers a)) 196
    ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c620_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 200) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩] s (op48895c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 200
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895c2410_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 205) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (op488d542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 205
    ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542410_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 210)
    (h1 : canonical (s.rip+5+(-48119)) = true) :
    Runs a [observe s ⟨.call (.rel (-48119)), 5⟩] s (ope80944ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 210
    ⟨.call (.rel (-48119)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope80944ffff_eq s h.live h1) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 215) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 80}), 4⟩] s (op488b4550 s) :=
  wrapperAt e.geometry (size os (buffers a)) 215
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 80}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4550_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 219) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 219
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 222) :
    Runs a [observe s ⟨.jcc .e 7, 2⟩] s (op7407 s) :=
  wrapperAt e.geometry (size os (buffers a)) 222
    ⟨.jcc .e 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7407_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 224) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, index := some .rax}) (.reg .r12), 5⟩] s (op4d89640500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 224
    ⟨.mov .q (.mem {base := some .r13, index := some .rax}) (.reg .r12), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4d89640500_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 229)
    (h1 : canonical (s.rip+2+(12)) = true) :
    Runs a [observe s ⟨.jmp (.rel 12), 2⟩] s (opeb0c s) :=
  wrapperAt e.geometry (size os (buffers a)) 229
    ⟨.jmp (.rel 12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb0c_eq s h.live h1) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .r12), 4⟩] s (op4c896548 s) :=
  wrapperAt e.geometry (size os (buffers a)) 231
    ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .r12), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896548_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 235) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩] s (op488b4560 s) :=
  wrapperAt e.geometry (size os (buffers a)) 235
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4560_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 239) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 88}) (.reg .rax), 4⟩] s (op48894558 s) :=
  wrapperAt e.geometry (size os (buffers a)) 239
    ⟨.mov .q (.mem {base := some .rbp, disp := 88}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894558_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 243) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .r12), 4⟩] s (op4c896550 s) :=
  wrapperAt e.geometry (size os (buffers a)) 243
    ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .r12), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896550_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 247) :
    Runs a [observe s ⟨.bin .add .q (.mem {base := some .rbp, disp := 96}) (.reg .rbx), 4⟩] s (op48015d60 s) :=
  wrapperAt e.geometry (size os (buffers a)) 247
    ⟨.bin .add .q (.mem {base := some .rbp, disp := 96}) (.reg .rbx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48015d60_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 251)
    (h1 : canonical (s.rip+2+(24)) = true) :
    Runs a [observe s ⟨.jmp (.rel 24), 2⟩] s (opeb18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 251
    ⟨.jmp (.rel 24), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb18_eq s h.live h1) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 253) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩] s (op48c7042400000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 253
    ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c7042400000000_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 261) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (op488d742408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 261
    ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742408_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 266) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩] s (op4889e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 266
    ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e2_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 269) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩] s (op4c89ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 269
    ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89ef_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 272)
    (h1 : canonical (s.rip+5+(155)) = true) :
    Runs a [observe s ⟨.call (.rel 155), 5⟩] s (ope89b000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 272
    ⟨.call (.rel 155), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope89b000000_eq s h.live h1) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 277) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 277
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 279) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 279
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 283) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 283
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 285) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 285
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 287) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 287
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 288
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 289)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 289
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnStreamWrite.X86_64
