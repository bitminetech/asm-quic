import Proofs.QuicRecordSentX86Bytes
namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4889fb s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889fb_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4889f5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 13
    ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889f5_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rbp}), 4⟩] s (op4c8b6500 s) :=
  wrapperAt e.geometry (size os (buffers a)) 16
    ⟨.mov .q (.reg .r12) (.mem {base := some .rbp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6500_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩] s (op4901dc s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4901dc_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (op4c89e7 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e7_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .r12, disp := 2216}, 8⟩] s (op498db424a8080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.lea .q .rsi {base := some .r12, disp := 2216}, 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498db424a8080000_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 34) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (op488d542408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 34
    ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542408_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 39)
    (h1 : canonical (s.rip+5+(-92)) = true) :
    Runs a [observe s ⟨.call (.rel (-92)), 5⟩] s (ope8a4ffffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 39
    ⟨.call (.rel (-92)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8a4ffffff_eq s h.live h1) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 44
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442408_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 49) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩] s (op4801d8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 49
    ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801d8_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2216}), 8⟩] s (op498b8c24a8080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 52
    ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2216}), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b8c24a8080000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩] s (op4883c101 s) :=
  wrapperAt e.geometry (size os (buffers a)) 60
    ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c101_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 2216}) (.reg .rcx), 8⟩] s (op49898c24a8080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 64
    ⟨.mov .q (.mem {base := some .r12, disp := 2216}) (.reg .rcx), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49898c24a8080000_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b4d08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 72
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4d08_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩] s (op488908 s) :=
  wrapperAt e.geometry (size os (buffers a)) 76
    ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488908_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 79) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩] s (op488b8bd0000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 79
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b8bd0000000_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩] s (op48894808 s) :=
  wrapperAt e.geometry (size os (buffers a)) 86
    ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894808_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 90) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩] s (op4c8b6d18 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6d18_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 94) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 32}), 4⟩] s (op488b5520 s) :=
  wrapperAt e.geometry (size os (buffers a)) 94
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 32}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5520_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 98) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 98
    ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 101) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩] s (op48c1e108 s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e108_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 105) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .r13), 3⟩] s (op4c01e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 105
    ⟨.bin .add .q (.reg .rcx) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01e9_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩] s (op4883c101 s) :=
  wrapperAt e.geometry (size os (buffers a)) 108
    ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c101_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩] s (op48c1e108 s) :=
  wrapperAt e.geometry (size os (buffers a)) 112
    ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e108_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 116) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩] s (op48034d10 s) :=
  wrapperAt e.geometry (size os (buffers a)) 116
    ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48034d10_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩] s (op48c1e110 s) :=
  wrapperAt e.geometry (size os (buffers a)) 120
    ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e110_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩] s (op48034d28 s) :=
  wrapperAt e.geometry (size os (buffers a)) 124
    ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48034d28_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩] s (op48894810 s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894810_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩] s (op488d7818 s) :=
  wrapperAt e.geometry (size os (buffers a)) 132
    ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7818_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩] s (op488d7530 s) :=
  wrapperAt e.geometry (size os (buffers a)) 136
    ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7530_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩] s (op48c1e204 s) :=
  wrapperAt e.geometry (size os (buffers a)) 140
    ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c1e204_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩] s (op4889542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889542410_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩] s (op488d542410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542410_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 154)
    (h1 : canonical (s.rip+5+(-42255)) = true) :
    Runs a [observe s ⟨.call (.rel (-42255)), 5⟩] s (ope8f15affff s) :=
  wrapperAt e.geometry (size os (buffers a)) 154
    ⟨.call (.rel (-42255)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8f15affff_eq s h.live h1) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.bin .test .q (.reg .r13) (.imm 4), 7⟩] s (op49f7c504000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.bin .test .q (.reg .r13) (.imm 4), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49f7c504000000_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 166) :
    Runs a [observe s ⟨.jcc .e 20, 2⟩] s (op7414 s) :=
  wrapperAt e.geometry (size os (buffers a)) 166
    ⟨.jcc .e 20, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7414_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2224}), 8⟩] s (op498b8c24b0080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 168
    ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2224}), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b8c24b0080000_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 176) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩] s (op48034d28 s) :=
  wrapperAt e.geometry (size os (buffers a)) 176
    ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48034d28_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 180) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 2224}) (.reg .rcx), 8⟩] s (op49898c24b0080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 180
    ⟨.mov .q (.mem {base := some .r12, disp := 2224}) (.reg .rcx), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49898c24b0080000_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 188) :
    Runs a [observe s ⟨.bin .test .q (.reg .r13) (.imm 2), 7⟩] s (op49f7c502000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 188
    ⟨.bin .test .q (.reg .r13) (.imm 2), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49f7c502000000_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 195) :
    Runs a [observe s ⟨.jcc .e 66, 2⟩] s (op7442 s) :=
  wrapperAt e.geometry (size os (buffers a)) 195
    ⟨.jcc .e 66, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7442_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 197) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩] s (op488d7d10 s) :=
  wrapperAt e.geometry (size os (buffers a)) 197
    ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7d10_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 201) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (op488d742408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 201
    ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742408_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 206)
    (h1 : canonical (s.rip+5+(-2179)) = true) :
    Runs a [observe s ⟨.call (.rel (-2179)), 5⟩] s (ope87df7ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 206
    ⟨.call (.rel (-2179)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope87df7ffff_eq s h.live h1) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 211) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 211
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442408_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 216) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩] s (op4c01e0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 216
    ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c01e0_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 219) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩] s (op488b88e8010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 219
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b88e8010000_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 226) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩] s (op4883c101 s) :=
  wrapperAt e.geometry (size os (buffers a)) 226
    ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c101_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 230) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩] s (op488988e8010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 230
    ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488988e8010000_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 237) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩] s (op488b8bd0000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 237
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b8bd0000000_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩] s (op48894840 s) :=
  wrapperAt e.geometry (size os (buffers a)) 244
    ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894840_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 248) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (op4c89e7 s) :=
  wrapperAt e.geometry (size os (buffers a)) 248
    ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c89e7_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 251) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 208}, 7⟩] s (op488db3d0000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 251
    ⟨.lea .q .rsi {base := some .rbx, disp := 208}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488db3d0000000_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 258)
    (h1 : canonical (s.rip+5+(3353)) = true) :
    Runs a [observe s ⟨.call (.rel 3353), 5⟩] s (ope8190d0000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 258
    ⟨.call (.rel 3353), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8190d0000_eq s h.live h1) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 263) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 263
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 265) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 265
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 269) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 269
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 271) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 271
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 273) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 273
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 274) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 274
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 275)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 275
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.RecordSent.X86_64
