import Proofs.QuicStreamNewX86Bytes
namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

abbrev Runs (a : Invocation os) := Path engine os.profile (buffers a) (check a)

structure At (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  live : s.ms = none
  frame : Framed a s

theorem start (e : Loaded load a) : At a a.initial 0 := by
  refine ⟨?_, e.live, Framed.start _⟩
  change a.initial.rip = a.caller.actualEntry + 0#64
  rw [e.caller, e.pc, BitVec.add_zero]

theorem site0 (e : Loaded load a) (h : At a s 0) :
    Runs a [observe s ⟨.push .q (.reg .rbx), 1⟩] s (op53 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 0
    ⟨.push .q (.reg .rbx), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op53_eq s h.live) trivial (.nil _)

theorem site1 (e : Loaded load a) (h : At a s 1) :
    Runs a [observe s ⟨.push .q (.reg .rbp), 1⟩] s (op55 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 1
    ⟨.push .q (.reg .rbp), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op55_eq s h.live) trivial (.nil _)

theorem site2 (e : Loaded load a) (h : At a s 2) :
    Runs a [observe s ⟨.push .q (.reg .r12), 2⟩] s (op4154 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 2
    ⟨.push .q (.reg .r12), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4154_eq s h.live) trivial (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 4) :
    Runs a [observe s ⟨.push .q (.reg .r13), 2⟩] s (op4155 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 4
    ⟨.push .q (.reg .r13), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4155_eq s h.live) trivial (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 6) :
    Runs a [observe s ⟨.push .q (.reg .r14), 2⟩] s (op4156 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 6
    ⟨.push .q (.reg .r14), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4156_eq s h.live) trivial (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 8) :
    Runs a [observe s ⟨.push .q (.reg .r15), 2⟩] s (op4157 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 8
    ⟨.push .q (.reg .r15), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4157_eq s h.live) trivial (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 10) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩] s (op4883ec38 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883ec38_eq s h.live) trivial (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 14) :
    Runs a [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (op4989ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 14
    ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4989ff_eq s h.live) trivial (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4889f5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 17
    ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889f5_eq s h.live) trivial (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (op488b1e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 20
    ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b1e_eq s h.live) trivial (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.bin .add .q (.reg .rdi) (.mem {base := some .r15, disp := 928}), 7⟩] s (op4903bfa0030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 23
    ⟨.bin .add .q (.reg .rdi) (.mem {base := some .r15, disp := 928}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4903bfa0030000_eq s h.live) trivial (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩] s (op4989fd s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 30
    ⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4989fd_eq s h.live) trivial (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 33) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .r15, disp := 936}, 7⟩] s (op498db7a8030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 33
    ⟨.lea .q .rsi {base := some .r15, disp := 936}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498db7a8030000_eq s h.live) trivial (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 352), 9⟩] s (op48c744242060010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 40
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 352), 9⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48c744242060010000_eq s h.live) trivial (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 49) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 49
    ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542420_eq s h.live) trivial (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 54) :
    Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩] s (op488d4c2428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 54
    ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d4c2428_eq s h.live) trivial (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 59)
    (h1 : canonical (s.rip+5+(-45568)) = true) :
    Runs a [observe s ⟨.call (.rel (-45568)), 5⟩] s (ope8004effff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 59
    ⟨.call (.rel (-45568)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8004effff_eq s h.live h1) trivial (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 64
    ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op85c0_eq s h.live) trivial (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 66) :
    Runs a [observe s ⟨.jcc .ne 183, 6⟩] s (op0f85b7000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 66
    ⟨.jcc .ne 183, 6⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op0f85b7000000_eq s h.live) trivial (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (op4c01fb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 72
    ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c01fb_eq s h.live) trivial (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 75) :
    Runs a [observe s ⟨.bin .add .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op4c036c2428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 75
    ⟨.bin .add .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c036c2428_eq s h.live) trivial (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 80) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (op4889d8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 80
    ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889d8_eq s h.live) trivial (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 83) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (op4c29f8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 83
    ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c29f8_eq s h.live) trivial (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 86
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) trivial (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 91) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩] s (op498dbf90030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 91
    ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbf90030000_eq s h.live) trivial (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 98) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 98
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) trivial (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 103) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 103
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108)
    (h1 : canonical (s.rip+5+(-45345)) = true) :
    Runs a [observe s ⟨.call (.rel (-45345)), 5⟩] s (ope8df4effff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 108
    ⟨.call (.rel (-45345)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8df4effff_eq s h.live h1) trivial (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 113) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 113
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) trivial (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 118) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩] s (op49894508 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 118
    ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894508_eq s h.live) trivial (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 122) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩] s (op8b03 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 122
    ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op8b03_eq s h.live) trivial (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 124) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rax), 4⟩] s (op49894510 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 124
    ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894510_eq s h.live) trivial (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b5508 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 128
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b5508_eq s h.live) trivial (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 132) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 32}) (.reg .rdx), 4⟩] s (op49895520 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 132
    ⟨.mov .q (.mem {base := some .r13, disp := 32}) (.reg .rdx), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49895520_eq s h.live) trivial (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩] s (op488b4510 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 136
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b4510_eq s h.live) trivial (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 40}) (.reg .rax), 4⟩] s (op49894528 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 140
    ⟨.mov .q (.mem {base := some .r13, disp := 40}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894528_eq s h.live) trivial (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 144
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) trivial (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 146) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩] s (op4883faff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 146
    ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883faff_eq s h.live) trivial (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 150) :
    Runs a [observe s ⟨.setcc .e (.reg .rax), 3⟩] s (op0f94c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 150
    ⟨.setcc .e (.reg .rax), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op0f94c0_eq s h.live) trivial (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 153) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 2064}), 8⟩] s (op488b8cc310080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 153
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 2064}), 8⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b8cc310080000_eq s h.live) trivial (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 161) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 120}) (.reg .rcx), 4⟩] s (op49894d78 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 161
    ⟨.mov .q (.mem {base := some .r13, disp := 120}) (.reg .rcx), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894d78_eq s h.live) trivial (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 165) :
    Runs a [observe s ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩] s (op83c802 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 165
    ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op83c802_eq s h.live) trivial (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 168) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 48}) (.reg .rax), 4⟩] s (op49894530 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 168
    ⟨.mov .q (.mem {base := some .r13, disp := 48}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894530_eq s h.live) trivial (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 328}) (.imm (-1)), 11⟩] s (op49c78548010000ffffffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 172
    ⟨.mov .q (.mem {base := some .r13, disp := 328}) (.imm (-1)), 11⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49c78548010000ffffffff_eq s h.live) trivial (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 183) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 128}), 7⟩] s (op498b8780000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 183
    ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 128}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498b8780000000_eq s h.live) trivial (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 190) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 336}) (.reg .rax), 7⟩] s (op49898550010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 190
    ⟨.mov .q (.mem {base := some .r13, disp := 336}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49898550010000_eq s h.live) trivial (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 197) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩] s (op488b8388080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 197
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b8388080000_eq s h.live) trivial (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 204) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r13, disp := 24}) (.reg .rax), 4⟩] s (op49894518 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 204
    ⟨.mov .q (.mem {base := some .r13, disp := 24}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49894518_eq s h.live) trivial (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 208) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (op4c89e8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 208
    ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89e8_eq s h.live) trivial (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 211) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (op4c29f8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 211
    ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c29f8_eq s h.live) trivial (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 214) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 214
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) trivial (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 219) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (op498dbfa0030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 219
    ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbfa0030000_eq s h.live) trivial (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 226) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 226
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) trivial (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 231
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 236)
    (h1 : canonical (s.rip+5+(-45377)) = true) :
    Runs a [observe s ⟨.call (.rel (-45377)), 5⟩] s (ope8bf4effff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 236
    ⟨.call (.rel (-45377)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8bf4effff_eq s h.live h1) trivial (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 241) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 241
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) trivial (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 246) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2184}) (.reg .rax), 7⟩] s (op48898388080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 246
    ⟨.mov .q (.mem {base := some .rbx, disp := 2184}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48898388080000_eq s h.live) trivial (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 253) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 253
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) trivial (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 255) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩] s (op4883c438 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 255
    ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883c438_eq s h.live) trivial (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 259) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 259
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) trivial (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 261) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 261
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) trivial (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 263) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 263
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) trivial (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 265) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 265
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) trivial (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 267) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 267
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) trivial (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 268) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 268
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) trivial (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 269)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 269
    ⟨.ret, 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) trivial (.nil _)

end Quic.StreamNew.X86_64
