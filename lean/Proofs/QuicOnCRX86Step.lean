import Proofs.QuicOnCRX86Scalar
import Proofs.QuicOnCRX86Bytes
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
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
   Runs a [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩] s (op4c8b4e08 s) :=
 wrapperAt e.geometry (size os (buffers a)) 2
   ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b4e08_eq s h.live) (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 6) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩] s (op488b36 s) :=
 wrapperAt e.geometry (size os (buffers a)) 6
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b36_eq s h.live) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 9) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩] s (op4c39ce s) :=
 wrapperAt e.geometry (size os (buffers a)) 9
   ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39ce_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 12) :
   Runs a [observe s ⟨.jcc .ae 432, 6⟩] s (op0f83b0010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 12
   ⟨.jcc .ae 432, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f83b0010000_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 18) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi}), 5⟩] s (op4c0fb61c37 s) :=
 wrapperAt e.geometry (size os (buffers a)) 18
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb61c37_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 23) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 365), 7⟩] s (op48c7c06d010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 23
   ⟨.mov .q (.reg .rax) (.imm 365), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c06d010000_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 30) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩] s (op4983fb00 s) :=
 wrapperAt e.geometry (size os (buffers a)) 30
   ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fb00_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 34) :
   Runs a [observe s ⟨.jcc .e 7, 2⟩] s (op7407 s) :=
 wrapperAt e.geometry (size os (buffers a)) 34
   ⟨.jcc .e 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7407_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 36) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 303), 7⟩] s (op48c7c02f010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 36
   ⟨.mov .q (.reg .rax) (.imm 303), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c02f010000_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 43) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r11), 3⟩] s (op4c01de s) :=
 wrapperAt e.geometry (size os (buffers a)) 43
   ⟨.bin .add .q (.reg .rsi) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01de_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 46) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩] s (op4883c601 s) :=
 wrapperAt e.geometry (size os (buffers a)) 46
   ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c601_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 50) :
   Runs a [observe s ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩] s (op4989f0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 50
   ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989f0_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 53) :
   Runs a [observe s ⟨.bin .add .q (.reg .r8) (.imm 2), 4⟩] s (op4983c002 s) :=
 wrapperAt e.geometry (size os (buffers a)) 53
   ⟨.bin .add .q (.reg .r8) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983c002_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 57) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩] s (op4d39c8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 57
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39c8_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 60) :
   Runs a [observe s ⟨.jcc .a 384, 6⟩] s (op0f8780010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 60
   ⟨.jcc .a 384, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8780010000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 66) :
   Runs a [observe s ⟨.movx .zero .q .b .r10 (.mem {base := some .rdi, index := some .rsi}), 5⟩] s (op4c0fb61437 s) :=
 wrapperAt e.geometry (size os (buffers a)) 66
   ⟨.movx .zero .q .b .r10 (.mem {base := some .rdi, index := some .rsi}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb61437_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 71) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r10) (.imm8 8), 4⟩] s (op49c1e208 s) :=
 wrapperAt e.geometry (size os (buffers a)) 71
   ⟨.shift .shl .q (.reg .r10) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e208_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 75) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩] s (op480fb65c3701 s) :=
 wrapperAt e.geometry (size os (buffers a)) 75
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c3701_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 81) :
   Runs a [observe s ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩] s (op4901da s) :=
 wrapperAt e.geometry (size os (buffers a)) 81
   ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901da_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe s ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩] s (op4d01c2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 84
   ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d01c2_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 87) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩] s (op4d39ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 87
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39ca_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 90) :
   Runs a [observe s ⟨.jcc .a 354, 6⟩] s (op0f8762010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 90
   ⟨.jcc .a 354, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8762010000_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 96) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩] s (op4d39ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 96
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39ca_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 99) :
   Runs a [observe s ⟨.jcc .e 7, 2⟩] s (op7407 s) :=
 wrapperAt e.geometry (size os (buffers a)) 99
   ⟨.jcc .e 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7407_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 101) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 1), 7⟩] s (op48c7c001000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 101
   ⟨.mov .q (.reg .rax) (.imm 1), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c001000000_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe s ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩] s (op4d89d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 108
   ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d89d1_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 111) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩] s (op4c89c6 s) :=
 wrapperAt e.geometry (size os (buffers a)) 111
   ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89c6_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 114) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩] s (op4c39ce s) :=
 wrapperAt e.geometry (size os (buffers a)) 114
   ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39ce_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 117) :
   Runs a [observe s ⟨.jcc .e 321, 6⟩] s (op0f8441010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 117
   ⟨.jcc .e 321, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8441010000_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 123) :
   Runs a [observe s ⟨.mov .q (.reg .r10) (.reg .rsi), 3⟩] s (op4989f2 s) :=
 wrapperAt e.geometry (size os (buffers a)) 123
   ⟨.mov .q (.reg .r10) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989f2_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 126) :
   Runs a [observe s ⟨.bin .add .q (.reg .r10) (.imm 4), 4⟩] s (op4983c204 s) :=
 wrapperAt e.geometry (size os (buffers a)) 126
   ⟨.bin .add .q (.reg .r10) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983c204_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 130) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩] s (op4d39ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 130
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39ca_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 133) :
   Runs a [observe s ⟨.jcc .a 311, 6⟩] s (op0f8737010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 133
   ⟨.jcc .a 311, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8737010000_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 139) :
   Runs a [observe s ⟨.movx .zero .q .b .rcx (.mem {base := some .rdi, index := some .rsi}), 5⟩] s (op480fb60c37 s) :=
 wrapperAt e.geometry (size os (buffers a)) 139
   ⟨.movx .zero .q .b .rcx (.mem {base := some .rdi, index := some .rsi}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb60c37_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
   Runs a [observe s ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩] s (op48c1e108 s) :=
 wrapperAt e.geometry (size os (buffers a)) 144
   ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c1e108_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 148) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩] s (op480fb65c3701 s) :=
 wrapperAt e.geometry (size os (buffers a)) 148
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c3701_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 154) :
   Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩] s (op4801d9 s) :=
 wrapperAt e.geometry (size os (buffers a)) 154
   ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801d9_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 157) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 2}), 6⟩] s (op4c0fb65c3702 s) :=
 wrapperAt e.geometry (size os (buffers a)) 157
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 2}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb65c3702_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 163) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩] s (op49c1e308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 163
   ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e308_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 167) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 3}), 6⟩] s (op480fb65c3703 s) :=
 wrapperAt e.geometry (size os (buffers a)) 167
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 3}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c3703_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 173) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩] s (op4901db s) :=
 wrapperAt e.geometry (size os (buffers a)) 173
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901db_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 176) :
   Runs a [observe s ⟨.bin .add .q (.reg .r10) (.reg .r11), 3⟩] s (op4d01da s) :=
 wrapperAt e.geometry (size os (buffers a)) 176
   ⟨.bin .add .q (.reg .r10) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d01da_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 179) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩] s (op4d39ca s) :=
 wrapperAt e.geometry (size os (buffers a)) 179
   ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39ca_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 182) :
   Runs a [observe s ⟨.jcc .a 262, 6⟩] s (op0f8706010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 182
   ⟨.jcc .a 262, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8706010000_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 188) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 303), 6⟩] s (op483d2f010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 188
   ⟨.bin .cmp .q (.reg .rax) (.imm 303), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op483d2f010000_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 194) :
   Runs a [observe s ⟨.jcc .e 236, 6⟩] s (op0f84ec000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 194
   ⟨.jcc .e 236, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f84ec000000_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 200) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩] s (op4c89c5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 200
   ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89c5_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 203) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4839f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 203
   ⟨.bin .cmp .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4839f5_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 206) :
   Runs a [observe s ⟨.jcc .e 55, 2⟩] s (op7437 s) :=
 wrapperAt e.geometry (size os (buffers a)) 206
   ⟨.jcc .e 55, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7437_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 208) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩] s (op4c0fb61c2f s) :=
 wrapperAt e.geometry (size os (buffers a)) 208
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb61c2f_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 213) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩] s (op49c1e308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 213
   ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e308_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 217) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩] s (op480fb65c2f01 s) :=
 wrapperAt e.geometry (size os (buffers a)) 217
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c2f01_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 223) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩] s (op4901db s) :=
 wrapperAt e.geometry (size os (buffers a)) 223
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901db_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 226) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.reg .rcx), 3⟩] s (op4939cb s) :=
 wrapperAt e.geometry (size os (buffers a)) 226
   ⟨.bin .cmp .q (.reg .r11) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4939cb_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 229) :
   Runs a [observe s ⟨.jcc .e 194, 6⟩] s (op0f84c2000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 229
   ⟨.jcc .e 194, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f84c2000000_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 235) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp, disp := 2}), 6⟩] s (op4c0fb65c2f02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 235
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp, disp := 2}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb65c2f02_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 241) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩] s (op49c1e308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 241
   ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e308_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 245) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 3}), 6⟩] s (op480fb65c2f03 s) :=
 wrapperAt e.geometry (size os (buffers a)) 245
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 3}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c2f03_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 251) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩] s (op4901db s) :=
 wrapperAt e.geometry (size os (buffers a)) 251
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901db_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 254) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .r11), 3⟩] s (op4c01dd s) :=
 wrapperAt e.geometry (size os (buffers a)) 254
   ⟨.bin .add .q (.reg .rbp) (.reg .r11), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01dd_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 257) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 4), 4⟩] s (op4883c504 s) :=
 wrapperAt e.geometry (size os (buffers a)) 257
   ⟨.bin .add .q (.reg .rbp) (.imm 4), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c504_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 261)
    (h1 : canonical (s.rip+2+(-60)) = true) :
   Runs a [observe s ⟨.jmp (.rel (-60)), 2⟩] s (opebc4 s) :=
 wrapperAt e.geometry (size os (buffers a)) 261
   ⟨.jmp (.rel (-60)), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opebc4_eq s h.live h1) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 263) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩] s (op4883f801 s) :=
 wrapperAt e.geometry (size os (buffers a)) 263
   ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f801_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 267) :
   Runs a [observe s ⟨.jcc .e 163, 6⟩] s (op0f84a3000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 267
   ⟨.jcc .e 163, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f84a3000000_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 273) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 13), 4⟩] s (op4883f90d s) :=
 wrapperAt e.geometry (size os (buffers a)) 273
   ⟨.bin .cmp .q (.reg .rcx) (.imm 13), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f90d_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 277) :
   Runs a [observe s ⟨.jcc .e 34, 2⟩] s (op7422 s) :=
 wrapperAt e.geometry (size os (buffers a)) 277
   ⟨.jcc .e 34, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7422_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 279) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 57), 4⟩] s (op4883f939 s) :=
 wrapperAt e.geometry (size os (buffers a)) 279
   ⟨.bin .cmp .q (.reg .rcx) (.imm 57), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f939_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 283) :
   Runs a [observe s ⟨.jcc .a 147, 6⟩] s (op0f8793000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 283
   ⟨.jcc .a 147, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8793000000_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 289) :
   Runs a [observe s ⟨.mov .q (.reg .r11) (.imm 146998107567670275), 10⟩] s (op49bb03c43900003e0a02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 289
   ⟨.mov .q (.reg .r11) (.imm 146998107567670275), 10⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49bb03c43900003e0a02_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 299) :
   Runs a [observe s ⟨.shift .shr .q (.reg .r11) .cl, 3⟩] s (op49d3eb s) :=
 wrapperAt e.geometry (size os (buffers a)) 299
   ⟨.shift .shr .q (.reg .r11) .cl, 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49d3eb_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 302) :
   Runs a [observe s ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩] s (op49f7c301000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 302
   ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49f7c301000000_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 309) :
   Runs a [observe s ⟨.jcc .ne 118, 2⟩] s (op7576 s) :=
 wrapperAt e.geometry (size os (buffers a)) 309
   ⟨.jcc .ne 118, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7576_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 311)
    (h1 : canonical (s.rip+2+(123)) = true) :
   Runs a [observe s ⟨.jmp (.rel 123), 2⟩] s (opeb7b s) :=
 wrapperAt e.geometry (size os (buffers a)) 311
   ⟨.jmp (.rel 123), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb7b_eq s h.live h1) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 313) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 306), 7⟩] s (op48c7c032010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 313
   ⟨.mov .q (.reg .rax) (.imm 306), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c032010000_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 320) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4889f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 320
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f5_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 323) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩] s (op4883c508 s) :=
 wrapperAt e.geometry (size os (buffers a)) 323
   ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c508_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 327) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩] s (op4c39d5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 327
   ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39d5_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 330) :
   Runs a [observe s ⟨.jcc .a 104, 2⟩] s (op7768 s) :=
 wrapperAt e.geometry (size os (buffers a)) 330
   ⟨.jcc .a 104, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7768_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 332) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 4}), 6⟩] s (op4c0fb65c3704 s) :=
 wrapperAt e.geometry (size os (buffers a)) 332
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 4}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb65c3704_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 338) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩] s (op49c1e308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 338
   ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e308_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 342) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 5}), 6⟩] s (op480fb65c3705 s) :=
 wrapperAt e.geometry (size os (buffers a)) 342
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 5}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c3705_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 348) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩] s (op4901db s) :=
 wrapperAt e.geometry (size os (buffers a)) 348
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901db_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 351) :
   Runs a [observe s ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩] s (op49f7c301000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 351
   ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49f7c301000000_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 358) :
   Runs a [observe s ⟨.jcc .ne 76, 2⟩] s (op754c s) :=
 wrapperAt e.geometry (size os (buffers a)) 358
   ⟨.jcc .ne 76, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op754c_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 360) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩] s (op4889f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 360
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f5_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 363) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 6), 4⟩] s (op4883c506 s) :=
 wrapperAt e.geometry (size os (buffers a)) 363
   ⟨.bin .add .q (.reg .rbp) (.imm 6), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c506_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 367) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbp), 3⟩] s (op4901eb s) :=
 wrapperAt e.geometry (size os (buffers a)) 367
   ⟨.bin .add .q (.reg .r11) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901eb_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 370) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩] s (op4d39d3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 370
   ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d39d3_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 373) :
   Runs a [observe s ⟨.jcc .ne 61, 2⟩] s (op753d s) :=
 wrapperAt e.geometry (size os (buffers a)) 373
   ⟨.jcc .ne 61, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op753d_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 375) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 296), 7⟩] s (op48c7c028010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 375
   ⟨.mov .q (.reg .rax) (.imm 296), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c028010000_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 382) :
   Runs a [observe s ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩] s (op4c0fb61c2f s) :=
 wrapperAt e.geometry (size os (buffers a)) 382
   ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c0fb61c2f_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 387) :
   Runs a [observe s ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩] s (op49c1e308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 387
   ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c1e308_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 391) :
   Runs a [observe s ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩] s (op480fb65c2f01 s) :=
 wrapperAt e.geometry (size os (buffers a)) 391
   ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op480fb65c2f01_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 397) :
   Runs a [observe s ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩] s (op4901db s) :=
 wrapperAt e.geometry (size os (buffers a)) 397
   ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901db_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r11) (.imm 1027), 7⟩] s (op4981fb03040000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 400
   ⟨.bin .cmp .q (.reg .r11) (.imm 1027), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4981fb03040000_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 407) :
   Runs a [observe s ⟨.jcc .e 11, 2⟩] s (op740b s) :=
 wrapperAt e.geometry (size os (buffers a)) 407
   ⟨.jcc .e 11, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op740b_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 409) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 2), 4⟩] s (op4883c502 s) :=
 wrapperAt e.geometry (size os (buffers a)) 409
   ⟨.bin .add .q (.reg .rbp) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c502_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 413) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩] s (op4c39d5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 413
   ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39d5_eq s h.live) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 416) :
   Runs a [observe s ⟨.jcc .ne (-36), 2⟩] s (op75dc s) :=
 wrapperAt e.geometry (size os (buffers a)) 416
   ⟨.jcc .ne (-36), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op75dc_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 418)
    (h1 : canonical (s.rip+2+(16)) = true) :
   Runs a [observe s ⟨.jmp (.rel 16), 2⟩] s (opeb10 s) :=
 wrapperAt e.geometry (size os (buffers a)) 418
   ⟨.jmp (.rel 16), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb10_eq s h.live h1) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 420) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 0), 7⟩] s (op48c7c000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 420
   ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c000000000_eq s h.live) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 427)
    (h1 : canonical (s.rip+2+(7)) = true) :
   Runs a [observe s ⟨.jmp (.rel 7), 2⟩] s (opeb07 s) :=
 wrapperAt e.geometry (size os (buffers a)) 427
   ⟨.jmp (.rel 7), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb07_eq s h.live h1) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 429) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 303), 7⟩] s (op48c7c02f010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 429
   ⟨.mov .q (.reg .rax) (.imm 303), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c02f010000_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 436) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .r10), 3⟩] s (op4c89d6 s) :=
 wrapperAt e.geometry (size os (buffers a)) 436
   ⟨.mov .q (.reg .rsi) (.reg .r10), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89d6_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 439)
    (h1 : canonical (s.rip+5+(-330)) = true) :
   Runs a [observe s ⟨.jmp (.rel (-330)), 5⟩] s (ope9b6feffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 439
   ⟨.jmp (.rel (-330)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope9b6feffff_eq s h.live h1) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 444) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩] s (op4883f801 s) :=
 wrapperAt e.geometry (size os (buffers a)) 444
   ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f801_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 448) :
   Runs a [observe s ⟨.jcc .ne 7, 2⟩] s (op7507 s) :=
 wrapperAt e.geometry (size os (buffers a)) 448
   ⟨.jcc .ne 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7507_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 450) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 306), 7⟩] s (op48c7c032010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 450
   ⟨.mov .q (.reg .rax) (.imm 306), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c032010000_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 457) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩] s (op488902 s) :=
 wrapperAt e.geometry (size os (buffers a)) 457
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488902_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 460) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm 0), 7⟩] s (op48c7c000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 460
   ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c000000000_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 467) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 467
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 468) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 468
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 469)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 469
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnCR.X86_64
