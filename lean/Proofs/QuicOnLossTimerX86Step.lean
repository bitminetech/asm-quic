import Proofs.QuicOnLossTimerX86Scalar
import Proofs.QuicOnLossTimerX86Bytes
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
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
   Runs a [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (op4989ff s) :=
 wrapperAt e.geometry (size os (buffers a)) 14
   ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989ff_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 17) :
   Runs a [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (op488b1e s) :=
 wrapperAt e.geometry (size os (buffers a)) 17
   ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b1e_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (op4c01fb s) :=
 wrapperAt e.geometry (size os (buffers a)) 20
   ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01fb_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
   Runs a [observe s ⟨.bin .or .q (.reg .r12) (.imm (-1)), 4⟩] s (op4983ccff s) :=
 wrapperAt e.geometry (size os (buffers a)) 23
   ⟨.bin .or .q (.reg .r12) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983ccff_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 27) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩] s (op31ed s) :=
 wrapperAt e.geometry (size os (buffers a)) 27
   ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31ed_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 29) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩] s (op48896c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 29
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48896c2430_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 34) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩] s (op488d7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 34
   ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2430_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 39) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩] s (op488d742438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 39
   ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742438_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 44)
    (h1 : canonical (s.rip+5+(-6081)) = true) :
   Runs a [observe s ⟨.call (.rel (-6081)), 5⟩] s (ope83fe8ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 44
   ⟨.call (.rel (-6081)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope83fe8ffff_eq s h.live h1) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 49) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b442438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 49
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442438_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 54) :
   Runs a [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (op488d0403 s) :=
 wrapperAt e.geometry (size os (buffers a)) 54
   ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d0403_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 58) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩] s (op488b4838 s) :=
 wrapperAt e.geometry (size os (buffers a)) 58
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b4838_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 62) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩] s (op4c39e1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 62
   ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39e1_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 65) :
   Runs a [observe s ⟨.jcc .ae 6, 2⟩] s (op7306 s) :=
 wrapperAt e.geometry (size os (buffers a)) 65
   ⟨.jcc .ae 6, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7306_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 67) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩] s (op4989cc s) :=
 wrapperAt e.geometry (size os (buffers a)) 67
   ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989cc_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 70) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩] s (op4989ed s) :=
 wrapperAt e.geometry (size os (buffers a)) 70
   ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989ed_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 73) :
   Runs a [observe s ⟨.un .inc .q (.reg .rbp), 3⟩] s (op48ffc5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 73
   ⟨.un .inc .q (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48ffc5_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 76) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩] s (op4883fd03 s) :=
 wrapperAt e.geometry (size os (buffers a)) 76
   ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883fd03_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 80) :
   Runs a [observe s ⟨.jcc .b (-53), 2⟩] s (op72cb s) :=
 wrapperAt e.geometry (size os (buffers a)) 80
   ⟨.jcc .b (-53), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op72cb_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 82) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩] s (op4983fcff s) :=
 wrapperAt e.geometry (size os (buffers a)) 82
   ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fcff_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 86) :
   Runs a [observe s ⟨.jcc .e 71, 2⟩] s (op7447 s) :=
 wrapperAt e.geometry (size os (buffers a)) 86
   ⟨.jcc .e 71, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7447_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 88) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (op4889d8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 88
   ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d8_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 91) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (op4c29f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 91
   ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29f8_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 94) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 94
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 99) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩] s (op4c896c2428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 99
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c896c2428_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 104) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
 wrapperAt e.geometry (size os (buffers a)) 104
   ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 107) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 107
   ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 112)
    (h1 : canonical (s.rip+5+(-1461)) = true) :
   Runs a [observe s ⟨.call (.rel (-1461)), 5⟩] s (ope84bfaffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 112
   ⟨.call (.rel (-1461)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope84bfaffff_eq s h.live h1) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 117) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩] s (op488dbb98080000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 117
   ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488dbb98080000_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 124) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩] s (op488bb390080000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 124
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488bb390080000_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 131) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩] s (op4c01fe s) :=
 wrapperAt e.geometry (size os (buffers a)) 131
   ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c01fe_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 134)
    (h1 : canonical (s.rip+5+(-3595)) = true) :
   Runs a [observe s ⟨.call (.rel (-3595)), 5⟩] s (ope8f5f1ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 134
   ⟨.call (.rel (-3595)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8f5f1ffff_eq s h.live h1) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 139) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
 wrapperAt e.geometry (size os (buffers a)) 139
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 142) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩] s (op498db7d0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 142
   ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498db7d0000000_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 149)
    (h1 : canonical (s.rip+5+(-602)) = true) :
   Runs a [observe s ⟨.call (.rel (-602)), 5⟩] s (ope8a6fdffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 149
   ⟨.call (.rel (-602)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8a6fdffff_eq s h.live h1) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 154)
    (h1 : canonical (s.rip+5+(353)) = true) :
   Runs a [observe s ⟨.jmp (.rel 353), 5⟩] s (ope961010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 154
   ⟨.jmp (.rel 353), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope961010000_eq s h.live h1) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 159) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩] s (op49c7c5ffffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 159
   ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c7c5ffffffff_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 166) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩] s (op31ed s) :=
 wrapperAt e.geometry (size os (buffers a)) 166
   ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31ed_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 168) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (op4889ee s) :=
 wrapperAt e.geometry (size os (buffers a)) 168
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889ee_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 171) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩] s (op4889742430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 171
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742430_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 176) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩] s (op488d7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 176
   ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2430_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 181) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩] s (op488d742438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 181
   ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742438_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 186)
    (h1 : canonical (s.rip+5+(-6223)) = true) :
   Runs a [observe s ⟨.call (.rel (-6223)), 5⟩] s (ope8b1e7ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 186
   ⟨.call (.rel (-6223)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8b1e7ffff_eq s h.live h1) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 191) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b442438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 191
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442438_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (op488d0403 s) :=
 wrapperAt e.geometry (size os (buffers a)) 196
   ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d0403_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 200) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (op48890424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 200
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48890424_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 204) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rax, disp := 488}) (.imm 0), 8⟩] s (op4883b8e801000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 204
   ⟨.bin .cmp .q (.mem {base := some .rax, disp := 488}) (.imm 0), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883b8e801000000_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 212) :
   Runs a [observe s ⟨.jcc .e 95, 2⟩] s (op745f s) :=
 wrapperAt e.geometry (size os (buffers a)) 212
   ⟨.jcc .e 95, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op745f_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 214) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (op4883fd02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 214
   ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883fd02_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 218) :
   Runs a [observe s ⟨.jcc .ne 10, 2⟩] s (op750a s) :=
 wrapperAt e.geometry (size os (buffers a)) 218
   ⟨.jcc .ne 10, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op750a_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 220) :
   Runs a [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩] s (op48f7434808000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 220
   ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48f7434808000000_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 228) :
   Runs a [observe s ⟨.jcc .e 79, 2⟩] s (op744f s) :=
 wrapperAt e.geometry (size os (buffers a)) 228
   ⟨.jcc .e 79, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op744f_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 230) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
 wrapperAt e.geometry (size os (buffers a)) 230
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 233) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (op4889ee s) :=
 wrapperAt e.geometry (size os (buffers a)) 233
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889ee_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 236) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 236
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 241) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 241
   ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 246) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 246
   ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 251)
    (h1 : canonical (s.rip+5+(-5968)) = true) :
   Runs a [observe s ⟨.call (.rel (-5968)), 5⟩] s (ope8b0e8ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 251
   ⟨.call (.rel (-5968)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8b0e8ffff_eq s h.live h1) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 256) :
   Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 256
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 259) :
   Runs a [observe s ⟨.jcc .ne 7, 2⟩] s (op7507 s) :=
 wrapperAt e.geometry (size os (buffers a)) 259
   ⟨.jcc .ne 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7507_eq s h.live) (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 261) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 261
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 266)
    (h1 : canonical (s.rip+2+(7)) = true) :
   Runs a [observe s ⟨.jmp (.rel 7), 2⟩] s (opeb07 s) :=
 wrapperAt e.geometry (size os (buffers a)) 266
   ⟨.jmp (.rel 7), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb07_eq s h.live h1) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 268) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩] s (op48c7c0ffffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 268
   ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c0ffffffff_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 275) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
 wrapperAt e.geometry (size os (buffers a)) 275
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 279) :
   Runs a [observe s ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 64}), 4⟩] s (op48034140 s) :=
 wrapperAt e.geometry (size os (buffers a)) 279
   ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 64}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48034140_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 283) :
   Runs a [observe s ⟨.jcc .b 6, 2⟩] s (op7206 s) :=
 wrapperAt e.geometry (size os (buffers a)) 283
   ⟨.jcc .b 6, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7206_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 285) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩] s (op4883f8ff s) :=
 wrapperAt e.geometry (size os (buffers a)) 285
   ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883f8ff_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 289) :
   Runs a [observe s ⟨.jcc .ne 7, 2⟩] s (op7507 s) :=
 wrapperAt e.geometry (size os (buffers a)) 289
   ⟨.jcc .ne 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7507_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 291) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩] s (op48c7c0feffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 291
   ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c0feffffff_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 298) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩] s (op4c39e0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 298
   ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c39e0_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 301) :
   Runs a [observe s ⟨.jcc .ae 6, 2⟩] s (op7306 s) :=
 wrapperAt e.geometry (size os (buffers a)) 301
   ⟨.jcc .ae 6, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7306_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 303) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (op4989c4 s) :=
 wrapperAt e.geometry (size os (buffers a)) 303
   ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989c4_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 306) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩] s (op4989ed s) :=
 wrapperAt e.geometry (size os (buffers a)) 306
   ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989ed_eq s h.live) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 309) :
   Runs a [observe s ⟨.un .inc .q (.reg .rbp), 3⟩] s (op48ffc5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 309
   ⟨.un .inc .q (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48ffc5_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 312) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩] s (op4883fd03 s) :=
 wrapperAt e.geometry (size os (buffers a)) 312
   ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883fd03_eq s h.live) (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 316) :
   Runs a [observe s ⟨.jcc .b (-154), 6⟩] s (op0f8266ffffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 316
   ⟨.jcc .b (-154), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f8266ffffff_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 322) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.imm (-1)), 4⟩] s (op4983fdff s) :=
 wrapperAt e.geometry (size os (buffers a)) 322
   ⟨.bin .cmp .q (.reg .r13) (.imm (-1)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fdff_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 326) :
   Runs a [observe s ⟨.jcc .ne 59, 2⟩] s (op753b s) :=
 wrapperAt e.geometry (size os (buffers a)) 326
   ⟨.jcc .ne 59, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op753b_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 328) :
   Runs a [observe s ⟨.mov .d (.reg .r13) (.imm 0), 6⟩] s (op41bd00000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 328
   ⟨.mov .d (.reg .r13) (.imm 0), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op41bd00000000_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 334) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩] s (opbe01000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 334
   ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe01000000_eq s h.live) (.nil _)

theorem site87 (e : Loaded load a) (h : At a s 339) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩] s (op4889742430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 339
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742430_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩] s (op488d7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 344
   ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2430_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 349) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩] s (op488d742438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 349
   ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742438_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 354)
    (h1 : canonical (s.rip+5+(-6391)) = true) :
   Runs a [observe s ⟨.call (.rel (-6391)), 5⟩] s (ope809e7ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 354
   ⟨.call (.rel (-6391)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope809e7ffff_eq s h.live h1) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 359) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b442438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 359
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442438_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 364) :
   Runs a [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (op488d0403 s) :=
 wrapperAt e.geometry (size os (buffers a)) 364
   ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d0403_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 368) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩] s (op488b08 s) :=
 wrapperAt e.geometry (size os (buffers a)) 368
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b08_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 371) :
   Runs a [observe s ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩] s (opf6c102 s) :=
 wrapperAt e.geometry (size os (buffers a)) 371
   ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opf6c102_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 374) :
   Runs a [observe s ⟨.jcc .e 11, 2⟩] s (op740b s) :=
 wrapperAt e.geometry (size os (buffers a)) 374
   ⟨.jcc .e 11, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op740b_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 376) :
   Runs a [observe s ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩] s (opf6c104 s) :=
 wrapperAt e.geometry (size os (buffers a)) 376
   ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opf6c104_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 379) :
   Runs a [observe s ⟨.jcc .ne 6, 2⟩] s (op7506 s) :=
 wrapperAt e.geometry (size os (buffers a)) 379
   ⟨.jcc .ne 6, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7506_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 381) :
   Runs a [observe s ⟨.mov .d (.reg .r13) (.imm 1), 6⟩] s (op41bd01000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 381
   ⟨.mov .d (.reg .r13) (.imm 1), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op41bd01000000_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 387) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩] s (op4c896c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 387
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c896c2430_eq s h.live) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 392) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩] s (op488d7c2430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 392
   ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2430_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 397) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩] s (op488d742438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 397
   ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742438_eq s h.live) (.nil _)

theorem site102 (e : Loaded load a) (h : At a s 402)
    (h1 : canonical (s.rip+5+(-6439)) = true) :
   Runs a [observe s ⟨.call (.rel (-6439)), 5⟩] s (ope8d9e6ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 402
   ⟨.call (.rel (-6439)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8d9e6ffff_eq s h.live h1) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 407) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b442438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 407
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442438_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 412) :
   Runs a [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (op488d0403 s) :=
 wrapperAt e.geometry (size os (buffers a)) 412
   ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d0403_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 416) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (op48890424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 416
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48890424_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 420) :
   Runs a [observe s ⟨.bin .or .q (.mem {base := some .rax}) (.imm 8), 4⟩] s (op48830808 s) :=
 wrapperAt e.geometry (size os (buffers a)) 420
   ⟨.bin .or .q (.mem {base := some .rax}) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48830808_eq s h.live) (.nil _)

theorem site107 (e : Loaded load a) (h : At a s 424) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩] s (op4983fd02 s) :=
 wrapperAt e.geometry (size os (buffers a)) 424
   ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4983fd02_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 428) :
   Runs a [observe s ⟨.jcc .e 50, 2⟩] s (op7432 s) :=
 wrapperAt e.geometry (size os (buffers a)) 428
   ⟨.jcc .e 50, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7432_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 430) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (op4889d8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 430
   ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d8_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 433) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (op4c29f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 433
   ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29f8_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 436) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 436
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 441) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩] s (op4c896c2428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 441
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c896c2428_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 446) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
 wrapperAt e.geometry (size os (buffers a)) 446
   ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 449) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 449
   ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 454) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 454
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 459)
    (h1 : canonical (s.rip+5+(64)) = true) :
   Runs a [observe s ⟨.call (.rel 64), 5⟩] s (ope840000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 459
   ⟨.call (.rel 64), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope840000000_eq s h.live h1) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 464) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b442430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 464
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442430_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 469) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
 wrapperAt e.geometry (size os (buffers a)) 469
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 473) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 384}) (.reg .rax), 7⟩] s (op48898180010000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 473
   ⟨.mov .q (.mem {base := some .rcx, disp := 384}) (.reg .rax), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48898180010000_eq s h.live) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 480) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2296}) (.imm (-1)), 8⟩] s (op4883bbf8080000ff s) :=
 wrapperAt e.geometry (size os (buffers a)) 480
   ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2296}) (.imm (-1)), 8⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883bbf8080000ff_eq s h.live) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 488) :
   Runs a [observe s ⟨.jcc .e 7, 2⟩] s (op7407 s) :=
 wrapperAt e.geometry (size os (buffers a)) 488
   ⟨.jcc .e 7, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7407_eq s h.live) (.nil _)

theorem site122 (e : Loaded load a) (h : At a s 490) :
   Runs a [observe s ⟨.un .inc .q (.mem {base := some .rbx, disp := 2296}), 7⟩] s (op48ff83f8080000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 490
   ⟨.un .inc .q (.mem {base := some .rbx, disp := 2296}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48ff83f8080000_eq s h.live) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 497) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
 wrapperAt e.geometry (size os (buffers a)) 497
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 500) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩] s (op498db7d0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 500
   ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498db7d0000000_eq s h.live) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 507)
    (h1 : canonical (s.rip+5+(-960)) = true) :
   Runs a [observe s ⟨.call (.rel (-960)), 5⟩] s (ope840fcffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 507
   ⟨.call (.rel (-960)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope840fcffff_eq s h.live h1) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 512) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩] s (op4883c448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 512
   ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c448_eq s h.live) (.nil _)

theorem site127 (e : Loaded load a) (h : At a s 516) :
   Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
 wrapperAt e.geometry (size os (buffers a)) 516
   ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415f_eq s h.live) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 518) :
   Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
 wrapperAt e.geometry (size os (buffers a)) 518
   ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415e_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 520) :
   Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
 wrapperAt e.geometry (size os (buffers a)) 520
   ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 522) :
   Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
 wrapperAt e.geometry (size os (buffers a)) 522
   ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 524) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 524
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 525) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 525
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 526)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 526
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnLossTimer.X86_64
