import Proofs.QuicTPWriteX86Scalar
import Proofs.QuicTPWriteX86Bytes
namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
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
   Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩] s (op4883ec68 s) :=
 wrapperAt e.geometry (size os (buffers a)) 6
   ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883ec68_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 10) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩] s (op4989fc s) :=
 wrapperAt e.geometry (size os (buffers a)) 10
   ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989fc_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
   Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩] s (op4889f3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 13
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f3_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
   Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩] s (op4989d5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 16
   ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989d5_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 19) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩] s (op488d7a08 s) :=
 wrapperAt e.geometry (size os (buffers a)) 19
   ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7a08_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 23) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 17), 9⟩] s (op48c744243011000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 23
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 17), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744243011000000_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 32) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩] s (opbe01000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 32
   ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe01000000_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 37) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 80}), 5⟩] s (op498b542450 s) :=
 wrapperAt e.geometry (size os (buffers a)) 37
   ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 80}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b542450_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 42) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 42
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 47) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 47
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 52) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 52
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 57) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 57
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 62) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 62
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 67) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 67
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 72) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 72
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 77)
    (h1 : canonical (s.rip+5+(-402)) = true) :
   Runs a [observe s ⟨.call (.rel (-402)), 5⟩] s (ope86efeffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 77
   ⟨.call (.rel (-402)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope86efeffff_eq s h.live h1) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 82) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 82
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 84) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 84
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 88) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 88
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 93) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 93
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 98) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 98
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 103) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 103
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 108) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 108
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 111) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 111
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 114) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩] s (opbe03000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 114
   ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe03000000_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 119) :
   Runs a [observe s ⟨.mov .d (.reg .rdx) (.imm 1452), 5⟩] s (opbaac050000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 119
   ⟨.mov .d (.reg .rdx) (.imm 1452), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbaac050000_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 124) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 124
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 129) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 129
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 134) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 134
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 139) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 139
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 144) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 144
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 149) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 149
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 154) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 154
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 159)
    (h1 : canonical (s.rip+5+(-484)) = true) :
   Runs a [observe s ⟨.call (.rel (-484)), 5⟩] s (ope81cfeffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 159
   ⟨.call (.rel (-484)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope81cfeffff_eq s h.live h1) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 164) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 164
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 166) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 166
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 170) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 170
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 175) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 175
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 180) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 180
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 185) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 185
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 190) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 190
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 193) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 193
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 196) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩] s (opbe04000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 196
   ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe04000000_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 201) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 104}), 5⟩] s (op498b542468 s) :=
 wrapperAt e.geometry (size os (buffers a)) 201
   ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 104}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b542468_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 206) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 206
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 211) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 211
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 216) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 216
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 221) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 221
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 226) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 226
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 231) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 231
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 236) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 236
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 241)
    (h1 : canonical (s.rip+5+(-566)) = true) :
   Runs a [observe s ⟨.call (.rel (-566)), 5⟩] s (ope8cafdffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 241
   ⟨.call (.rel (-566)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8cafdffff_eq s h.live h1) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 246) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 246
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 248) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 248
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 252) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 252
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 257) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 257
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 262) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 262
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 267) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 267
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 272) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 272
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 275) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 275
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 278) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 5), 5⟩] s (opbe05000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 278
   ⟨.mov .d (.reg .rsi) (.imm 5), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe05000000_eq s h.live) (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 283) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩] s (op498b542470 s) :=
 wrapperAt e.geometry (size os (buffers a)) 283
   ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b542470_eq s h.live) (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 288) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 288
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 293) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 293
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 298) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 298
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 303) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 303
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 308) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 308
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 313) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 313
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 318) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 318
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 323)
    (h1 : canonical (s.rip+5+(-648)) = true) :
   Runs a [observe s ⟨.call (.rel (-648)), 5⟩] s (ope878fdffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 323
   ⟨.call (.rel (-648)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope878fdffff_eq s h.live h1) (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 328) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 328
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 330) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 330
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site83 (e : Loaded load a) (h : At a s 334) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 334
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site84 (e : Loaded load a) (h : At a s 339) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 339
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site85 (e : Loaded load a) (h : At a s 344) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 344
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site86 (e : Loaded load a) (h : At a s 349) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 349
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site88 (e : Loaded load a) (h : At a s 354) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 354
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site89 (e : Loaded load a) (h : At a s 357) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 357
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site90 (e : Loaded load a) (h : At a s 360) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩] s (opbe06000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 360
   ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe06000000_eq s h.live) (.nil _)

theorem site91 (e : Loaded load a) (h : At a s 365) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩] s (op498b542470 s) :=
 wrapperAt e.geometry (size os (buffers a)) 365
   ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b542470_eq s h.live) (.nil _)

theorem site92 (e : Loaded load a) (h : At a s 370) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 370
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site93 (e : Loaded load a) (h : At a s 375) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 375
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site94 (e : Loaded load a) (h : At a s 380) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 380
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site95 (e : Loaded load a) (h : At a s 385) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 385
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site96 (e : Loaded load a) (h : At a s 390) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 390
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site97 (e : Loaded load a) (h : At a s 395) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 395
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site98 (e : Loaded load a) (h : At a s 400) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 400
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site99 (e : Loaded load a) (h : At a s 405)
    (h1 : canonical (s.rip+5+(-730)) = true) :
   Runs a [observe s ⟨.call (.rel (-730)), 5⟩] s (ope826fdffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 405
   ⟨.call (.rel (-730)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope826fdffff_eq s h.live h1) (.nil _)

theorem site100 (e : Loaded load a) (h : At a s 410) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 410
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site101 (e : Loaded load a) (h : At a s 412) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 412
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site103 (e : Loaded load a) (h : At a s 416) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 416
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site104 (e : Loaded load a) (h : At a s 421) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 421
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site105 (e : Loaded load a) (h : At a s 426) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 426
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site106 (e : Loaded load a) (h : At a s 431) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 431
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site108 (e : Loaded load a) (h : At a s 436) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 436
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site109 (e : Loaded load a) (h : At a s 439) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
 wrapperAt e.geometry (size os (buffers a)) 439
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) (.nil _)

theorem site110 (e : Loaded load a) (h : At a s 442) :
   Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 8), 5⟩] s (opbe08000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 442
   ⟨.mov .d (.reg .rsi) (.imm 8), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opbe08000000_eq s h.live) (.nil _)

theorem site111 (e : Loaded load a) (h : At a s 447) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 120}), 5⟩] s (op498b542478 s) :=
 wrapperAt e.geometry (size os (buffers a)) 447
   ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 120}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b542478_eq s h.live) (.nil _)

theorem site112 (e : Loaded load a) (h : At a s 452) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (op48897c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 452
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48897c2438_eq s h.live) (.nil _)

theorem site113 (e : Loaded load a) (h : At a s 457) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩] s (op4889742420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 457
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889742420_eq s h.live) (.nil _)

theorem site114 (e : Loaded load a) (h : At a s 462) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩] s (op4889542428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 462
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889542428_eq s h.live) (.nil _)

theorem site115 (e : Loaded load a) (h : At a s 467) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (op488d7c2420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 467
   ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7c2420_eq s h.live) (.nil _)

theorem site116 (e : Loaded load a) (h : At a s 472) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 472
   ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) (.nil _)

theorem site117 (e : Loaded load a) (h : At a s 477) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
 wrapperAt e.geometry (size os (buffers a)) 477
   ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site118 (e : Loaded load a) (h : At a s 482) :
   Runs a [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (op488d4c2440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 482
   ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d4c2440_eq s h.live) (.nil _)

theorem site119 (e : Loaded load a) (h : At a s 487)
    (h1 : canonical (s.rip+5+(-812)) = true) :
   Runs a [observe s ⟨.call (.rel (-812)), 5⟩] s (ope8d4fcffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 487
   ⟨.call (.rel (-812)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8d4fcffff_eq s h.live h1) (.nil _)

theorem site120 (e : Loaded load a) (h : At a s 492) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 492
   ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site121 (e : Loaded load a) (h : At a s 494) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) :=
 wrapperAt e.geometry (size os (buffers a)) 494
   ⟨.jcc .e 2, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7402_eq s h.live) (.nil _)

theorem site123 (e : Loaded load a) (h : At a s 498) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) :=
 wrapperAt e.geometry (size os (buffers a)) 498
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b7c2438_eq s h.live) (.nil _)

theorem site124 (e : Loaded load a) (h : At a s 503) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) :=
 wrapperAt e.geometry (size os (buffers a)) 503
   ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742448_eq s h.live) (.nil _)

theorem site125 (e : Loaded load a) (h : At a s 508) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) :=
 wrapperAt e.geometry (size os (buffers a)) 508
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b542440_eq s h.live) (.nil _)

theorem site126 (e : Loaded load a) (h : At a s 513) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 513
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site128 (e : Loaded load a) (h : At a s 518) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 518
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site129 (e : Loaded load a) (h : At a s 521) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax}) (.imm 12), 3⟩] s (opc6000c s) :=
 wrapperAt e.geometry (size os (buffers a)) 521
   ⟨.mov .b (.mem {base := some .rax}) (.imm 12), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc6000c_eq s h.live) (.nil _)

theorem site130 (e : Loaded load a) (h : At a s 524) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.imm 0), 4⟩] s (opc6400100 s) :=
 wrapperAt e.geometry (size os (buffers a)) 524
   ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.imm 0), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc6400100_eq s h.live) (.nil _)

theorem site131 (e : Loaded load a) (h : At a s 528) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.imm 15), 4⟩] s (opc640020f s) :=
 wrapperAt e.geometry (size os (buffers a)) 528
   ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.imm 15), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc640020f_eq s h.live) (.nil _)

theorem site132 (e : Loaded load a) (h : At a s 532) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax, disp := 3}) (.imm 8), 4⟩] s (opc6400308 s) :=
 wrapperAt e.geometry (size os (buffers a)) 532
   ⟨.mov .b (.mem {base := some .rax, disp := 3}) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc6400308_eq s h.live) (.nil _)

theorem site133 (e : Loaded load a) (h : At a s 536) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rax, disp := 4}, 4⟩] s (op488d7804 s) :=
 wrapperAt e.geometry (size os (buffers a)) 536
   ⟨.lea .q .rdi {base := some .rax, disp := 4}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7804_eq s h.live) (.nil _)

theorem site134 (e : Loaded load a) (h : At a s 540) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩] s (op488d7360 s) :=
 wrapperAt e.geometry (size os (buffers a)) 540
   ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7360_eq s h.live) (.nil _)

theorem site135 (e : Loaded load a) (h : At a s 544) :
   Runs a [observe s ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩] s (opba08000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 544
   ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opba08000000_eq s h.live) (.nil _)

theorem site136 (e : Loaded load a) (h : At a s 549) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 549
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site138 (e : Loaded load a) (h : At a s 554) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 554
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site139 (e : Loaded load a) (h : At a s 557) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩] s (op48837b1000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 557
   ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48837b1000_eq s h.live) (.nil _)

theorem site140 (e : Loaded load a) (h : At a s 562) :
   Runs a [observe s ⟨.jcc .e 32, 2⟩] s (op7420 s) :=
 wrapperAt e.geometry (size os (buffers a)) 562
   ⟨.jcc .e 32, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7420_eq s h.live) (.nil _)

theorem site141 (e : Loaded load a) (h : At a s 564) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩] s (opc60000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 564
   ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc60000_eq s h.live) (.nil _)

theorem site142 (e : Loaded load a) (h : At a s 567) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 232}), 7⟩] s (op488b93e8000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 567
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 232}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b93e8000000_eq s h.live) (.nil _)

theorem site143 (e : Loaded load a) (h : At a s 574) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rdx), 3⟩] s (op885001 s) :=
 wrapperAt e.geometry (size os (buffers a)) 574
   ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op885001_eq s h.live) (.nil _)

theorem site144 (e : Loaded load a) (h : At a s 577) :
   Runs a [observe s ⟨.lea .q .rdi {base := some .rax, disp := 2}, 4⟩] s (op488d7802 s) :=
 wrapperAt e.geometry (size os (buffers a)) 577
   ⟨.lea .q .rdi {base := some .rax, disp := 2}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d7802_eq s h.live) (.nil _)

theorem site145 (e : Loaded load a) (h : At a s 581) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rbx, disp := 240}, 7⟩] s (op488db3f0000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 581
   ⟨.lea .q .rsi {base := some .rbx, disp := 240}, 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488db3f0000000_eq s h.live) (.nil _)

theorem site146 (e : Loaded load a) (h : At a s 588) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 588
   ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889d1_eq s h.live) (.nil _)

theorem site148 (e : Loaded load a) (h : At a s 593) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 593
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889f8_eq s h.live) (.nil _)

theorem site149 (e : Loaded load a) (h : At a s 596) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩] s (op4c29e8 s) :=
 wrapperAt e.geometry (size os (buffers a)) 596
   ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c29e8_eq s h.live) (.nil _)

theorem site150 (e : Loaded load a) (h : At a s 599) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩] s (op4883e808 s) :=
 wrapperAt e.geometry (size os (buffers a)) 599
   ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883e808_eq s h.live) (.nil _)

theorem site151 (e : Loaded load a) (h : At a s 603) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩] s (op49894500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 603
   ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49894500_eq s h.live) (.nil _)

theorem site152 (e : Loaded load a) (h : At a s 607) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 607
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site153 (e : Loaded load a) (h : At a s 609) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩] s (op4883c468 s) :=
 wrapperAt e.geometry (size os (buffers a)) 609
   ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c468_eq s h.live) (.nil _)

theorem site154 (e : Loaded load a) (h : At a s 613) :
   Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
 wrapperAt e.geometry (size os (buffers a)) 613
   ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site155 (e : Loaded load a) (h : At a s 615) :
   Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
 wrapperAt e.geometry (size os (buffers a)) 615
   ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site156 (e : Loaded load a) (h : At a s 617) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 617
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site157 (e : Loaded load a) (h : At a s 618) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 618
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site158 (e : Loaded load a) (h : At a s 619)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 619
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.TPWrite.X86_64
