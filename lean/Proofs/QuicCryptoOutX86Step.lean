import Proofs.QuicCryptoOutX86Scalar
import Proofs.QuicCryptoOutX86Bytes
namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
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
   Runs a [observe s ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩] s (op4989f5 s) :=
 wrapperAt e.geometry (size os (buffers a)) 13
   ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4989f5_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
   Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}), 3⟩] s (op4c8b22 s) :=
 wrapperAt e.geometry (size os (buffers a)) 16
   ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c8b22_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 19) :
   Runs a [observe s ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩] s (op4901dc s) :=
 wrapperAt e.geometry (size os (buffers a)) 19
   ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4901dc_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 22) :
   Runs a [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 8}), 4⟩] s (op488b6a08 s) :=
 wrapperAt e.geometry (size os (buffers a)) 22
   ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b6a08_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 26) :
   Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩] s (op4801dd s) :=
 wrapperAt e.geometry (size os (buffers a)) 26
   ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801dd_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 29) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩] s (op488b5210 s) :=
 wrapperAt e.geometry (size os (buffers a)) 29
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b5210_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 33) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩] s (op48891424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 33
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48891424_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 37) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 4080), 7⟩] s (op4881faf00f0000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 37
   ⟨.bin .cmp .q (.reg .rdx) (.imm 4080), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4881faf00f0000_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 44) :
   Runs a [observe s ⟨.jcc .a 190, 6⟩] s (op0f87be000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 44
   ⟨.jcc .a 190, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f87be000000_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 50) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.imm 7440), 7⟩] s (op48c7c1101d0000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 50
   ⟨.mov .q (.reg .rcx) (.imm 7440), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c1101d0000_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 57) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4829d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 57
   ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4829d1_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 60) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbp}) (.reg .rcx), 4⟩] s (op48394d00 s) :=
 wrapperAt e.geometry (size os (buffers a)) 60
   ⟨.bin .cmp .q (.mem {base := some .rbp}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48394d00_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 64) :
   Runs a [observe s ⟨.jcc .a 170, 6⟩] s (op0f87aa000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 64
   ⟨.jcc .a 170, 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op0f87aa000000_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 70) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .r12}) (.imm 0), 5⟩] s (op49833c2400 s) :=
 wrapperAt e.geometry (size os (buffers a)) 70
   ⟨.bin .cmp .q (.mem {base := some .r12}) (.imm 0), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49833c2400_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 75) :
   Runs a [observe s ⟨.jcc .ne 61, 2⟩] s (op753d s) :=
 wrapperAt e.geometry (size os (buffers a)) 75
   ⟨.jcc .ne 61, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op753d_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 77) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4080), 9⟩] s (op48c7442410f00f0000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 77
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4080), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7442410f00f0000_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 86) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
 wrapperAt e.geometry (size os (buffers a)) 86
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 89) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩] s (op488d742410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 89
   ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d742410_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 94) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩] s (op488d542418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 94
   ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d542418_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 99)
    (h1 : canonical (s.rip+5+(-21432)) = true) :
   Runs a [observe s ⟨.call (.rel (-21432)), 5⟩] s (ope848acffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 99
   ⟨.call (.rel (-21432)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope848acffff_eq s h.live h1) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 104) :
   Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op488b442418 s) :=
 wrapperAt e.geometry (size os (buffers a)) 104
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b442418_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 109) :
   Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 109
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 112) :
   Runs a [observe s ⟨.jcc .e 119, 2⟩] s (op7477 s) :=
 wrapperAt e.geometry (size os (buffers a)) 112
   ⟨.jcc .e 119, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7477_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 114) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩] s (op49890424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 114
   ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49890424_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 118) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 0), 9⟩] s (op49c744240800000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 118
   ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c744240800000000_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 127) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.imm 0), 9⟩] s (op49c744241000000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 127
   ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49c744241000000000_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 136)
    (h1 : canonical (s.rip+2+(17)) = true) :
   Runs a [observe s ⟨.jmp (.rel 17), 2⟩] s (opeb11 s) :=
 wrapperAt e.geometry (size os (buffers a)) 136
   ⟨.jmp (.rel 17), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb11_eq s h.live h1) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 138) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.imm 4080), 7⟩] s (op48c7c1f00f0000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 138
   ⟨.mov .q (.reg .rcx) (.imm 4080), 7⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c7c1f00f0000_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 145) :
   Runs a [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4829d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 145
   ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4829d1_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 148) :
   Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩] s (op49394c2408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 148
   ⟨.bin .cmp .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49394c2408_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 153) :
   Runs a [observe s ⟨.jcc .a 85, 2⟩] s (op7755 s) :=
 wrapperAt e.geometry (size os (buffers a)) 153
   ⟨.jcc .a 85, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7755_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 155) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩] s (op48c744240800000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 155
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op48c744240800000000_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 164) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (op4889ef s) :=
 wrapperAt e.geometry (size os (buffers a)) 164
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4889ef_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 167) :
   Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (op4c89ee s) :=
 wrapperAt e.geometry (size os (buffers a)) 167
   ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4c89ee_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 170) :
   Runs a [observe s ⟨.lea .q .rdx {base := some .rsp}, 4⟩] s (op488d1424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 170
   ⟨.lea .q .rdx {base := some .rsp}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488d1424_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 174)
    (h1 : canonical (s.rip+5+(-2067)) = true) :
   Runs a [observe s ⟨.call (.rel (-2067)), 5⟩] s (ope8edf7ffff s) :=
 wrapperAt e.geometry (size os (buffers a)) 174
   ⟨.call (.rel (-2067)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (ope8edf7ffff_eq s h.live h1) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 179) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .r12}), 4⟩] s (op498b3c24 s) :=
 wrapperAt e.geometry (size os (buffers a)) 179
   ⟨.mov .q (.reg .rdi) (.mem {base := some .r12}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b3c24_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 183) :
   Runs a [observe s ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4801df s) :=
 wrapperAt e.geometry (size os (buffers a)) 183
   ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801df_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 186) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩] s (op498b4c2408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 186
   ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op498b4c2408_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 191) :
   Runs a [observe s ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩] s (op4801cf s) :=
 wrapperAt e.geometry (size os (buffers a)) 191
   ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801cf_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 194) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩] s (op488b1424 s) :=
 wrapperAt e.geometry (size os (buffers a)) 194
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op488b1424_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 198) :
   Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4801d1 s) :=
 wrapperAt e.geometry (size os (buffers a)) 198
   ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4801d1_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 201) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 201
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 203) :
   Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩] s (op4839d0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 203
   ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4839d0_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 206) :
   Runs a [observe s ⟨.jcc .e 16, 2⟩] s (op7410 s) :=
 wrapperAt e.geometry (size os (buffers a)) 206
   ⟨.jcc .e 16, 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op7410_eq s h.live) (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 208) :
   Runs a [observe s ⟨.movx .zero .q .b .r8 (.mem {base := some .r13, index := some .rax}), 6⟩] s (op4d0fb6440500 s) :=
 wrapperAt e.geometry (size os (buffers a)) 208
   ⟨.movx .zero .q .b .r8 (.mem {base := some .r13, index := some .rax}), 6⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4d0fb6440500_eq s h.live) (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 214) :
   Runs a [observe s ⟨.mov .b (.mem {base := some .rdi, index := some .rax}) (.reg .r8), 4⟩] s (op44880407 s) :=
 wrapperAt e.geometry (size os (buffers a)) 214
   ⟨.mov .b (.mem {base := some .rdi, index := some .rax}) (.reg .r8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op44880407_eq s h.live) (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 218) :
   Runs a [observe s ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩] s (op4883c001 s) :=
 wrapperAt e.geometry (size os (buffers a)) 218
   ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c001_eq s h.live) (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 222)
    (h1 : canonical (s.rip+2+(-21)) = true) :
   Runs a [observe s ⟨.jmp (.rel (-21)), 2⟩] s (opebeb s) :=
 wrapperAt e.geometry (size os (buffers a)) 222
   ⟨.jmp (.rel (-21)), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opebeb_eq s h.live h1) (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 224) :
   Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩] s (op49894c2408 s) :=
 wrapperAt e.geometry (size os (buffers a)) 224
   ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op49894c2408_eq s h.live) (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 229) :
   Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
 wrapperAt e.geometry (size os (buffers a)) 229
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 231)
    (h1 : canonical (s.rip+2+(12)) = true) :
   Runs a [observe s ⟨.jmp (.rel 12), 2⟩] s (opeb0c s) :=
 wrapperAt e.geometry (size os (buffers a)) 231
   ⟨.jmp (.rel 12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb0c_eq s h.live h1) (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 233) :
   Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 2), 5⟩] s (opb802000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 233
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opb802000000_eq s h.live) (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 238)
    (h1 : canonical (s.rip+2+(5)) = true) :
   Runs a [observe s ⟨.jmp (.rel 5), 2⟩] s (opeb05 s) :=
 wrapperAt e.geometry (size os (buffers a)) 238
   ⟨.jmp (.rel 5), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opeb05_eq s h.live h1) (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 240) :
   Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (opb801000000 s) :=
 wrapperAt e.geometry (size os (buffers a)) 240
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opb801000000_eq s h.live) (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 245) :
   Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
 wrapperAt e.geometry (size os (buffers a)) 245
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 249) :
   Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
 wrapperAt e.geometry (size os (buffers a)) 249
   ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 251) :
   Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
 wrapperAt e.geometry (size os (buffers a)) 251
   ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 253) :
   Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
 wrapperAt e.geometry (size os (buffers a)) 253
   ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 254) :
   Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
 wrapperAt e.geometry (size os (buffers a)) 254
   ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 255)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
   Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
 wrapperAt e.geometry (size os (buffers a)) 255
   ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
   h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.CryptoOut.X86_64
