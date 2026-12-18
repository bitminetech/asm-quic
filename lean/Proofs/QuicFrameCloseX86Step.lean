import Proofs.QuicFrameCloseX86Bytes
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩] s (op4889d3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889d3_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩] s (op4889cd s) :=
  wrapperAt e.geometry (size os (buffers a)) 13
    ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889cd_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 16) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩] s (op4989f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 16
    ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989f4_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 19) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩] s (op4889e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 19
    ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e2_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 22)
    (h1 : canonical (s.rip+5+(-1611)) = true) :
    Runs a [observe s ⟨.call (.rel (-1611)), 5⟩] s (ope8b5f9ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 22
    ⟨.call (.rel (-1611)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8b5f9ffff_eq s h.live h1) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 27) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 27
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.jcc .ne 59, 2⟩] s (op753b s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.jcc .ne 59, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op753b_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 32) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 8}), 5⟩] s (op498b442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 32
    ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b442408_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 37) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩] s (op482b442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 37
    ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op482b442418_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 42) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩] s (op483b442410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 42
    ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op483b442410_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 47) :
    Runs a [observe s ⟨.jcc .b 37, 2⟩] s (op7225 s) :=
  wrapperAt e.geometry (size os (buffers a)) 47
    ⟨.jcc .b 37, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7225_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 49) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 88}) (.imm 2), 8⟩] s (op48c7435802000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 49
    ⟨.mov .q (.mem {base := some .rbx, disp := 88}) (.imm 2), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c7435802000000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 57) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 57
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (op4889ee s) :=
  wrapperAt e.geometry (size os (buffers a)) 60
    ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889ee_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 63) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩] s (op4889e2 s) :=
  wrapperAt e.geometry (size os (buffers a)) 63
    ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e2_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 66) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .r12, disp := 16}) (.imm 28), 6⟩] s (op49837c24101c s) :=
  wrapperAt e.geometry (size os (buffers a)) 66
    ⟨.bin .cmp .q (.mem {base := some .r12, disp := 16}) (.imm 28), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op49837c24101c_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 72) :
    Runs a [observe s ⟨.jcc .e 5, 2⟩] s (op7405 s) :=
  wrapperAt e.geometry (size os (buffers a)) 72
    ⟨.jcc .e 5, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7405_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 74) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (op488d542408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 74
    ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542408_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 79)
    (h1 : canonical (s.rip+5+(-21268)) = true) :
    Runs a [observe s ⟨.call (.rel (-21268)), 5⟩] s (ope8ecacffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 79
    ⟨.call (.rel (-21268)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8ecacffff_eq s h.live h1) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 84)
    (h1 : canonical (s.rip+2+(5)) = true) :
    Runs a [observe s ⟨.jmp (.rel 5), 2⟩] s (opeb05 s) :=
  wrapperAt e.geometry (size os (buffers a)) 84
    ⟨.jmp (.rel 5), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb05_eq s h.live h1) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.mov .d (.reg .rax) (.imm 2), 5⟩] s (opb802000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 86
    ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opb802000000_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 91) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩] s (op4883c428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 91
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c428_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 95) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (size os (buffers a)) 95
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 97) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 97
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 99) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 99
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 100) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 100
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 101)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.FrameClose.X86_64
