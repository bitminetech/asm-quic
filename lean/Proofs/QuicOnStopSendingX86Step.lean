import Proofs.QuicOnStopSendingX86Bytes
namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩] s (op4889fb s) :=
  wrapperAt e.geometry (size os (buffers a)) 4
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889fb_eq s h.live) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 7) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩] s (op4889d5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 7
    ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889d5_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 10) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩] s (op4c8b6610 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c8b6610_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 14)
    (h1 : canonical (s.rip+5+(-1315)) = true) :
    Runs a [observe s ⟨.call (.rel (-1315)), 5⟩] s (ope8ddfaffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 14
    ⟨.call (.rel (-1315)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8ddfaffff_eq s h.live h1) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 19) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b4d08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 19
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4d08_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩] s (op4885c9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c9_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 26) :
    Runs a [observe s ⟨.jcc .e 58, 2⟩] s (op743a s) :=
  wrapperAt e.geometry (size os (buffers a)) 26
    ⟨.jcc .e 58, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op743a_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 28) :
    Runs a [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩] s (op4801d9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 28
    ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801d9_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 31) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩] s (op488b5130 s) :=
  wrapperAt e.geometry (size os (buffers a)) 31
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5130_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 35) :
    Runs a [observe s ⟨.bin .test .d (.reg .rdx) (.imm 2048), 6⟩] s (opf7c200080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 35
    ⟨.bin .test .d (.reg .rdx) (.imm 2048), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opf7c200080000_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 41) :
    Runs a [observe s ⟨.jcc .ne 43, 2⟩] s (op752b s) :=
  wrapperAt e.geometry (size os (buffers a)) 41
    ⟨.jcc .ne 43, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op752b_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 43) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r12), 4⟩] s (op4c896138 s) :=
  wrapperAt e.geometry (size os (buffers a)) 43
    ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r12), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896138_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 47) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r12), 4⟩] s (op4c896140 s) :=
  wrapperAt e.geometry (size os (buffers a)) 47
    ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r12), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4c896140_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 51) :
    Runs a [observe s ⟨.bin .or .q (.reg .rdx) (.imm 2560), 7⟩] s (op4881ca000a0000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 51
    ⟨.bin .or .q (.reg .rdx) (.imm 2560), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4881ca000a0000_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 58) :
    Runs a [observe s ⟨.bin .test .d (.reg .rdx) (.imm 16384), 6⟩] s (opf7c200400000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 58
    ⟨.bin .test .d (.reg .rdx) (.imm 16384), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opf7c200400000_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.jcc .ne 4, 2⟩] s (op7504 s) :=
  wrapperAt e.geometry (size os (buffers a)) 64
    ⟨.jcc .ne 4, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7504_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 66) :
    Runs a [observe s ⟨.bin .or .q (.reg .rdx) (.imm 8), 4⟩] s (op4883ca08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 66
    ⟨.bin .or .q (.reg .rdx) (.imm 8), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ca08_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 70) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rdx), 4⟩] s (op48895130 s) :=
  wrapperAt e.geometry (size os (buffers a)) 70
    ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895130_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 74) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 74
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 77) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩] s (op488d7508 s) :=
  wrapperAt e.geometry (size os (buffers a)) 77
    ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7508_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 81)
    (h1 : canonical (s.rip+5+(-2550)) = true) :
    Runs a [observe s ⟨.call (.rel (-2550)), 5⟩] s (ope80af6ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 81
    ⟨.call (.rel (-2550)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope80af6ffff_eq s h.live h1) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 86
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 88
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 89) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 89
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 90)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnStopSending.X86_64
