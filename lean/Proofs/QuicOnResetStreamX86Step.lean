import Proofs.QuicOnResetStreamX86Bytes
namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩] s (op4989f4 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4989f4_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 13)
    (h1 : canonical (s.rip+5+(-1106)) = true) :
    Runs a [observe s ⟨.call (.rel (-1106)), 5⟩] s (ope8aefbffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 13
    ⟨.call (.rel (-1106)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8aefbffff_eq s h.live h1) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 18) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b7d08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 18
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b7d08_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 22) :
    Runs a [observe s ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩] s (op4885ff s) :=
  wrapperAt e.geometry (size os (buffers a)) 22
    ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885ff_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 25) :
    Runs a [observe s ⟨.jcc .e 122, 2⟩] s (op747a s) :=
  wrapperAt e.geometry (size os (buffers a)) 25
    ⟨.jcc .e 122, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op747a_eq s h.live) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 27) :
    Runs a [observe s ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4801df s) :=
  wrapperAt e.geometry (size os (buffers a)) 27
    ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801df_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.bin .test .q (.mem {base := some .rdi, disp := 48}) (.imm 256), 8⟩] s (op48f7473000010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 30
    ⟨.bin .test .q (.mem {base := some .rdi, disp := 48}) (.imm 256), 8⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48f7473000010000_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 38) :
    Runs a [observe s ⟨.jcc .ne 109, 2⟩] s (op756d s) :=
  wrapperAt e.geometry (size os (buffers a)) 38
    ⟨.jcc .ne 109, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op756d_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩] s (op498b3424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 40
    ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b3424_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 44) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩] s (op4801de s) :=
  wrapperAt e.geometry (size os (buffers a)) 44
    ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801de_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 47) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩] s (op498d542418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 47
    ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498d542418_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 52) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩] s (op4889e9 s) :=
  wrapperAt e.geometry (size os (buffers a)) 52
    ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889e9_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 55)
    (h1 : canonical (s.rip+5+(-844)) = true) :
    Runs a [observe s ⟨.call (.rel (-844)), 5⟩] s (ope8b4fcffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 55
    ⟨.call (.rel (-844)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8b4fcffff_eq s h.live h1) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 0), 5⟩] s (op48837d0000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 60
    ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 0), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48837d0000_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 65) :
    Runs a [observe s ⟨.jcc .ne 82, 2⟩] s (op7552 s) :=
  wrapperAt e.geometry (size os (buffers a)) 65
    ⟨.jcc .ne 82, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7552_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩] s (op488b7d08 s) :=
  wrapperAt e.geometry (size os (buffers a)) 67
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b7d08_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 71) :
    Runs a [observe s ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4801df s) :=
  wrapperAt e.geometry (size os (buffers a)) 71
    ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801df_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 74) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩] s (op498b3424 s) :=
  wrapperAt e.geometry (size os (buffers a)) 74
    ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b3424_eq s h.live) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 78) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩] s (op4801de s) :=
  wrapperAt e.geometry (size os (buffers a)) 78
    ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801de_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 81) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩] s (op498b4c2410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 81
    ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b4c2410_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 86) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rcx), 4⟩] s (op48894f38 s) :=
  wrapperAt e.geometry (size os (buffers a)) 86
    ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rcx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894f38_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 90) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 24}), 5⟩] s (op498b442418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 90
    ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 24}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op498b442418_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 95) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩] s (op4889c1 s) :=
  wrapperAt e.geometry (size os (buffers a)) 95
    ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889c1_eq s h.live) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 98) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 312}), 7⟩] s (op482b8f38010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 98
    ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 312}), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op482b8f38010000_eq s h.live) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 105) :
    Runs a [observe s ⟨.bin .add .q (.mem {base := some .rsi, disp := 2144}) (.reg .rcx), 7⟩] s (op48018e60080000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 105
    ⟨.bin .add .q (.mem {base := some .rsi, disp := 2144}) (.reg .rcx), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48018e60080000_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 112) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 312}) (.reg .rax), 7⟩] s (op48898738010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 112
    ⟨.mov .q (.mem {base := some .rdi, disp := 312}) (.reg .rax), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48898738010000_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 119) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩] s (op488b4730 s) :=
  wrapperAt e.geometry (size os (buffers a)) 119
    ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4730_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 123) :
    Runs a [observe s ⟨.bin .or .q (.reg .rax) (.imm 264), 6⟩] s (op480d08010000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 123
    ⟨.bin .or .q (.reg .rax) (.imm 264), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op480d08010000_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 129) :
    Runs a [observe s ⟨.bin .and .q (.reg .rax) (.imm (-5)), 4⟩] s (op4883e0fb s) :=
  wrapperAt e.geometry (size os (buffers a)) 129
    ⟨.bin .and .q (.reg .rax) (.imm (-5)), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883e0fb_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 133) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩] s (op48894730 s) :=
  wrapperAt e.geometry (size os (buffers a)) 133
    ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894730_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 137) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 137
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩] s (op488d7508 s) :=
  wrapperAt e.geometry (size os (buffers a)) 140
    ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7508_eq s h.live) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 144)
    (h1 : canonical (s.rip+5+(-2277)) = true) :
    Runs a [observe s ⟨.call (.rel (-2277)), 5⟩] s (ope81bf7ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 144
    ⟨.call (.rel (-2277)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope81bf7ffff_eq s h.live h1) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 151) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 151
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 152) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 152
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 153)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 153
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnResetStream.X86_64
