import Proofs.QuicOnOpenStreamX86Bytes
namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩] s (op4883ec48 s) :=
  wrapperAt e.geometry (size os (buffers a)) 2
    ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883ec48_eq s h.live) (.nil _)

theorem site3 (e : Loaded load a) (h : At a s 6) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩] s (op48893c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 6
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48893c24_eq s h.live) (.nil _)

theorem site4 (e : Loaded load a) (h : At a s 10) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩] s (op4889f3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 10
    ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889f3_eq s h.live) (.nil _)

theorem site5 (e : Loaded load a) (h : At a s 13) :
    Runs a [observe s ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩] s (op4889d5 s) :=
  wrapperAt e.geometry (size os (buffers a)) 13
    ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889d5_eq s h.live) (.nil _)

theorem site6 (e : Loaded load a) (h : At a s 16) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩] s (op488d7710 s) :=
  wrapperAt e.geometry (size os (buffers a)) 16
    ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d7710_eq s h.live) (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 20
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (op488d542408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 23
    ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542408_eq s h.live) (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 28)
    (h1 : canonical (s.rip+5+(-46513)) = true) :
    Runs a [observe s ⟨.call (.rel (-46513)), 5⟩] s (ope84f4affff s) :=
  wrapperAt e.geometry (size os (buffers a)) 28
    ⟨.call (.rel (-46513)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope84f4affff_eq s h.live h1) (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 33) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (op488b442408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 33
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442408_eq s h.live) (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 38) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 38
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 41) :
    Runs a [observe s ⟨.jcc .e 65, 2⟩] s (op7441 s) :=
  wrapperAt e.geometry (size os (buffers a)) 41
    ⟨.jcc .e 65, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7441_eq s h.live) (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 43) :
    Runs a [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, index := some .rax, disp := 8}) (.imm 2), 6⟩] s (op48837c030802 s) :=
  wrapperAt e.geometry (size os (buffers a)) 43
    ⟨.bin .cmp .q (.mem {base := some .rbx, index := some .rax, disp := 8}) (.imm 2), 6⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48837c030802_eq s h.live) (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 49) :
    Runs a [observe s ⟨.jcc .ne 57, 2⟩] s (op7539 s) :=
  wrapperAt e.geometry (size os (buffers a)) 49
    ⟨.jcc .ne 57, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op7539_eq s h.live) (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 51) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩] s (op48c7c0ffffffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 51
    ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48c7c0ffffffff_eq s h.live) (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 58) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩] s (op4889442410 s) :=
  wrapperAt e.geometry (size os (buffers a)) 58
    ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889442410_eq s h.live) (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 63) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 63
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 24}), 4⟩] s (op488b4918 s) :=
  wrapperAt e.geometry (size os (buffers a)) 67
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b4918_eq s h.live) (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 71) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩] s (op48894c2418 s) :=
  wrapperAt e.geometry (size os (buffers a)) 71
    ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48894c2418_eq s h.live) (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 76) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 76
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 79) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (op488d742408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 79
    ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742408_eq s h.live) (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 84)
    (h1 : canonical (s.rip+5+(-841)) = true) :
    Runs a [observe s ⟨.call (.rel (-841)), 5⟩] s (ope8b7fcffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 84
    ⟨.call (.rel (-841)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope8b7fcffff_eq s h.live h1) (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 89) :
    Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 89
    ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op85c0_eq s h.live) (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 91) :
    Runs a [observe s ⟨.jcc .ne 15, 2⟩] s (op750f s) :=
  wrapperAt e.geometry (size os (buffers a)) 91
    ⟨.jcc .ne 15, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op750f_eq s h.live) (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 93) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (op4889df s) :=
  wrapperAt e.geometry (size os (buffers a)) 93
    ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889df_eq s h.live) (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 96) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (op488d742408 s) :=
  wrapperAt e.geometry (size os (buffers a)) 96
    ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742408_eq s h.live) (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 101)
    (h1 : canonical (s.rip+5+(-218)) = true) :
    Runs a [observe s ⟨.call (.rel (-218)), 5⟩] s (ope826ffffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 101
    ⟨.call (.rel (-218)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope826ffffff_eq s h.live h1) (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 106)
    (h1 : canonical (s.rip+2+(73)) = true) :
    Runs a [observe s ⟨.jmp (.rel 73), 2⟩] s (opeb49 s) :=
  wrapperAt e.geometry (size os (buffers a)) 106
    ⟨.jmp (.rel 73), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opeb49_eq s h.live h1) (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 108) :
    Runs a [observe s ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩] s (opbf06000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 108
    ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opbf06000000_eq s h.live) (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 113) :
    Runs a [observe s ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩] s (opbe28000000 s) :=
  wrapperAt e.geometry (size os (buffers a)) 113
    ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opbe28000000_eq s h.live) (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 118) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩] s (op48897c2420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 118
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48897c2420_eq s h.live) (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 123) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩] s (op4889742428 s) :=
  wrapperAt e.geometry (size os (buffers a)) 123
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889742428_eq s h.live) (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 128) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (op4889ef s) :=
  wrapperAt e.geometry (size os (buffers a)) 128
    ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4889ef_eq s h.live) (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 131) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (size os (buffers a)) 131
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 136) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (op488d542430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 136
    ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488d542430_eq s h.live) (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 141)
    (h1 : canonical (s.rip+5+(-46818)) = true) :
    Runs a [observe s ⟨.call (.rel (-46818)), 5⟩] s (ope81e49ffff s) :=
  wrapperAt e.geometry (size os (buffers a)) 141
    ⟨.call (.rel (-46818)), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (ope81e49ffff_eq s h.live h1) (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 146) :
    Runs a [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (op4885c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 146
    ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4885c0_eq s h.live) (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 149) :
    Runs a [observe s ⟨.jcc .ne 30, 2⟩] s (op751e s) :=
  wrapperAt e.geometry (size os (buffers a)) 149
    ⟨.jcc .ne 30, 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op751e_eq s h.live) (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 151) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b442430 s) :=
  wrapperAt e.geometry (size os (buffers a)) 151
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b442430_eq s h.live) (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 156) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .rbp), 3⟩] s (op4801e8 s) :=
  wrapperAt e.geometry (size os (buffers a)) 156
    ⟨.bin .add .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4801e8_eq s h.live) (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 159) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩] s (op488b0c24 s) :=
  wrapperAt e.geometry (size os (buffers a)) 159
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b0c24_eq s h.live) (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 163) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 16}), 4⟩] s (op488b5110 s) :=
  wrapperAt e.geometry (size os (buffers a)) 163
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 16}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5110_eq s h.live) (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 167) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rdx), 4⟩] s (op48895018 s) :=
  wrapperAt e.geometry (size os (buffers a)) 167
    ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895018_eq s h.live) (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 171) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩] s (op488b5118 s) :=
  wrapperAt e.geometry (size os (buffers a)) 171
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op488b5118_eq s h.live) (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 175) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx), 4⟩] s (op48895020 s) :=
  wrapperAt e.geometry (size os (buffers a)) 175
    ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op48895020_eq s h.live) (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 179) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (size os (buffers a)) 179
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 181) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩] s (op4883c448 s) :=
  wrapperAt e.geometry (size os (buffers a)) 181
    ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op4883c448_eq s h.live) (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 185) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (size os (buffers a)) 185
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 186) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (size os (buffers a)) 186
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 187)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (size os (buffers a)) 187
    ⟨.ret, 1⟩ (by decide) (Framed.text e h.frame).wrapper
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h1) (.nil _)

end Quic.OnOpenStream.X86_64
