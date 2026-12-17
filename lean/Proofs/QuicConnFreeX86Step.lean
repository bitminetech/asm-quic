import Proofs.QuicConnFreeX86Bytes
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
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
    Runs a [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩] s (op4883ec48 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 10
    ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883ec48_eq s h.live) trivial (.nil _)

theorem site7 (e : Loaded load a) (h : At a s 14) :
    Runs a [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (op4989ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 14
    ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4989ff_eq s h.live) trivial (.nil _)

theorem site8 (e : Loaded load a) (h : At a s 17) :
    Runs a [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (op488b1e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 17
    ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b1e_eq s h.live) trivial (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (op4c01fb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 20
    ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c01fb_eq s h.live) trivial (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 23) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩] s (op488bbbf0070000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 23
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488bbbf0070000_eq s h.live) trivial (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 30) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 30
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 35) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 35
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 40) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 40
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 43)
    (h0 : canonical (s.rip+5+(-39456)) = true) :
    Runs a [observe s ⟨.call (.rel (-39456)), 5⟩] s (ope8e065ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 43
    ⟨.call (.rel (-39456)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8e065ffff_eq s h.live h0) trivial (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 2192}), 7⟩] s (op4c8bab90080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 48
    ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 2192}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c8bab90080000_eq s h.live) trivial (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 55) :
    Runs a [observe s ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩] s (op4d85ed s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 55
    ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4d85ed_eq s h.live) trivial (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 58) :
    Runs a [observe s ⟨.jcc .e 62, 2⟩] s (op743e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 58
    ⟨.jcc .e 62, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op743e_eq s h.live) trivial (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩] s (op488b8398080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 60
    ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b8398080000_eq s h.live) trivial (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩] s (op48c1e007 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 67
    ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48c1e007_eq s h.live) trivial (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 71) :
    Runs a [observe s ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩] s (op4c01e8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 71
    ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c01e8_eq s h.live) trivial (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 74) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, index := some .rax}), 4⟩] s (op498b3c07 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 74
    ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, index := some .rax}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498b3c07_eq s h.live) trivial (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 78) :
    Runs a [observe s ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩] s (op4885ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 78
    ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4885ff_eq s h.live) trivial (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 81) :
    Runs a [observe s ⟨.jcc .e 18, 2⟩] s (op7412 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 81
    ⟨.jcc .e 18, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op7412_eq s h.live) trivial (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 83) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 83
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 88) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 88
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 93) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 93
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 96)
    (h0 : canonical (s.rip+5+(-39509)) = true) :
    Runs a [observe s ⟨.call (.rel (-39509)), 5⟩] s (ope8ab65ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 96
    ⟨.call (.rel (-39509)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8ab65ffff_eq s h.live h0) trivial (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 101) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩] s (op4c89ef s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 101
    ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ef_eq s h.live) trivial (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 104
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 109) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 109
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 114) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 114
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 117)
    (h0 : canonical (s.rip+5+(-39530)) = true) :
    Runs a [observe s ⟨.call (.rel (-39530)), 5⟩] s (ope89665ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 117
    ⟨.call (.rel (-39530)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope89665ffff_eq s h.live h0) trivial (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 122) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 328}), 7⟩] s (op488bbb48010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 122
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 328}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488bbb48010000_eq s h.live) trivial (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 129) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 129
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 134) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 134
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 139) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 139
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 142)
    (h0 : canonical (s.rip+5+(-39555)) = true) :
    Runs a [observe s ⟨.call (.rel (-39555)), 5⟩] s (ope87d65ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 142
    ⟨.call (.rel (-39555)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope87d65ffff_eq s h.live h0) trivial (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 147) :
    Runs a [observe s ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩] s (op488dab58010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 147
    ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488dab58010000_eq s h.live) trivial (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 154) :
    Runs a [observe s ⟨.mov .d (.reg .r12) (.imm 3), 6⟩] s (op41bc03000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 154
    ⟨.mov .d (.reg .r12) (.imm 3), 6⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op41bc03000000_eq s h.live) trivial (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 160) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 368}), 7⟩] s (op488bbd70010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 160
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 368}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488bbd70010000_eq s h.live) trivial (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 167) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 167
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 172) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 172
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 177) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 177
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 180)
    (h0 : canonical (s.rip+5+(-39593)) = true) :
    Runs a [observe s ⟨.call (.rel (-39593)), 5⟩] s (ope85765ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 180
    ⟨.call (.rel (-39593)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope85765ffff_eq s h.live h0) trivial (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 185) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 392}), 7⟩] s (op488bbd88010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 185
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 392}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488bbd88010000_eq s h.live) trivial (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 192) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 192
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 197) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 197
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 202) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 202
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 205)
    (h0 : canonical (s.rip+5+(-39618)) = true) :
    Runs a [observe s ⟨.call (.rel (-39618)), 5⟩] s (ope83e65ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 205
    ⟨.call (.rel (-39618)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope83e65ffff_eq s h.live h0) trivial (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 210) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 368}) (.imm 0), 11⟩] s (op48c7857001000000000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 210
    ⟨.mov .q (.mem {base := some .rbp, disp := 368}) (.imm 0), 11⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48c7857001000000000000_eq s h.live) trivial (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 221) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 392}) (.imm 0), 11⟩] s (op48c7858801000000000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 221
    ⟨.mov .q (.mem {base := some .rbp, disp := 392}) (.imm 0), 11⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48c7858801000000000000_eq s h.live) trivial (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 232) :
    Runs a [observe s ⟨.bin .add .q (.reg .rbp) (.imm 496), 7⟩] s (op4881c5f0010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 232
    ⟨.bin .add .q (.reg .rbp) (.imm 496), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4881c5f0010000_eq s h.live) trivial (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 239) :
    Runs a [observe s ⟨.un .dec .q (.reg .r12), 3⟩] s (op49ffcc s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 239
    ⟨.un .dec .q (.reg .r12), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49ffcc_eq s h.live) trivial (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 242) :
    Runs a [observe s ⟨.jcc .ne (-84), 2⟩] s (op75ac s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 242
    ⟨.jcc .ne (-84), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op75ac_eq s h.live) trivial (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 244) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 2184}), 7⟩] s (op4c8ba388080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 244
    ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 2184}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c8ba388080000_eq s h.live) trivial (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 251) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩] s (op4983fcff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 251
    ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4983fcff_eq s h.live) trivial (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 255) :
    Runs a [observe s ⟨.jcc .e 55, 2⟩] s (op7437 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 255
    ⟨.jcc .e 55, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op7437_eq s h.live) trivial (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 257) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r12), 5⟩] s (op4c89642420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 257
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r12), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89642420_eq s h.live) trivial (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 262) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (op498dbfa0030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 262
    ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbfa0030000_eq s h.live) trivial (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 269) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 269
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) trivial (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 274) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 274
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 279)
    (h0 : canonical (s.rip+5+(-38252)) = true) :
    Runs a [observe s ⟨.call (.rel (-38252)), 5⟩] s (ope8946affff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 279
    ⟨.call (.rel (-38252)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8946affff_eq s h.live h0) trivial (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 284) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 284
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) trivial (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 289) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩] s (op498d0407 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 289
    ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498d0407_eq s h.live) trivial (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 293) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24}), 4⟩] s (op4c8b6018 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 293
    ⟨.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c8b6018_eq s h.live) trivial (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 297) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 297
    ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742428_eq s h.live) trivial (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 302) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 302
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 305)
    (h0 : canonical (s.rip+5+(7162)) = true) :
    Runs a [observe s ⟨.call (.rel 7162), 5⟩] s (ope8fa1b0000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 305
    ⟨.call (.rel 7162), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8fa1b0000_eq s h.live h0) trivial (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 310)
    (h0 : canonical (s.rip+2+(-61)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-61)), 2⟩] s (opebc3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 310
    ⟨.jmp (.rel (-61)), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opebc3_eq s h.live h0) trivial (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 312) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 312
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) trivial (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 314) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.reg .rax), 7⟩] s (op488983f0070000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 314
    ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488983f0070000_eq s h.live) trivial (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 321) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2192}) (.reg .rax), 7⟩] s (op48898390080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 321
    ⟨.mov .q (.mem {base := some .rbx, disp := 2192}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48898390080000_eq s h.live) trivial (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 328) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 328}) (.reg .rax), 7⟩] s (op48898348010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 328
    ⟨.mov .q (.mem {base := some .rbx, disp := 328}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48898348010000_eq s h.live) trivial (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 335) :
    Runs a [observe s ⟨.mov .d (.mem {base := some .rbx, disp := 4}) (.reg .rax), 3⟩] s (op894304 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 335
    ⟨.mov .d (.mem {base := some .rbx, disp := 4}) (.reg .rax), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op894304_eq s h.live) trivial (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 338) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩] s (op4883c448 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 338
    ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883c448_eq s h.live) trivial (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 342) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 342
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) trivial (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 344) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 344
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) trivial (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 346) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 346
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) trivial (.nil _)

theorem site79 (e : Loaded load a) (h : At a s 348) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 348
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) trivial (.nil _)

theorem site80 (e : Loaded load a) (h : At a s 350) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 350
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) trivial (.nil _)

theorem site81 (e : Loaded load a) (h : At a s 351) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 351
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) trivial (.nil _)

theorem site82 (e : Loaded load a) (h : At a s 352)
    (h0 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 352
    ⟨.ret, 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h0) trivial (.nil _)

end Quic.ConnFree.X86_64
