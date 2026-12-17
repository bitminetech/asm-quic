import Proofs.QuicStreamFreeX86Bytes
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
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
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩] s (op488b06 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 17
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b06_eq s h.live) trivial (.nil _)

theorem site9 (e : Loaded load a) (h : At a s 20) :
    Runs a [observe s ⟨.lea .q .rbp {base := some .r15, index := some .rax}, 4⟩] s (op498d2c07 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 20
    ⟨.lea .q .rbp {base := some .r15, index := some .rax}, 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498d2c07_eq s h.live) trivial (.nil _)

theorem site10 (e : Loaded load a) (h : At a s 24) :
    Runs a [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩] s (op4889ee s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 24
    ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889ee_eq s h.live) trivial (.nil _)

theorem site11 (e : Loaded load a) (h : At a s 27) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩] s (op4883c608 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 27
    ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883c608_eq s h.live) trivial (.nil _)

theorem site12 (e : Loaded load a) (h : At a s 31) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩] s (op498dbf90030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 31
    ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbf90030000_eq s h.live) trivial (.nil _)

theorem site13 (e : Loaded load a) (h : At a s 38) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 38
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site14 (e : Loaded load a) (h : At a s 43)
    (h0 : canonical (s.rip+5+(-45520)) = true) :
    Runs a [observe s ⟨.call (.rel (-45520)), 5⟩] s (ope8304effff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 43
    ⟨.call (.rel (-45520)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8304effff_eq s h.live h0) trivial (.nil _)

theorem site15 (e : Loaded load a) (h : At a s 48) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 48
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) trivial (.nil _)

theorem site16 (e : Loaded load a) (h : At a s 53) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩] s (op498d0407 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 53
    ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498d0407_eq s h.live) trivial (.nil _)

theorem site17 (e : Loaded load a) (h : At a s 57) :
    Runs a [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (op4989c4 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 57
    ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4989c4_eq s h.live) trivial (.nil _)

theorem site18 (e : Loaded load a) (h : At a s 60) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 72}), 4⟩] s (op488b7d48 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 60
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 72}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b7d48_eq s h.live) trivial (.nil _)

theorem site19 (e : Loaded load a) (h : At a s 64) :
    Runs a [observe s ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩] s (op4885ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 64
    ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4885ff_eq s h.live) trivial (.nil _)

theorem site20 (e : Loaded load a) (h : At a s 67) :
    Runs a [observe s ⟨.jcc .e 28, 2⟩] s (op741c s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 67
    ⟨.jcc .e 28, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op741c_eq s h.live) trivial (.nil _)

theorem site21 (e : Loaded load a) (h : At a s 69) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩] s (op498b043f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 69
    ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498b043f_eq s h.live) trivial (.nil _)

theorem site22 (e : Loaded load a) (h : At a s 73) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .rax), 4⟩] s (op48894548 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 73
    ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .rax), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48894548_eq s h.live) trivial (.nil _)

theorem site23 (e : Loaded load a) (h : At a s 77) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 77
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site24 (e : Loaded load a) (h : At a s 82) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 82
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site25 (e : Loaded load a) (h : At a s 87) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 87
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site26 (e : Loaded load a) (h : At a s 90)
    (h0 : canonical (s.rip+5+(-46975)) = true) :
    Runs a [observe s ⟨.call (.rel (-46975)), 5⟩] s (ope88148ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 90
    ⟨.call (.rel (-46975)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope88148ffff_eq s h.live h0) trivial (.nil _)

theorem site27 (e : Loaded load a) (h : At a s 95)
    (h0 : canonical (s.rip+2+(-37)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-37)), 2⟩] s (opebdb s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 95
    ⟨.jmp (.rel (-37)), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opebdb_eq s h.live h0) trivial (.nil _)

theorem site28 (e : Loaded load a) (h : At a s 97) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 304}), 7⟩] s (op488bbd30010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 97
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 304}), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488bbd30010000_eq s h.live) trivial (.nil _)

theorem site29 (e : Loaded load a) (h : At a s 104) :
    Runs a [observe s ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩] s (op4885ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 104
    ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4885ff_eq s h.live) trivial (.nil _)

theorem site30 (e : Loaded load a) (h : At a s 107) :
    Runs a [observe s ⟨.jcc .e 31, 2⟩] s (op741f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 107
    ⟨.jcc .e 31, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op741f_eq s h.live) trivial (.nil _)

theorem site31 (e : Loaded load a) (h : At a s 109) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩] s (op498b043f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 109
    ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498b043f_eq s h.live) trivial (.nil _)

theorem site32 (e : Loaded load a) (h : At a s 113) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rax), 7⟩] s (op48898530010000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 113
    ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rax), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48898530010000_eq s h.live) trivial (.nil _)

theorem site33 (e : Loaded load a) (h : At a s 120) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 120
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2430_eq s h.live) trivial (.nil _)

theorem site34 (e : Loaded load a) (h : At a s 125) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩] s (op488d742430 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 125
    ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742430_eq s h.live) trivial (.nil _)

theorem site35 (e : Loaded load a) (h : At a s 130) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (op4c89ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 130
    ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c89ff_eq s h.live) trivial (.nil _)

theorem site36 (e : Loaded load a) (h : At a s 133)
    (h0 : canonical (s.rip+5+(-47018)) = true) :
    Runs a [observe s ⟨.call (.rel (-47018)), 5⟩] s (ope85648ffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 133
    ⟨.call (.rel (-47018)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope85648ffff_eq s h.live h0) trivial (.nil _)

theorem site37 (e : Loaded load a) (h : At a s 138)
    (h0 : canonical (s.rip+2+(-43)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-43)), 2⟩] s (opebd5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 138
    ⟨.jmp (.rel (-43)), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opebd5_eq s h.live h0) trivial (.nil _)

theorem site38 (e : Loaded load a) (h : At a s 140) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩] s (op4889e8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 140
    ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889e8_eq s h.live) trivial (.nil _)

theorem site39 (e : Loaded load a) (h : At a s 143) :
    Runs a [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (op4c29f8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 143
    ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c29f8_eq s h.live) trivial (.nil _)

theorem site40 (e : Loaded load a) (h : At a s 146) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (op4889442420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 146
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889442420_eq s h.live) trivial (.nil _)

theorem site41 (e : Loaded load a) (h : At a s 151) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (op498dbfa0030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 151
    ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbfa0030000_eq s h.live) trivial (.nil _)

theorem site42 (e : Loaded load a) (h : At a s 158) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 158
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) trivial (.nil _)

theorem site43 (e : Loaded load a) (h : At a s 163) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 163
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site44 (e : Loaded load a) (h : At a s 168)
    (h0 : canonical (s.rip+5+(-45581)) = true) :
    Runs a [observe s ⟨.call (.rel (-45581)), 5⟩] s (ope8f34dffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 168
    ⟨.call (.rel (-45581)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope8f34dffff_eq s h.live h0) trivial (.nil _)

theorem site45 (e : Loaded load a) (h : At a s 173) :
    Runs a [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op4c8b6c2428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 173
    ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c8b6c2428_eq s h.live) trivial (.nil _)

theorem site46 (e : Loaded load a) (h : At a s 178) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 2184}), 8⟩] s (op498b842488080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 178
    ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 2184}), 8⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498b842488080000_eq s h.live) trivial (.nil _)

theorem site47 (e : Loaded load a) (h : At a s 186) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩] s (op4c39e8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 186
    ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c39e8_eq s h.live) trivial (.nil _)

theorem site48 (e : Loaded load a) (h : At a s 189) :
    Runs a [observe s ⟨.jcc .ne 14, 2⟩] s (op750e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 189
    ⟨.jcc .ne 14, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op750e_eq s h.live) trivial (.nil _)

theorem site49 (e : Loaded load a) (h : At a s 191) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩] s (op488b4d18 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 191
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b4d18_eq s h.live) trivial (.nil _)

theorem site50 (e : Loaded load a) (h : At a s 195) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .r12, disp := 2184}) (.reg .rcx), 8⟩] s (op49898c2488080000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 195
    ⟨.mov .q (.mem {base := some .r12, disp := 2184}) (.reg .rcx), 8⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op49898c2488080000_eq s h.live) trivial (.nil _)

theorem site51 (e : Loaded load a) (h : At a s 203)
    (h0 : canonical (s.rip+2+(67)) = true) :
    Runs a [observe s ⟨.jmp (.rel 67), 2⟩] s (opeb43 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 203
    ⟨.jmp (.rel 67), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opeb43_eq s h.live h0) trivial (.nil _)

theorem site52 (e : Loaded load a) (h : At a s 205) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩] s (op4883f8ff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 205
    ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883f8ff_eq s h.live) trivial (.nil _)

theorem site53 (e : Loaded load a) (h : At a s 209) :
    Runs a [observe s ⟨.jcc .e 61, 2⟩] s (op743d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 209
    ⟨.jcc .e 61, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op743d_eq s h.live) trivial (.nil _)

theorem site54 (e : Loaded load a) (h : At a s 211) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (op4889c7 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 211
    ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889c7_eq s h.live) trivial (.nil _)

theorem site55 (e : Loaded load a) (h : At a s 214) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩] s (op48897c2420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 214
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48897c2420_eq s h.live) trivial (.nil _)

theorem site56 (e : Loaded load a) (h : At a s 219) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (op498dbfa0030000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 219
    ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498dbfa0030000_eq s h.live) trivial (.nil _)

theorem site57 (e : Loaded load a) (h : At a s 226) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (op488d742420 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 226
    ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d742420_eq s h.live) trivial (.nil _)

theorem site58 (e : Loaded load a) (h : At a s 231) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (op488d542428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 231
    ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488d542428_eq s h.live) trivial (.nil _)

theorem site59 (e : Loaded load a) (h : At a s 236)
    (h0 : canonical (s.rip+5+(-45681)) = true) :
    Runs a [observe s ⟨.call (.rel (-45681)), 5⟩] s (ope88f4dffff s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 236
    ⟨.call (.rel (-45681)), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (ope88f4dffff_eq s h.live h0) trivial (.nil _)

theorem site60 (e : Loaded load a) (h : At a s 241) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩] s (op488b442428 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 241
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b442428_eq s h.live) trivial (.nil _)

theorem site61 (e : Loaded load a) (h : At a s 246) :
    Runs a [observe s ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩] s (op498d0407 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 246
    ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op498d0407_eq s h.live) trivial (.nil _)

theorem site62 (e : Loaded load a) (h : At a s 250) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩] s (op488b4818 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 250
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b4818_eq s h.live) trivial (.nil _)

theorem site63 (e : Loaded load a) (h : At a s 254) :
    Runs a [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .r13), 3⟩] s (op4c39e9 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 254
    ⟨.bin .cmp .q (.reg .rcx) (.reg .r13), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4c39e9_eq s h.live) trivial (.nil _)

theorem site64 (e : Loaded load a) (h : At a s 257) :
    Runs a [observe s ⟨.jcc .e 5, 2⟩] s (op7405 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 257
    ⟨.jcc .e 5, 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op7405_eq s h.live) trivial (.nil _)

theorem site65 (e : Loaded load a) (h : At a s 259) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩] s (op4889c8 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 259
    ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4889c8_eq s h.live) trivial (.nil _)

theorem site66 (e : Loaded load a) (h : At a s 262)
    (h0 : canonical (s.rip+2+(-59)) = true) :
    Runs a [observe s ⟨.jmp (.rel (-59)), 2⟩] s (opebc5 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 262
    ⟨.jmp (.rel (-59)), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opebc5_eq s h.live h0) trivial (.nil _)

theorem site67 (e : Loaded load a) (h : At a s 264) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩] s (op488b4d18 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 264
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op488b4d18_eq s h.live) trivial (.nil _)

theorem site68 (e : Loaded load a) (h : At a s 268) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rcx), 4⟩] s (op48894818 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 268
    ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rcx), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op48894818_eq s h.live) trivial (.nil _)

theorem site69 (e : Loaded load a) (h : At a s 272) :
    Runs a [observe s ⟨.mov .d (.mem {base := some .rbp, disp := 4}) (.imm 0), 7⟩] s (opc7450400000000 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 272
    ⟨.mov .d (.mem {base := some .rbp, disp := 4}) (.imm 0), 7⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opc7450400000000_eq s h.live) trivial (.nil _)

theorem site70 (e : Loaded load a) (h : At a s 279) :
    Runs a [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (op31c0 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 279
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op31c0_eq s h.live) trivial (.nil _)

theorem site71 (e : Loaded load a) (h : At a s 281) :
    Runs a [observe s ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩] s (op4883c448 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 281
    ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op4883c448_eq s h.live) trivial (.nil _)

theorem site72 (e : Loaded load a) (h : At a s 285) :
    Runs a [observe s ⟨.pop .q (.reg .r15), 2⟩] s (op415f s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 285
    ⟨.pop .q (.reg .r15), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415f_eq s h.live) trivial (.nil _)

theorem site73 (e : Loaded load a) (h : At a s 287) :
    Runs a [observe s ⟨.pop .q (.reg .r14), 2⟩] s (op415e s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 287
    ⟨.pop .q (.reg .r14), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415e_eq s h.live) trivial (.nil _)

theorem site74 (e : Loaded load a) (h : At a s 289) :
    Runs a [observe s ⟨.pop .q (.reg .r13), 2⟩] s (op415d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 289
    ⟨.pop .q (.reg .r13), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415d_eq s h.live) trivial (.nil _)

theorem site75 (e : Loaded load a) (h : At a s 291) :
    Runs a [observe s ⟨.pop .q (.reg .r12), 2⟩] s (op415c s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 291
    ⟨.pop .q (.reg .r12), 2⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op415c_eq s h.live) trivial (.nil _)

theorem site76 (e : Loaded load a) (h : At a s 293) :
    Runs a [observe s ⟨.pop .q (.reg .rbp), 1⟩] s (op5d s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 293
    ⟨.pop .q (.reg .rbp), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5d_eq s h.live) trivial (.nil _)

theorem site77 (e : Loaded load a) (h : At a s 294) :
    Runs a [observe s ⟨.pop .q (.reg .rbx), 1⟩] s (op5b s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 294
    ⟨.pop .q (.reg .rbx), 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (op5b_eq s h.live) trivial (.nil _)

theorem site78 (e : Loaded load a) (h : At a s 295)
    (h0 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Runs a [observe s ⟨.ret, 1⟩] s (opc3 s) :=
  wrapperAt e.geometry (sizes os (buffers a)).wrapper 295
    ⟨.ret, 1⟩ (by decide) (Framed.image e h.frame)
    h.pc h.live (by decide +kernel) (opc3_eq s h.live h0) trivial (.nil _)

end Quic.StreamFree.X86_64
