import Proofs.QuicRefLostX86Compare
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def probe2Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 30,3,[]⟩,⟨addr p.entry 33,3,[]⟩,⟨addr p.entry 36,6,[]⟩]

theorem probe2 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 30) :
    ∃ t, Steps (buffers a).entry (probe2Trace (buffers a)) s t ∧
      Testing a t (if tag a = 2 then 198 else 42) ∧ t.regs.r13 = 0 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 30
  let v := scalar p.entry u 33
  have path := scalarStep (s := s) 30 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 33 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 36 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 36))))
  have flag : v.flags.zf = decide (tag a = 2) := by
    change (Flags.sub .d (s.regs.rax &&& 0xffffffff) 2 u.flags).zf = _
    rw [h.value,compare2]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if v.flags.zf then 198 else 42) = _
  rw [flag]
  by_cases eq : tag a = 2 <;> simp [eq,p]

def probe1Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 42,3,[]⟩,⟨addr p.entry 45,2,[]⟩]

theorem probe1 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 42) :
    ∃ t, Steps (buffers a).entry (probe1Trace (buffers a)) s t ∧
      Testing a t (if tag a = 1 then 47 else 116) ∧ True := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let v := scalar p.entry s 42
  have path := scalarStep (s := s) 42 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 45 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 45)))
  have flag : v.flags.zf = decide (tag a = 1) := by
    change (Flags.sub .d (s.regs.rax &&& 0xffffffff) 1 s.flags).zf = _
    rw [h.value,compare1]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,trivial⟩
  change addr p.entry (if !v.flags.zf then 116 else 47) = _
  rw [flag]
  by_cases eq : tag a = 1 <;> simp [eq,p]

def probe3Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 116,5,[]⟩,⟨addr p.entry 121,2,[]⟩,⟨addr p.entry 123,6,[]⟩]

theorem probe3 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 116) :
    ∃ t, Steps (buffers a).entry (probe3Trace (buffers a)) s t ∧
      Testing a t (if tag a = 3 then 277 else 129) ∧ t.regs.rcx = 128 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 116
  let v := scalar p.entry u 121
  have path := scalarStep (s := s) 116 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 121 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 123 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 123))))
  have flag : v.flags.zf = decide (tag a = 3) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 3 u.flags).zf = _
    rw [h.value,compare3]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if v.flags.zf then 277 else 129) = _
  rw [flag]
  by_cases eq : tag a = 3 <;> simp [eq,p]

def probe5Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 129,5,[]⟩,⟨addr p.entry 134,2,[]⟩,⟨addr p.entry 136,6,[]⟩]

theorem probe5 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 129) :
    ∃ t, Steps (buffers a).entry (probe5Trace (buffers a)) s t ∧
      Testing a t (if tag a = 5 then 277 else 142) ∧ t.regs.rcx = 256 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 129
  let v := scalar p.entry u 134
  have path := scalarStep (s := s) 129 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 134 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 136 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 136))))
  have flag : v.flags.zf = decide (tag a = 5) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 5 u.flags).zf = _
    rw [h.value,compare5]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if v.flags.zf then 277 else 142) = _
  rw [flag]
  by_cases eq : tag a = 5 <;> simp [eq,p]

def probe6Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 142,4,[]⟩,⟨addr p.entry 146,2,[]⟩,⟨addr p.entry 148,2,[]⟩]

theorem probe6 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 142) (prev : s.regs.rcx = 256) :
    ∃ t, Steps (buffers a).entry (probe6Trace (buffers a)) s t ∧
      Testing a t (if tag a = 6 then 277 else 150) ∧ t.regs.rcx = 64 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 142
  let v := scalar p.entry u 146
  have path := scalarStep (s := s) 142 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 146 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 148 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 148))))
  have flag : v.flags.zf = decide (tag a = 6) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 6 u.flags).zf = _
    rw [h.value,compare6]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,?_⟩
  · change addr p.entry (if v.flags.zf then 277 else 150) = _
    rw [flag]
    by_cases eq : tag a = 6 <;> simp [eq,p]
  · change Value.writeView .w s.regs.rcx 64 = 64
    rw [prev]; rfl

def probe9Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 150,2,[]⟩,⟨addr p.entry 152,2,[]⟩]

theorem probe9 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 150) :
    ∃ t, Steps (buffers a).entry (probe9Trace (buffers a)) s t ∧
      Testing a t (if tag a = 9 then 154 else 168) ∧ True := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let v := scalar p.entry s 150
  have path := scalarStep (s := s) 150 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 152 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 152)))
  have flag : v.flags.zf = decide (tag a = 9) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 9 s.flags).zf = _
    rw [h.value,compare9]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,trivial⟩
  change addr p.entry (if !v.flags.zf then 168 else 154) = _
  rw [flag]
  by_cases eq : tag a = 9 <;> simp [eq,p]

def probe4Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 168,6,[]⟩,⟨addr p.entry 174,2,[]⟩,⟨addr p.entry 176,2,[]⟩]

theorem probe4 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 168) :
    ∃ t, Steps (buffers a).entry (probe4Trace (buffers a)) s t ∧
      Testing a t (if tag a = 4 then 198 else 178) ∧ t.regs.r13 = 4096 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 168
  let v := scalar p.entry u 174
  have path := scalarStep (s := s) 168 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 174 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 176 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 176))))
  have flag : v.flags.zf = decide (tag a = 4) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 4 u.flags).zf = _
    rw [h.value,compare4]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if v.flags.zf then 198 else 178) = _
  rw [flag]
  by_cases eq : tag a = 4 <;> simp [eq,p]

def probe7Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 178,6,[]⟩,⟨addr p.entry 184,2,[]⟩,⟨addr p.entry 186,2,[]⟩]

theorem probe7 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 178) :
    ∃ t, Steps (buffers a).entry (probe7Trace (buffers a)) s t ∧
      Testing a t (if tag a = 7 then 198 else 188) ∧ t.regs.r13 = 512 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 178
  let v := scalar p.entry u 184
  have path := scalarStep (s := s) 178 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 184 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 186 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 186))))
  have flag : v.flags.zf = decide (tag a = 7) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 7 u.flags).zf = _
    rw [h.value,compare7]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if v.flags.zf then 198 else 188) = _
  rw [flag]
  by_cases eq : tag a = 7 <;> simp [eq,p]

def probe8Trace (p : Buffers) : List Event :=
  [⟨addr p.entry 188,6,[]⟩,⟨addr p.entry 194,2,[]⟩,⟨addr p.entry 196,2,[]⟩]

theorem probe8 (e : Loaded l a) (targets : Targets (buffers a)) (h : Testing a s 188) :
    ∃ t, Steps (buffers a).entry (probe8Trace (buffers a)) s t ∧
      Testing a t (if tag a = 8 then 198 else 282) ∧ t.regs.r13 = 1024 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 188
  let v := scalar p.entry u 194
  have path := scalarStep (s := s) 188 (by decide) image h.pc h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := u) 194 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction)
      (scalarStep (s := v) 196 (by decide) image rfl h.running code
        targets.space targets.lookup targets.stream (by intro ne; contradiction) (.stop (scalar p.entry v 196))))
  have flag : v.flags.zf = decide (tag a = 8) := by
    change (Flags.sub .b (s.regs.rax &&& 255) 8 u.flags).zf = _
    rw [h.value,compare8]
  refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,h.value⟩,rfl⟩
  change addr p.entry (if !v.flags.zf then 282 else 198) = _
  rw [flag]
  by_cases eq : tag a = 8 <;> simp [eq,p]

end Quic.RefLost.X86_64
