import Proofs.QuicRefLostRISCV64Compare
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def probe2Trace (p : Buffers) : List Event :=
  [event p 38,event p 40,event p 42]

theorem probe2 (e : Loaded l a) (h : Testing a s 38) :
    ∃ t, Steps (buffers a).entry (probe2Trace (buffers a)) s t ∧
      Testing a t (if tag a = 2 then 176 else 46) ∧ HasWord t 19 0 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 38 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 38 s 19 0
  have op0 := one_addi (src := 0) (dst := 19) e pc (by decide) (by decide) (by decide)
    0 rfl 0 rfl
  have pc0 : At (a := a) l u 40 := op0.2
  have gate0 : Gate a u := h.toGate.set19 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 19 0 := word_set (by decide) _
  let v := regStep l.actualEntry 40 u 6 2
  have op1 := one_addi (src := 0) (dst := 6) e pc0 (by decide) (by decide) (by decide)
    0 rfl 2 rfl
  have pc1 : At (a := a) l v 42 := op1.2
  have gate1 : Gate a v := gate0.set6 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 19 0 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 6) (target := 176) e pc1 (by decide)
    .eq 134 _ 2 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare2] at br
  by_cases eq : tag a = 2
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe2Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe2Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe1Trace (p : Buffers) : List Event :=
  [event p 46,event p 48]

theorem probe1 (e : Loaded l a) (h : Testing a s 46) :
    ∃ t, Steps (buffers a).entry (probe1Trace (buffers a)) s t ∧
      Testing a t (if tag a = 1 then 52 else 102) ∧ True := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 46 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let v := regStep l.actualEntry 46 s 6 1
  have op0 := one_addi (src := 0) (dst := 6) e pc (by decide) (by decide) (by decide)
    0 rfl 1 rfl
  have pc0 : At (a := a) l v 48 := op0.2
  have gate0 : Gate a v := h.toGate.set6 pc0.frame
  have tag0 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 6) (target := 102) e pc0 (by decide)
    .ne 54 _ 1 (by decide) (by decide) tag0 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare1] at br
  by_cases eq : tag a = 1
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate0.next br.2.frame,?_,
      skip_keeps tag0 (by decide) (by decide)⟩,trivial⟩
    · unfold probe1Trace event
      rw [buffer_entry e]
      exact op0.1.append br.1
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate0.taken br.2.frame,?_,
      jump_keeps tag0 (by decide) (by decide)⟩,trivial⟩
    · unfold probe1Trace event
      rw [buffer_entry e]
      exact op0.1.append br.1
    · rw [buffer_entry e]
      exact br.2.pc

def probe3Trace (p : Buffers) : List Event :=
  [event p 102,event p 106,event p 108]

theorem probe3 (e : Loaded l a) (h : Testing a s 102) :
    ∃ t, Steps (buffers a).entry (probe3Trace (buffers a)) s t ∧
      Testing a t (if tag a = 3 then 234 else 112) ∧ HasWord t 6 128 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 102 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 102 s 6 128
  have op0 := one_addi (src := 0) (dst := 6) e pc (by decide) (by decide) (by decide)
    0 rfl 128 rfl
  have pc0 : At (a := a) l u 106 := op0.2
  have gate0 : Gate a u := h.toGate.set6 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 6 128 := word_set (by decide) _
  let v := regStep l.actualEntry 106 u 7 3
  have op1 := one_addi (src := 0) (dst := 7) e pc0 (by decide) (by decide) (by decide)
    0 rfl 3 rfl
  have pc1 : At (a := a) l v 108 := op1.2
  have gate1 : Gate a v := gate0.set7 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 6 128 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 7) (target := 234) e pc1 (by decide)
    .eq 126 _ 3 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare3] at br
  by_cases eq : tag a = 3
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe3Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe3Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe5Trace (p : Buffers) : List Event :=
  [event p 112,event p 116,event p 118]

theorem probe5 (e : Loaded l a) (h : Testing a s 112) :
    ∃ t, Steps (buffers a).entry (probe5Trace (buffers a)) s t ∧
      Testing a t (if tag a = 5 then 234 else 122) ∧ HasWord t 6 256 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 112 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 112 s 6 256
  have op0 := one_addi (src := 0) (dst := 6) e pc (by decide) (by decide) (by decide)
    0 rfl 256 rfl
  have pc0 : At (a := a) l u 116 := op0.2
  have gate0 : Gate a u := h.toGate.set6 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 6 256 := word_set (by decide) _
  let v := regStep l.actualEntry 116 u 7 5
  have op1 := one_addi (src := 0) (dst := 7) e pc0 (by decide) (by decide) (by decide)
    0 rfl 5 rfl
  have pc1 : At (a := a) l v 118 := op1.2
  have gate1 : Gate a v := gate0.set7 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 6 256 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 7) (target := 234) e pc1 (by decide)
    .eq 116 _ 5 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare5] at br
  by_cases eq : tag a = 5
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe5Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe5Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe6Trace (p : Buffers) : List Event :=
  [event p 122,event p 126,event p 128]

theorem probe6 (e : Loaded l a) (h : Testing a s 122) :
    ∃ t, Steps (buffers a).entry (probe6Trace (buffers a)) s t ∧
      Testing a t (if tag a = 6 then 234 else 132) ∧ HasWord t 6 64 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 122 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 122 s 6 64
  have op0 := one_addi (src := 0) (dst := 6) e pc (by decide) (by decide) (by decide)
    0 rfl 64 rfl
  have pc0 : At (a := a) l u 126 := op0.2
  have gate0 : Gate a u := h.toGate.set6 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 6 64 := word_set (by decide) _
  let v := regStep l.actualEntry 126 u 7 6
  have op1 := one_addi (src := 0) (dst := 7) e pc0 (by decide) (by decide) (by decide)
    0 rfl 6 rfl
  have pc1 : At (a := a) l v 128 := op1.2
  have gate1 : Gate a v := gate0.set7 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 6 64 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 7) (target := 234) e pc1 (by decide)
    .eq 106 _ 6 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare6] at br
  by_cases eq : tag a = 6
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe6Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe6Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe9Trace (p : Buffers) : List Event :=
  [event p 132,event p 134]

theorem probe9 (e : Loaded l a) (h : Testing a s 132) :
    ∃ t, Steps (buffers a).entry (probe9Trace (buffers a)) s t ∧
      Testing a t (if tag a = 9 then 138 else 148) ∧ True := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 132 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let v := regStep l.actualEntry 132 s 7 9
  have op0 := one_addi (src := 0) (dst := 7) e pc (by decide) (by decide) (by decide)
    0 rfl 9 rfl
  have pc0 : At (a := a) l v 134 := op0.2
  have gate0 : Gate a v := h.toGate.set7 pc0.frame
  have tag0 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 7) (target := 148) e pc0 (by decide)
    .ne 14 _ 9 (by decide) (by decide) tag0 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare9] at br
  by_cases eq : tag a = 9
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate0.next br.2.frame,?_,
      skip_keeps tag0 (by decide) (by decide)⟩,trivial⟩
    · unfold probe9Trace event
      rw [buffer_entry e]
      exact op0.1.append br.1
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate0.taken br.2.frame,?_,
      jump_keeps tag0 (by decide) (by decide)⟩,trivial⟩
    · unfold probe9Trace event
      rw [buffer_entry e]
      exact op0.1.append br.1
    · rw [buffer_entry e]
      exact br.2.pc

def probe4Trace (p : Buffers) : List Event :=
  [event p 148,event p 150,event p 152]

theorem probe4 (e : Loaded l a) (h : Testing a s 148) :
    ∃ t, Steps (buffers a).entry (probe4Trace (buffers a)) s t ∧
      Testing a t (if tag a = 4 then 176 else 156) ∧ HasWord t 19 4096 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 148 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 148 s 19 4096
  have op0 := one_reg (n := 19) e pc (by decide) (by decide) 4096 (by
    change (execute_UTYPE 1 (r 19) .LUI).run _ = _
    simp only [execute_UTYPE,run_bind,run_pure]
    erw [xregWrite _ 19 (by decide) _]
    rfl)
  have pc0 : At (a := a) l u 150 := op0.2
  have gate0 : Gate a u := h.toGate.set19 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 19 4096 := word_set (by decide) _
  let v := regStep l.actualEntry 150 u 28 4
  have op1 := one_addi (src := 0) (dst := 28) e pc0 (by decide) (by decide) (by decide)
    0 rfl 4 rfl
  have pc1 : At (a := a) l v 152 := op1.2
  have gate1 : Gate a v := gate0.set28 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 19 4096 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 28) (target := 176) e pc1 (by decide)
    .eq 24 _ 4 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare4] at br
  by_cases eq : tag a = 4
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe4Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe4Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe7Trace (p : Buffers) : List Event :=
  [event p 156,event p 160,event p 162]

theorem probe7 (e : Loaded l a) (h : Testing a s 156) :
    ∃ t, Steps (buffers a).entry (probe7Trace (buffers a)) s t ∧
      Testing a t (if tag a = 7 then 176 else 166) ∧ HasWord t 19 512 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 156 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 156 s 19 512
  have op0 := one_addi (src := 0) (dst := 19) e pc (by decide) (by decide) (by decide)
    0 rfl 512 rfl
  have pc0 : At (a := a) l u 160 := op0.2
  have gate0 : Gate a u := h.toGate.set19 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 19 512 := word_set (by decide) _
  let v := regStep l.actualEntry 160 u 28 7
  have op1 := one_addi (src := 0) (dst := 28) e pc0 (by decide) (by decide) (by decide)
    0 rfl 7 rfl
  have pc1 : At (a := a) l v 162 := op1.2
  have gate1 : Gate a v := gate0.set28 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 19 512 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 28) (target := 176) e pc1 (by decide)
    .eq 14 _ 7 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare7] at br
  by_cases eq : tag a = 7
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe7Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe7Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

def probe8Trace (p : Buffers) : List Event :=
  [event p 166,event p 170,event p 172]

theorem probe8 (e : Loaded l a) (h : Testing a s 166) :
    ∃ t, Steps (buffers a).entry (probe8Trace (buffers a)) s t ∧
      Testing a t (if tag a = 8 then 176 else 246) ∧ HasWord t 19 1024 := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 166 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 166 s 19 1024
  have op0 := one_addi (src := 0) (dst := 19) e pc (by decide) (by decide) (by decide)
    0 rfl 1024 rfl
  have pc0 : At (a := a) l u 170 := op0.2
  have gate0 : Gate a u := h.toGate.set19 pc0.frame
  have tag0 : HasWord u 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps h.value (by decide) (by decide) (by decide)
  have held0 : HasWord u 19 1024 := word_set (by decide) _
  let v := regStep l.actualEntry 170 u 28 8
  have op1 := one_addi (src := 0) (dst := 28) e pc0 (by decide) (by decide) (by decide)
    0 rfl 8 rfl
  have pc1 : At (a := a) l v 172 := op1.2
  have gate1 : Gate a v := gate0.set28 pc1.frame
  have tag1 : HasWord v 5 ((tag a).toBitVec.setWidth 64) :=
    regStep_keeps tag0 (by decide) (by decide) (by decide)
  have held : HasWord v 19 1024 := regStep_keeps held0 (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 28) (target := 246) e pc1 (by decide)
    .ne 74 _ 8 (by decide) (by decide) tag1 (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [compare8] at br
  by_cases eq : tag a = 8
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.next br.2.frame,?_,
      skip_keeps tag1 (by decide) (by decide)⟩,skip_keeps held (by decide) (by decide)⟩
    · unfold probe8Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq, ne_eq, eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at br ⊢
    refine ⟨_,?_,⟨gate1.taken br.2.frame,?_,
      jump_keeps tag1 (by decide) (by decide)⟩,jump_keeps held (by decide) (by decide)⟩
    · unfold probe8Trace event
      rw [buffer_entry e]
      exact op0.1.append (op1.1.append br.1)
    · rw [buffer_entry e]
      exact br.2.pc

end Quic.RefLost.RISCV64
