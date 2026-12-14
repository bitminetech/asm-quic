import Proofs.QuicStreamDropRxRISCV64Branch

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


def detachTrace (p : Buffers) (stream off : Nat) : List Event :=
  [event p 24 [(.read,slot p 0,8)],event p 26,event p 30 [(.read,ptr p off,8)],
   event p 34 [(.write,headAddress p stream,8)],event p 38 [(.write,slot p 16,8)],
   event p 40,event p 42]

structure CallReady (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some a.callee.actualEntry
  link : s.regs.get? .x1 = some (returnPC a.callee)
  ctl : Control a s
  arg0 : s.regs.get? .x10 = some (buffers a).state
  arg1 : s.regs.get? .x11 = some (nestedOffset (buffers a))
  payload : readLE (bytes a s) (nestedOffset (buffers a)).toNat 8 = off

theorem detach_next (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 24)
    {off next : Nat} (fit : off+8 ≤ a.extent) (align : off%8 = 0)
    (small : off < 2^64) (nextSmall : next < 2^64)
    (stream : HasWord s 5 (ptr (buffers a) (streamOf a))) (head : HasWord s 6 (BitVec.ofNat 64 off))
    (nextWord : readLE (stateBytes (bytes a s) (buffers a)) off 8 = next) :
    let p := buffers a
    ∃ t, Steps l.actualEntry a.callee.actualEntry (detachTrace p (streamOf a) off) s t ∧
      CallReady a t off ∧
      ∀ i < a.extent, stateBytes (bytes a t) p i =
        (Write.mk (headField (streamOf a)) 8 next).apply (stateBytes (bytes a s) p) i := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  have sp := ctl.sp
  have g : Geometry .linuxRV p := e.geometry
  have nextFit := (stateFit g (d := off) fit).2.2
  have hfit : (headAddress p (streamOf a)).toNat+8 ≤ 2^64 :=
    (stateFit g (streamHeadFits a)).2.2
  obtain ⟨s24,run24,pc24,m24,w24_2,w24_5,w24_6,w24_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 24 [(.read,slot p 0,8)]] s u ∧
        At (a := a) l u 26 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (BitVec.ofNat 64 off) ∧
        HasWord u 10 (p.state) := by
    have step := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide) (frame p) sp 0 (by rfl)
      (slot p 0) (by rfl) (stackScope e 0 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 24) 24 s = event p 24 [(.read,slot p 0,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s.regs.get? .x2 = some (frame p) := sp
      simp only [observe,reg,word,Option.getD_some]
      simp [slot]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 24 s 10 (mappedBytes (mapping a s) (slot p 0) 8)) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 10) (base := l.actualEntry) (off := 24) (by decide) (mappedBytes (mapping a s) (slot p 0) 8)
    have eq : mappedBytes (mapping a s) (slot p 0) 8 = p.state := by
      rw [mappedWord (stackFit e.geometry (d := 0) (by decide)).2.2 mStart]
      exact ctl.saved.state
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      regStep_keeps stream (by decide) (by decide) (by decide),
      regStep_keeps head (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s26,run26,pc26,m26,w26_2,w26_5,w26_6,w26_10,w26_7⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 26] s24 u ∧
        At (a := a) l u 30 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (BitVec.ofNat 64 off) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 7 (ptr p off) := by
    have step := one_add (lhs := 10) (rhs := 6) (dst := 7) e pc24 (by decide) (by decide) (by decide) (by decide) (p.state) (BitVec.ofNat 64 off) w24_10 w24_6 (by rfl)
    have obs : observe (address l.actualEntry 26) 26 s24 = event p 26 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 26 s24 7 ((p.state) + (BitVec.ofNat 64 off))) (t := s24) rfl).trans m24
    have fresh := word_set (s := s24) (n := 7) (base := l.actualEntry) (off := 26) (by decide) ((p.state) + (BitVec.ofNat 64 off))
    have eq : (p.state) + (BitVec.ofNat 64 off) = ptr p off := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w24_2 (by decide) (by decide) (by decide),
      regStep_keeps w24_5 (by decide) (by decide) (by decide),
      regStep_keeps w24_6 (by decide) (by decide) (by decide),
      regStep_keeps w24_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s30,run30,pc30,m30,w30_2,w30_5,w30_6,w30_10,w30_7⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 30 [(.read,ptr p off,8)]] s26 u ∧
        At (a := a) l u 34 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (BitVec.ofNat 64 off) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 7 (BitVec.ofNat 64 next) := by
    have step := one_load8 (src := 7) (dst := 7) e pc26 (by decide) (by decide) (by decide) (ptr p off) w26_7 0 (by rfl)
      (ptr p off) (by exact BitVec.add_zero _) (stateScope g (d := off) fit align).1
    have obs : observe (address l.actualEntry 30) 30 s26 = event p 30 [(.read,ptr p off,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s26.regs.get? .x7 = some (ptr p off) := w26_7
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 30 s26 7 (mappedBytes (mapping a s26) (ptr p off) 8)) (t := s26) rfl).trans m26
    have fresh := word_set (s := s26) (n := 7) (base := l.actualEntry) (off := 30) (by decide) (mappedBytes (mapping a s26) (ptr p off) 8)
    have eq : mappedBytes (mapping a s26) (ptr p off) 8 = BitVec.ofNat 64 next := by
      rw [mappedWord nextFit m26]
      exact (stateWord g m (d := off) fit).trans (congrArg (BitVec.ofNat 64) nextWord)
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w26_2 (by decide) (by decide) (by decide),
      regStep_keeps w26_5 (by decide) (by decide) (by decide),
      regStep_keeps w26_6 (by decide) (by decide) (by decide),
      regStep_keeps w26_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s34,run34,pc34,m34,w34_2,w34_6,w34_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 34 [(.write,headAddress p (streamOf a),8)]] s30 u ∧
        At (a := a) l u 38 ∧ bytes a u = written (m) (headAddress p (streamOf a)) (BitVec.ofNat 64 next) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 6 (BitVec.ofNat 64 off) ∧
        HasWord u 10 (p.state) := by
    have step := one_store8 (base := 5) (src := 7) e pc30 (by decide) (by decide) (by decide) (ptr p (streamOf a)) (BitVec.ofNat 64 next) (headAddress p (streamOf a)) w30_5 w30_7
      304 (by rfl) (by exact headPlus _ _) (headScope a e.geometry).2 (headScope a e.geometry).2.2.1
    have obs : observe (address l.actualEntry 34) 34 s30 = event p 34 [(.write,headAddress p (streamOf a),8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s30.regs.get? .x5 = some (ptr p (streamOf a)) := w30_5
      simp only [observe,reg,word,Option.getD_some]
      rw [headPlus]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e hfit (headScope a e.geometry).2 34 (BitVec.ofNat 64 next) m30
    exact ⟨_,run,pc,mem,store_keeps w30_2 (by decide) (by decide),
      store_keeps w30_6 (by decide) (by decide),
      store_keeps w30_10 (by decide) (by decide)⟩
  obtain ⟨s38,run38,pc38,m38,w38_2,w38_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 38 [(.write,slot p 16,8)]] s34 u ∧
        At (a := a) l u 40 ∧ bytes a u = written (written (m) (headAddress p (streamOf a)) (BitVec.ofNat 64 next)) (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) := by
    have step := one_store8 (base := 2) (src := 6) e pc34 (by decide) (by decide) (by decide) (frame p) (BitVec.ofNat 64 off) (slot p 16) w34_2 w34_6
      16 (by rfl) (by rfl) (stackScope e 16 (by decide) (by decide)).2 (stackScope e 16 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 38) 38 s34 = event p 38 [(.write,slot p 16,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s34.regs.get? .x2 = some (frame p) := w34_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 16) (by decide)).2.2 (stackScope e 16 (by decide) (by decide)).2 38 (BitVec.ofNat 64 off) m34
    exact ⟨_,run,pc,mem,store_keeps w34_2 (by decide) (by decide),
      store_keeps w34_10 (by decide) (by decide)⟩
  obtain ⟨s40,run40,pc40,m40,w40_2,w40_10,w40_11⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 40] s38 u ∧
        At (a := a) l u 42 ∧ bytes a u = written (written (m) (headAddress p (streamOf a)) (BitVec.ofNat 64 next)) (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (nestedOffset p) := by
    have step := one_addi (src := 2) (dst := 11) e pc38 (by decide) (by decide) (by decide) (frame p) w38_2 (16) (by rfl)
    have obs : observe (address l.actualEntry 40) 40 s38 = event p 40 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 40 s38 11 ((frame p) + sign_extend (m := 64) (16 : BitVec 12))) (t := s38) rfl).trans m38
    have fresh := word_set (s := s38) (n := 11) (base := l.actualEntry) (off := 40) (by decide) ((frame p) + sign_extend (m := 64) (16 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (16 : BitVec 12) = nestedOffset p := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w38_2 (by decide) (by decide) (by decide),
      regStep_keeps w38_10 (by decide) (by decide) (by decide),
      result⟩

  obtain ⟨run42,calleePC,fr⟩ := one_call e pc40 (callTarget e)
  have obs : observe (address l.actualEntry 42) 42 s40 = event p 42 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  rw [obs] at run42
  let u := callStep l.actualEntry a.callee.actualEntry s40
  let mid := written m (headAddress p (streamOf a)) (BitVec.ofNat 64 next)
  have finalMem : bytes a u = written mid (slot p 16) (BitVec.ofNat 64 off) :=
    (bytes_mem_congr (s := u) (t := s40) rfl).trans m40
  have headFrame : MemoryFrame p.stateRegion.Contains m mid :=
    MemoryFrame.store m _ _ (stateFit g (streamHeadFits a)).1
  have stackFrame : MemoryFrame (p.stackWrite .linuxRV).Contains mid (bytes a u) := by
    rw [finalMem]
    exact MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV) (stackFit g (d := 16) (by decide)).1
  have k : Control a u := by
    refine ⟨fr,?_,ctl.memory.trans ((headFrame.weaken (fun _ h => Or.inl h)).trans
      (stackFrame.weaken (fun _ h => Or.inr h))),?_⟩
    · change u.regs.get? .x2 = some (frame p)
      unfold u callStep stage
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact w40_2
    · rw [finalMem]
      exact (ctl.saved.stateWrite g headFrame).loan g _
  refine ⟨u,steps_append run24 (steps_append run26 (steps_append run30 (steps_append run34 (steps_append run38 (steps_append run40 (run42)))))),
    ⟨calleePC,?_,k,?_,?_,?_⟩,?_⟩
  · rw [(actual_release e).2.2]
    unfold u callStep
    rw [read_put_other _ _ _ _ (by decide),read_put]; rfl
  · unfold u callStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_10
  · unfold u callStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_11
  · rw [finalMem]
    have word := congrArg BitVec.toNat (wordWritten mid (slot p 16) (BitVec.ofNat 64 off))
    rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by exact readLE_bound _ _ 8)] at word
    exact word
  · intro i hi
    refine (stackFrame.state g i hi).trans ?_
    exact congrFun (arenaStore g m (streamHeadFits a) nextSmall) i

end Quic.StreamDropRx.RISCV64
