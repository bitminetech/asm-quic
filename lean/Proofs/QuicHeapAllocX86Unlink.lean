import Proofs.QuicHeapAllocX86Scan

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

theorem unlink (c : Context p) (heap : Heap (stateBytes m p) p.extent)
    {want k offset next : Nat} (bound : k < 64) (head : packed p m (headField k) = offset)
    (present : offset ≠ noBlock) (block : ⟨offset,k,true⟩ ∈ heap.blocks)
    (read : packed p m (heap.start+offset+8) = next)
    (succ : next ≠ noBlock → ⟨next,k,true⟩ ∈ heap.blocks)
    (h : Hold p a (.scan heap.top want k) m s) :
    Goes p a s (.unlink heap.start k offset next) (.splitting heap.start offset want k)
      (commit p m (takeWrites heap.start k next)) := by
  obtain ⟨g,pc,sz,req,order,power⟩ := h
  have fixed : fixedBytes ≤ p.extent := by have room := heap.containsHeap; omega
  have header : 944+8 ≤ p.extent := by unfold fixedBytes at fixed; omega
  have fit := (offset_free_bounds heap block).2
  obtain ⟨u,pre,gu,pu,r11,_,r9,rc,r10⟩ := scanHead c g pc order fixed bound
  rw [head,if_neg present] at pu
  rw [head] at r11
  let s85 := retire p.entry u 85
  have t85 := gu.tick c (off := 85) (by decide) pu
  have g85 : Good p a s85 m := gu.next (off := 85) (by decide) rfl
  let s92 := retire p.entry s85 92
  have t92 := g85.tick c (off := 92) (by decide) rfl
  have g92 : Good p a s92 m := g85.next (off := 92) (by decide) rfl
  let s95 := retire p.entry s92 95
  have t95 := g92.tick c (off := 95) (by decide) rfl
  have g95 : Good p a s95 m := g92.next (off := 95) (by decide) rfl
  let s99 := retire p.entry s95 99
  have t99 := g95.tick c (off := 99) (by decide) rfl
  have g99 : Good p a s99 m := g95.next (off := 99) (by decide) rfl

  have obs85 : observe p.entry 85 u = ⟨p.entry+85,7,some (.read,p.state+944,8)⟩ := by
    rw [← gu.state]; rfl
  rw [obs85] at t85
  have start : s85.regs.r8 = BitVec.ofNat 64 heap.start := by
    change u.mem.readSize .q (u.regs.rdi+BitVec.ofNat 64 944) = _
    rw [gu.state,gu.read c header]
    exact congrArg (BitVec.ofNat 64) heap.startWord
  have base : s92.regs.r8 = p.state + BitVec.ofNat 64 heap.start := by
    change s85.regs.r8 + s85.regs.rdi = _
    rw [start,g85.state,BitVec.add_comm]
  have ptr : s95.regs.rsi = p.state + BitVec.ofNat 64 (heap.start+offset) := by
    change s92.regs.r8 + u.regs.r11 = _
    rw [base,r11,stateAdd]
  have field : s95.regs.rsi+8 = p.state + BitVec.ofNat 64 (heap.start+offset+8) := by
    rw [ptr]; exact stateAdd _ _ _
  have obs99 : observe p.entry 99 s95 =
      ⟨p.entry+99,4,some (.read,p.state + BitVec.ofNat 64 (heap.start+offset+8),8)⟩ := by
    rw [← field]; rfl
  rw [obs99] at t99
  have link : s99.regs.rax = BitVec.ofNat 64 next := by
    change s95.mem.readSize .q (s95.regs.rsi+8) = _
    rw [field,g95.read c (by omega),read]
  have slot : s99.regs.rdi + s99.regs.rcx*8 + 968 = p.state + BitVec.ofNat 64 (headField k) := by
    change u.regs.rdi+u.regs.rcx*8+968 = _
    rw [gu.state,rc,order,head_address]
  let s103 := retire p.entry s99 103
  have t103 := g99.tick c (off := 103) (by decide) rfl
  have obs103 : observe p.entry 103 s99 = ⟨p.entry + 103,8,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩ := by
    rw [← slot]; rfl
  rw [obs103] at t103
  have g103 := g99.write (t := s103) (off := 111) c .q (by decide)
    (headField k) (next) (show (headField k)+8 ≤ p.extent from Nat.le_trans (head_fits bound) fixed)
    (by rw [← slot]; rw [← link]; rfl)
  let s111 := retire p.entry s103 111
  have t111 := g103.tick c (off := 111) (by decide) rfl
  have g111 : Good p a s111 ((relocate p ⟨headField k,8,next⟩).apply m) := g103.next (off := 111) (by decide) rfl
  let s115 := retire p.entry s111 115
  have t115 := g111.tick c (off := 115) (by decide) rfl
  have g115 : Good p a s115 ((relocate p ⟨headField k,8,next⟩).apply m) := g111.next (off := 115) (by decide) rfl

  have cont : s115.rip = addr p.entry (if next = noBlock then 126 else 117) := by
    change addr p.entry (if (cmp s103 .q s99.regs.rax (-1)).flags.zf then 126 else 117) = _
    rw [checkZF,link]
    have eq : BitVec.ofNat 64 next = -1 ↔ next = noBlock := by
      constructor
      · intro h
        have bound := readBound p m (heap.start+offset+8)
        rw [read] at bound
        have z := congrArg BitVec.toNat h
        change next % 2^64 = noBlock at z
        rwa [Nat.mod_eq_of_lt bound] at z
      · intro h; rw [h]; rfl
    simp only [decide_eq_true_eq,eq]
  have trace := steps_append pre (steps_append t85 (steps_append t92 (steps_append t95 (steps_append t99 (steps_append t103 (steps_append t111 (t115)))))))
  by_cases no : next = noBlock
  · rw [if_pos no] at cont
    unfold Goes
    simp only [xTrace,takeWrites,if_pos no,List.append_nil]
    exact ⟨s115,trace,g115,cont,base,r11,ptr,r9.trans req,rc.trans order,r10.trans power⟩
  rw [if_neg no] at cont
  have endFit := (offset_free_bounds heap (succ no)).2
  have prev : s115.regs.r8+s115.regs.rax+16 = p.state + BitVec.ofNat 64 (heap.start+next+16) := by
    change s92.regs.r8+s99.regs.rax+16 = _
    rw [base,link,stateAdd]; exact stateAdd _ _ _
  let s117 := retire p.entry s115 117
  have t117 := g115.tick c (off := 117) (by decide) cont
  have obs117 : observe p.entry 117 s115 = ⟨p.entry + 117,9,some (.write,p.state + BitVec.ofNat 64 (heap.start+next+16),8)⟩ := by
    rw [← prev]; rfl
  rw [obs117] at t117
  have g117 := g115.write (t := s117) (off := 126) c .q (by decide)
    (heap.start+next+16) (noBlock) (show (heap.start+next+16)+8 ≤ p.extent from by omega)
    (by rw [← prev]; rfl)

  unfold Goes
  simp only [xTrace,takeWrites,if_neg no]
  exact ⟨s117,steps_append trace t117,g117,rfl,base,r11,ptr,r9.trans req,rc.trans order,r10.trans power⟩

end Quic.HeapAlloc.X86_64
