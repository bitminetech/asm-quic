import Proofs.QuicHeapAllocX86SizingRun

namespace Quic.HeapAlloc.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {l : Load profile} {a : Invocation} {p : Buffers} {s t : Cpu} {m : Bytes} {off : Nat}

theorem scanHead (c : Context p) (g : Good p a s m) (pc : s.rip = addr p.entry 54)
    {k : Nat} (order : s.regs.rcx = BitVec.ofNat 64 k)
    (fit : fixedBytes ≤ p.extent) (hi : k < 64) :
    let v := packed p m (headField k)
    ∃ t, Steps p.entry
      [⟨p.entry+54,8,some (.read,p.state+BitVec.ofNat 64 (headField k),8)⟩,
       ⟨p.entry+62,4,none⟩,⟨p.entry+66,2,none⟩] s t ∧ Good p a t m ∧
      t.rip = addr p.entry (if v = noBlock then 68 else 85) ∧
      t.regs.r11 = BitVec.ofNat 64 v ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.rcx = s.regs.rcx ∧ t.regs.r10 = s.regs.r10 := by
  let s54 := retire p.entry s 54
  have t54 := g.tick c (off := 54) (by decide) pc
  have g54 : Good p a s54 m := g.next (off := 54) (by decide) rfl
  let s62 := retire p.entry s54 62
  have t62 := g54.tick c (off := 62) (by decide) rfl
  have g62 : Good p a s62 m := g54.next (off := 62) (by decide) rfl
  let s66 := retire p.entry s62 66
  have t66 := g62.tick c (off := 66) (by decide) rfl
  have g66 : Good p a s66 m := g62.next (off := 66) (by decide) rfl

  let v := packed p m (headField k)
  have pointer : s.regs.rdi + s.regs.rcx*8 + 968 = p.state + BitVec.ofNat 64 (headField k) := by
    rw [g.state,order,head_address]
  have load : s54.regs.r11 = BitVec.ofNat 64 v := by
    change s.mem.readSize .q (s.regs.rdi+s.regs.rcx*8+968) = _
    rw [pointer,g.read c (Nat.le_trans (head_fits hi) fit)]
  have eq : BitVec.ofNat 64 v = -1 ↔ v = noBlock := by
    constructor
    · intro h
      have b : v < 2^64 := readBound _ _ _
      have z := congrArg BitVec.toNat h
      change v % 2^64 = noBlock at z
      rwa [Nat.mod_eq_of_lt b] at z
    · intro h
      rw [h]; rfl
  have obs : observe p.entry 54 s =
      ⟨p.entry+54,8,some (.read,p.state+BitVec.ofNat 64 (headField k),8)⟩ := by
    rw [← pointer]; rfl
  rw [obs] at t54
  refine ⟨s66,steps_append t54 (steps_append t62 t66),g66,?_,load,rfl,rfl,rfl,rfl⟩
  change addr p.entry (if !(cmp s54 .q s54.regs.r11 (-1)).flags.zf then 85 else 68) =
    addr p.entry (if v = noBlock then 68 else 85)
  rw [checkZF,load]
  by_cases e : v = noBlock
  · rw [decide_eq_true (eq.mpr e),if_pos e]; rfl
  · rw [decide_eq_false (mt eq.mp e),if_neg e]; rfl

theorem scanEmpty (c : Context p) {k top want : Nat}
    (fit : fixedBytes ≤ p.extent) (le : k ≤ top) (bound : top < 64)
    (absent : packed p m (headField k) = noBlock) (h : Hold p a (.scan top want k) m s) :
    if k = top then Goes p a s (.exhausted k) .empty m
    else Goes p a s (.skip k) (.scan top want (k+1)) m := by
  obtain ⟨g,pc,sz,req,order,block⟩ := h
  obtain ⟨u,run,gu,pu,_,r8,r9,rc,r10⟩ := scanHead c g pc order fit (by omega)
  rw [if_pos absent] at pu
  let s68 := retire p.entry u 68
  have t68 := gu.tick c (off := 68) (by decide) pu
  have g68 : Good p a s68 m := gu.next (off := 68) (by decide) rfl
  let s71 := retire p.entry s68 71
  have t71 := g68.tick c (off := 71) (by decide) rfl
  have g71 : Good p a s71 m := g68.next (off := 71) (by decide) rfl

  have compare : s71.rip = addr p.entry (if k = top then 218 else 77) := by
    have eq : BitVec.ofNat 64 (blockBytes k) = BitVec.ofNat 64 (blockBytes top) ↔ k = top := by
      constructor
      · intro h
        have a := block_max bound
        have b := block_max (show k < 64 by omega)
        have both := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at both
        exact Nat.le_antisymm le (block_le_block.mp (Nat.le_of_eq both.symm))
      · intro h; rw [h]
    change addr p.entry (if (cmp u .q u.regs.r10 u.regs.r8).flags.zf then 218 else 77) = _
    rw [checkZF,r10,r8,block,sz]
    by_cases e : k = top <;> simp [eq,e]
  by_cases stop : k = top
  · rw [if_pos stop] at compare ⊢
    exact ⟨_,steps_append run (steps_append t68 t71),g71,compare⟩
  rw [if_neg stop] at compare ⊢
  let s77 := retire p.entry s71 77
  have t77 := g71.tick c (off := 77) (by decide) compare
  have g77 : Good p a s77 m := g71.next (off := 77) (by decide) rfl
  let s80 := retire p.entry s77 80
  have t80 := g77.tick c (off := 80) (by decide) rfl
  have g80 : Good p a s80 m := g77.next (off := 80) (by decide) rfl
  let s83 := retire p.entry s80 83
  have t83 := g80.tick c (off := 83) (by decide) rfl
  have g83 : Good p a s83 m := g80.next (off := 83) (by decide) rfl

  refine ⟨_,steps_append run (steps_append t68 (steps_append t71 (steps_append t77
      (steps_append t80 t83)))),g83,rfl,r8.trans sz,r9.trans req,?_,?_⟩
  · change u.regs.rcx + 1 = _
    rw [rc,order,BitVec.ofNat_add]; rfl
  · change u.regs.r10 + u.regs.r10 = _
    rw [r10,block,block_double,Nat.mul_two,BitVec.ofNat_add]

end Quic.HeapAlloc.X86_64
