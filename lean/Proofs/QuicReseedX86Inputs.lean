import Proofs.QuicReseedX86Scalar
import Proofs.QuicReseedX86Stage
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


structure At (s t : Cpu) (base : Val) (pcOff n : Nat) : Prop where
  pc : t.rip = offset base pcOff
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp-184
  keyReg : t.regs.r15 = s.regs.r15
  arg : t.regs.rdi = entropy s
  data : Stage s t.mem n

theorem start (e : Entry win base s) : At s (adjust s) base 17 0 :=
  ⟨congrArg (·+17) e.pc,e.running,rfl,rfl,rfl,initial e⟩

theorem place0 (e : Entry win base s) (h : At s t base 17 0) :
    ∃ u, Path base t [⟨base+17,9,[(.write,spillAddress s 19,8)]⟩] u ∧
      At s u base 26 1 := by
  have pc : t.rip = base+17 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+32 = spillAddress s 19 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single17 code pc h.live
  rw [dst] at p
  refine ⟨_,p,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change t.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+32) 88) 1
    rw [dst]
    exact h.data.write e 19 (by decide) (by decide) (fun _ => rfl)

theorem place1 (e : Entry win base s) (h : At s t base 26 1) :
    ∃ u, Path base t [⟨base+26,9,[(.write,spillAddress s 18,8)]⟩] u ∧
      At s u base 35 2 := by
  have pc : t.rip = base+26 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+40 = spillAddress s 18 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single26 code pc h.live
  rw [dst] at p
  refine ⟨_,p,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change t.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+40) 24) 2
    rw [dst]
    exact h.data.write e 18 (by decide) (by decide) (fun _ => rfl)

theorem place2 (e : Entry win base s) (h : At s t base 35 2) :
    ∃ u, Path base t [⟨base+35,9,[(.write,spillAddress s 17,8)]⟩] u ∧
      At s u base 44 3 := by
  have pc : t.rip = base+35 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+48 = spillAddress s 17 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single35 code pc h.live
  rw [dst] at p
  refine ⟨_,p,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change t.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+48) 64) 3
    rw [dst]
    exact h.data.write e 17 (by decide) (by decide) (fun _ => rfl)

theorem place3 (e : Entry win base s) (h : At s t base 44 3) :
    ∃ u, Path base t [⟨base+44,7,[(.read,offset (key s) 0,8)]⟩,⟨base+51,5,[(.write,spillAddress s 16,8)]⟩] u ∧
      At s u base 56 4 := by
  have pc : t.rip = base+44 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+56 = spillAddress s 16 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.r15+224 = offset (key s) 0 := by
    rw [h.keyReg,offset,key,BitVec.add_assoc];rfl
  have read : t.mem.readSize .q (t.regs.r15+224) = value s 3 := by
    rw [src]
    exact h.data.source e (a:=key s) (.inl rfl) (i:=0) (by decide)
  have p := single44 code pc h.live
  rw [src] at p
  let v := op44 t
  have pc' : v.rip = base+51 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single51 (s:=v) code pc' h.live
  rw [show v.regs.rsp+56 = spillAddress s 16 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+56) v.regs.rax) 4
    rw [dst]
    exact h.data.write e 16 (by decide) (by decide) (fun _ => read)

theorem place4 (e : Entry win base s) (h : At s t base 56 4) :
    ∃ u, Path base t [⟨base+56,7,[(.read,offset (key s) 8,8)]⟩,⟨base+63,5,[(.write,spillAddress s 15,8)]⟩] u ∧
      At s u base 68 5 := by
  have pc : t.rip = base+56 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+64 = spillAddress s 15 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.r15+232 = offset (key s) 8 := by
    rw [h.keyReg,offset,key,BitVec.add_assoc];rfl
  have read : t.mem.readSize .q (t.regs.r15+232) = value s 4 := by
    rw [src]
    exact h.data.source e (a:=key s) (.inl rfl) (i:=1) (by decide)
  have p := single56 code pc h.live
  rw [src] at p
  let v := op56 t
  have pc' : v.rip = base+63 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single63 (s:=v) code pc' h.live
  rw [show v.regs.rsp+64 = spillAddress s 15 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+64) v.regs.rax) 5
    rw [dst]
    exact h.data.write e 15 (by decide) (by decide) (fun _ => read)

theorem place5 (e : Entry win base s) (h : At s t base 68 5) :
    ∃ u, Path base t [⟨base+68,7,[(.read,offset (key s) 16,8)]⟩,⟨base+75,5,[(.write,spillAddress s 14,8)]⟩] u ∧
      At s u base 80 6 := by
  have pc : t.rip = base+68 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+72 = spillAddress s 14 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.r15+240 = offset (key s) 16 := by
    rw [h.keyReg,offset,key,BitVec.add_assoc];rfl
  have read : t.mem.readSize .q (t.regs.r15+240) = value s 5 := by
    rw [src]
    exact h.data.source e (a:=key s) (.inl rfl) (i:=2) (by decide)
  have p := single68 code pc h.live
  rw [src] at p
  let v := op68 t
  have pc' : v.rip = base+75 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single75 (s:=v) code pc' h.live
  rw [show v.regs.rsp+72 = spillAddress s 14 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+72) v.regs.rax) 6
    rw [dst]
    exact h.data.write e 14 (by decide) (by decide) (fun _ => read)

theorem place6 (e : Entry win base s) (h : At s t base 80 6) :
    ∃ u, Path base t [⟨base+80,7,[(.read,offset (key s) 24,8)]⟩,⟨base+87,5,[(.write,spillAddress s 13,8)]⟩] u ∧
      At s u base 92 7 := by
  have pc : t.rip = base+80 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+80 = spillAddress s 13 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.r15+248 = offset (key s) 24 := by
    rw [h.keyReg,offset,key,BitVec.add_assoc];rfl
  have read : t.mem.readSize .q (t.regs.r15+248) = value s 6 := by
    rw [src]
    exact h.data.source e (a:=key s) (.inl rfl) (i:=3) (by decide)
  have p := single80 code pc h.live
  rw [src] at p
  let v := op80 t
  have pc' : v.rip = base+87 := by
    change t.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single87 (s:=v) code pc' h.live
  rw [show v.regs.rsp+80 = spillAddress s 13 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+80) v.regs.rax) 7
    rw [dst]
    exact h.data.write e 13 (by decide) (by decide) (fun _ => read)

theorem place7 (e : Entry win base s) (h : At s t base 92 7) :
    ∃ u, Path base t [⟨base+92,3,[(.read,offset (entropy s) 0,8)]⟩,⟨base+95,5,[(.write,spillAddress s 12,8)]⟩] u ∧
      At s u base 100 8 := by
  have pc : t.rip = base+92 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+88 = spillAddress s 12 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.rdi+0 = offset (entropy s) 0 := by
    rw [h.arg];rfl
  have read : t.mem.readSize .q (t.regs.rdi+0) = value s 7 := by
    rw [src]
    exact h.data.source e (a:=entropy s) (.inr rfl) (i:=0) (by decide)
  have p := single92 code pc h.live
  rw [src] at p
  let v := op92 t
  have pc' : v.rip = base+95 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single95 (s:=v) code pc' h.live
  rw [show v.regs.rsp+88 = spillAddress s 12 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+88) v.regs.rax) 8
    rw [dst]
    exact h.data.write e 12 (by decide) (by decide) (fun _ => read)

theorem place8 (e : Entry win base s) (h : At s t base 100 8) :
    ∃ u, Path base t [⟨base+100,4,[(.read,offset (entropy s) 8,8)]⟩,⟨base+104,5,[(.write,spillAddress s 11,8)]⟩] u ∧
      At s u base 109 9 := by
  have pc : t.rip = base+100 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+96 = spillAddress s 11 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.rdi+8 = offset (entropy s) 8 := by
    rw [h.arg];rfl
  have read : t.mem.readSize .q (t.regs.rdi+8) = value s 8 := by
    rw [src]
    exact h.data.source e (a:=entropy s) (.inr rfl) (i:=1) (by decide)
  have p := single100 code pc h.live
  rw [src] at p
  let v := op100 t
  have pc' : v.rip = base+104 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single104 (s:=v) code pc' h.live
  rw [show v.regs.rsp+96 = spillAddress s 11 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+96) v.regs.rax) 9
    rw [dst]
    exact h.data.write e 11 (by decide) (by decide) (fun _ => read)

theorem place9 (e : Entry win base s) (h : At s t base 109 9) :
    ∃ u, Path base t [⟨base+109,4,[(.read,offset (entropy s) 16,8)]⟩,⟨base+113,5,[(.write,spillAddress s 10,8)]⟩] u ∧
      At s u base 118 10 := by
  have pc : t.rip = base+109 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+104 = spillAddress s 10 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.rdi+16 = offset (entropy s) 16 := by
    rw [h.arg];rfl
  have read : t.mem.readSize .q (t.regs.rdi+16) = value s 9 := by
    rw [src]
    exact h.data.source e (a:=entropy s) (.inr rfl) (i:=2) (by decide)
  have p := single109 code pc h.live
  rw [src] at p
  let v := op109 t
  have pc' : v.rip = base+113 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single113 (s:=v) code pc' h.live
  rw [show v.regs.rsp+104 = spillAddress s 10 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+104) v.regs.rax) 10
    rw [dst]
    exact h.data.write e 10 (by decide) (by decide) (fun _ => read)

theorem place10 (e : Entry win base s) (h : At s t base 118 10) :
    ∃ u, Path base t [⟨base+118,4,[(.read,offset (entropy s) 24,8)]⟩,⟨base+122,5,[(.write,spillAddress s 9,8)]⟩] u ∧
      At s u base 127 11 := by
  have pc : t.rip = base+118 := h.pc
  have code := h.data.code e
  have dst : t.regs.rsp+112 = spillAddress s 9 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : t.regs.rdi+24 = offset (entropy s) 24 := by
    rw [h.arg];rfl
  have read : t.mem.readSize .q (t.regs.rdi+24) = value s 10 := by
    rw [src]
    exact h.data.source e (a:=entropy s) (.inr rfl) (i:=3) (by decide)
  have p := single118 code pc h.live
  rw [src] at p
  let v := op118 t
  have pc' : v.rip = base+122 := by
    change t.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single122 (s:=v) code pc' h.live
  rw [show v.regs.rsp+112 = spillAddress s 9 from dst] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.sp,h.keyReg,h.arg,?_⟩⟩
  · change v.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s (t.mem.writeSize .q (t.regs.rsp+112) v.regs.rax) 11
    rw [dst]
    exact h.data.write e 9 (by decide) (by decide) (fun _ => read)

def inputLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+17,9,[(.write,spillAddress s 19,8)]⟩] ++
  [⟨base+26,9,[(.write,spillAddress s 18,8)]⟩] ++
  [⟨base+35,9,[(.write,spillAddress s 17,8)]⟩] ++
  [⟨base+44,7,[(.read,offset (key s) 0,8)]⟩,⟨base+51,5,[(.write,spillAddress s 16,8)]⟩] ++
  [⟨base+56,7,[(.read,offset (key s) 8,8)]⟩,⟨base+63,5,[(.write,spillAddress s 15,8)]⟩] ++
  [⟨base+68,7,[(.read,offset (key s) 16,8)]⟩,⟨base+75,5,[(.write,spillAddress s 14,8)]⟩] ++
  [⟨base+80,7,[(.read,offset (key s) 24,8)]⟩,⟨base+87,5,[(.write,spillAddress s 13,8)]⟩] ++
  [⟨base+92,3,[(.read,offset (entropy s) 0,8)]⟩,⟨base+95,5,[(.write,spillAddress s 12,8)]⟩] ++
  [⟨base+100,4,[(.read,offset (entropy s) 8,8)]⟩,⟨base+104,5,[(.write,spillAddress s 11,8)]⟩] ++
  [⟨base+109,4,[(.read,offset (entropy s) 16,8)]⟩,⟨base+113,5,[(.write,spillAddress s 10,8)]⟩] ++
  [⟨base+118,4,[(.read,offset (entropy s) 24,8)]⟩,⟨base+122,5,[(.write,spillAddress s 9,8)]⟩]

theorem inputs (e : Entry win base s) :
    ∃ u, Path base (adjust s) (inputLog base s) u ∧ At s u base 127 11 := by
  obtain ⟨_,p0,h0⟩ := place0 e (start e)
  obtain ⟨_,p1,h1⟩ := place1 e h0
  obtain ⟨_,p2,h2⟩ := place2 e h1
  obtain ⟨_,p3,h3⟩ := place3 e h2
  obtain ⟨_,p4,h4⟩ := place4 e h3
  obtain ⟨_,p5,h5⟩ := place5 e h4
  obtain ⟨_,p6,h6⟩ := place6 e h5
  obtain ⟨_,p7,h7⟩ := place7 e h6
  obtain ⟨_,p8,h8⟩ := place8 e h7
  obtain ⟨_,p9,h9⟩ := place9 e h8
  obtain ⟨_,p10,h10⟩ := place10 e h9
  exact ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10)))))))))),h10⟩

end Quic.Reseed.X86_64
