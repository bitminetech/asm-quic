import Proofs.QuicRandomX86Stage
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

theorem place0 (e : Entry win base s) (h : At base s t u 32 0) :
    ∃ v, Path base u [⟨base+32,9,[(.write,spillAddress s 21,8)]⟩] v ∧ At base s t v 41 1 := by
  have pc : u.rip = base+32 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+32 = spillAddress s 21 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single32 code pc h.live
  rw [addr] at p
  refine ⟨_,p,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change u.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+32) 64) 1
    rw [addr]
    exact h.data.write e (by decide) rfl rfl

theorem place1 (e : Entry win base s) (h : At base s t u 41 1) :
    ∃ v, Path base u [⟨base+41,9,[(.write,spillAddress s 20,8)]⟩] v ∧ At base s t v 50 2 := by
  have pc : u.rip = base+41 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+40 = spillAddress s 20 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single41 code pc h.live
  rw [addr] at p
  refine ⟨_,p,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change u.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+40) 24) 2
    rw [addr]
    exact h.data.write e (by decide) rfl rfl

theorem place2 (e : Entry win base s) (h : At base s t u 50 2) :
    ∃ v, Path base u [⟨base+50,9,[(.write,spillAddress s 19,8)]⟩] v ∧ At base s t v 59 3 := by
  have pc : u.rip = base+50 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+48 = spillAddress s 19 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have p := single50 code pc h.live
  rw [addr] at p
  refine ⟨_,p,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change u.rip+9 = _
    rw [pc,BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+48) 40) 3
    rw [addr]
    exact h.data.write e (by decide) rfl rfl

theorem place3 (e : Entry win base s) (h : At base s t u 59 3) :
    ∃ v, Path base u [⟨base+59,7,[(.read,offset (key s) 0,8)]⟩,⟨base+66,5,[(.write,spillAddress s 18,8)]⟩] v ∧ At base s t v 71 4 := by
  have pc : u.rip = base+59 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+56 = spillAddress s 18 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : u.regs.r15+224 = offset (key s) 0 := by
    rw [h.node,offset,key,BitVec.add_assoc];rfl
  have read : u.mem.readSize .q (u.regs.r15+224) = value s t 3 := by
    rw [src]
    exact h.data.source e (i:=0) (by decide)
  have p := single59 code pc h.live
  rw [src] at p
  let a := op59 u
  have pc' : a.rip = base+66 := by
    change u.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single66 (s:=a) code pc' h.live
  rw [show a.regs.rsp+56 = spillAddress s 18 from addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change a.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+56) a.regs.rax) 4
    rw [addr]
    exact h.data.write e (by decide) rfl read

theorem place4 (e : Entry win base s) (h : At base s t u 71 4) :
    ∃ v, Path base u [⟨base+71,7,[(.read,offset (key s) 8,8)]⟩,⟨base+78,5,[(.write,spillAddress s 17,8)]⟩] v ∧ At base s t v 83 5 := by
  have pc : u.rip = base+71 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+64 = spillAddress s 17 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : u.regs.r15+232 = offset (key s) 8 := by
    rw [h.node,offset,key,BitVec.add_assoc];rfl
  have read : u.mem.readSize .q (u.regs.r15+232) = value s t 4 := by
    rw [src]
    exact h.data.source e (i:=1) (by decide)
  have p := single71 code pc h.live
  rw [src] at p
  let a := op71 u
  have pc' : a.rip = base+78 := by
    change u.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single78 (s:=a) code pc' h.live
  rw [show a.regs.rsp+64 = spillAddress s 17 from addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change a.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+64) a.regs.rax) 5
    rw [addr]
    exact h.data.write e (by decide) rfl read

theorem place5 (e : Entry win base s) (h : At base s t u 83 5) :
    ∃ v, Path base u [⟨base+83,7,[(.read,offset (key s) 16,8)]⟩,⟨base+90,5,[(.write,spillAddress s 16,8)]⟩] v ∧ At base s t v 95 6 := by
  have pc : u.rip = base+83 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+72 = spillAddress s 16 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : u.regs.r15+240 = offset (key s) 16 := by
    rw [h.node,offset,key,BitVec.add_assoc];rfl
  have read : u.mem.readSize .q (u.regs.r15+240) = value s t 5 := by
    rw [src]
    exact h.data.source e (i:=2) (by decide)
  have p := single83 code pc h.live
  rw [src] at p
  let a := op83 u
  have pc' : a.rip = base+90 := by
    change u.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single90 (s:=a) code pc' h.live
  rw [show a.regs.rsp+72 = spillAddress s 16 from addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change a.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+72) a.regs.rax) 6
    rw [addr]
    exact h.data.write e (by decide) rfl read

theorem place6 (e : Entry win base s) (h : At base s t u 95 6) :
    ∃ v, Path base u [⟨base+95,7,[(.read,offset (key s) 24,8)]⟩,⟨base+102,5,[(.write,spillAddress s 15,8)]⟩] v ∧ At base s t v 107 7 := by
  have pc : u.rip = base+95 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+80 = spillAddress s 15 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : u.regs.r15+248 = offset (key s) 24 := by
    rw [h.node,offset,key,BitVec.add_assoc];rfl
  have read : u.mem.readSize .q (u.regs.r15+248) = value s t 6 := by
    rw [src]
    exact h.data.source e (i:=3) (by decide)
  have p := single95 code pc h.live
  rw [src] at p
  let a := op95 u
  have pc' : a.rip = base+102 := by
    change u.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single102 (s:=a) code pc' h.live
  rw [show a.regs.rsp+80 = spillAddress s 15 from addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩⟩
  · change a.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+80) a.regs.rax) 7
    rw [addr]
    exact h.data.write e (by decide) rfl read

theorem place7 (e : Entry win base s) (h : At base s t u 107 7) :
    ∃ v, Path base u [⟨base+107,7,[(.read,offset (key s) 32,8)]⟩,⟨base+114,5,[(.write,spillAddress s 14,8)]⟩] v ∧ At base s t v 119 8 ∧ v.regs.rax = t.mem.readSize .q (counter s) := by
  have pc : u.rip = base+107 := h.pc
  have code := h.data.stable.code e
  have addr : u.regs.rsp+88 = spillAddress s 14 := by
    rw [h.sp,spillAddress,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have src : u.regs.r15+256 = offset (key s) 32 := by
    rw [h.node,offset,key,BitVec.add_assoc];rfl
  have read : u.mem.readSize .q (u.regs.r15+256) = value s t 7 := by
    rw [src]
    exact h.data.source e (i:=4) (by decide)
  have p := single107 code pc h.live
  rw [src] at p
  let a := op107 u
  have pc' : a.rip = base+114 := by
    change u.rip+7 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single114 (s:=a) code pc' h.live
  rw [show a.regs.rsp+88 = spillAddress s 14 from addr] at q
  refine ⟨_,p.trans q,⟨?_,h.live,h.df,h.sp,h.node,h.cursor,h.count,?_⟩,read⟩
  · change a.rip+5 = _
    rw [pc',BitVec.add_assoc];rfl
  · change Stage s t (u.mem.writeSize .q (u.regs.rsp+88) a.regs.rax) 8
    rw [addr]
    exact h.data.write e (by decide) rfl read

def inputLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+32,9,[(.write,spillAddress s 21,8)]⟩] ++
  [⟨base+41,9,[(.write,spillAddress s 20,8)]⟩] ++
  [⟨base+50,9,[(.write,spillAddress s 19,8)]⟩] ++
  [⟨base+59,7,[(.read,offset (key s) 0,8)]⟩,⟨base+66,5,[(.write,spillAddress s 18,8)]⟩] ++
  [⟨base+71,7,[(.read,offset (key s) 8,8)]⟩,⟨base+78,5,[(.write,spillAddress s 17,8)]⟩] ++
  [⟨base+83,7,[(.read,offset (key s) 16,8)]⟩,⟨base+90,5,[(.write,spillAddress s 16,8)]⟩] ++
  [⟨base+95,7,[(.read,offset (key s) 24,8)]⟩,⟨base+102,5,[(.write,spillAddress s 15,8)]⟩] ++
  [⟨base+107,7,[(.read,offset (key s) 32,8)]⟩,⟨base+114,5,[(.write,spillAddress s 14,8)]⟩]

theorem inputs (e : Entry win base s) (h : Head base s off n t) (pos : 0 < n) :
    ∃ u, Path base t (testLog base ++ inputLog base s) u ∧ At base s t u 119 8 ∧ u.regs.rax = t.mem.readSize .q (counter s) := by
  obtain ⟨_,p0,h0⟩ := place0 e (testContinue h)
  obtain ⟨_,p1,h1⟩ := place1 e h0
  obtain ⟨_,p2,h2⟩ := place2 e h1
  obtain ⟨_,p3,h3⟩ := place3 e h2
  obtain ⟨_,p4,h4⟩ := place4 e h3
  obtain ⟨_,p5,h5⟩ := place5 e h4
  obtain ⟨_,p6,h6⟩ := place6 e h5
  obtain ⟨_,p7,h7⟩ := place7 e h6
  exact ⟨_,(h.continuePath e pos).trans (p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7)))))))),h7⟩

#print axioms inputs
end Quic.Random.X86_64
