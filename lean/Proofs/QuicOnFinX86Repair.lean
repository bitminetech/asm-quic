import Proofs.QuicOnFinX86Child
import Proofs.QuicOnFinRestore
import Proofs.QuicExpandLabelX86Data

namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect)
open Quic.ExpandLabel.X86_64 (byteAt)

theorem wordFrame (m : Mem) (a v : Val) (h : a.toNat+8 ≤ 2^64) :
    Outside a 8 m.read (m.writeSize .q a v).read := by
  intro x hx
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  subst x
  exact hx (inside h hj)

def Patch (s u : Cpu) (m : Mem) (i : Nat) :=
  Restored (s.regs.rbp+616) s.mem.read u.mem.read m.read i

theorem Patch.next (r : Patch s u m i) (e : Entry os base s)
    (addr : a = atByte (s.regs.rbp+616) i) (hi : i+8 ≤ 32)
    (val : v = s.mem.readSize .q a) :
    Patch s u (m.writeSize .q a v) (i+8) := by
  subst a v
  have h : (s.regs.rbp+616).toNat + 32 ≤ 2^64 := e.buffers.fit
  refine r.extend h hi (by omega) ?_ (wordFrame _ _ _ (by rw [indexNat h (by omega)];omega))
  intro j hj
  rw [← byteAt _ _ _ hj,read_write_word,byteAt _ _ _ hj]

theorem Patch.stable (r : Patch s u m i) (e : Entry os base s) (st : Stable s u.mem)
    (hi : i ≤ 32) : Stable s m := by
  intro a ha
  exact (Restored.keep r hi (e.apart ha).1).trans (st a ha)

structure Returned (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+74
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-168
  wire : t.regs.r12 = s.regs.rdi
  tls : t.regs.rbp = s.regs.rbp
  stable : Stable s t.mem
  saved : cached s t
  result : Produced (bottom s) 2000 (pointers base s) (count s) s.mem.read t.mem.read (s.regs.rsp-136)

theorem returned (h : Launch base s t) (e : Entry os base s)
    (live : u.ms = none) (pc : u.rip = Quic.FinishedMac.X86_64.returnPC t)
    (sp : u.regs.rsp = t.regs.rsp+8) (nv : nonvolatile u = nonvolatile t) (df : u.flags.df = false)
    (out : Quic.FinishedMac.Post (Quic.FinishedMac.X86_64.bottom t) 1824
      (Quic.FinishedMac.X86_64.pointers (macPC base) t) (Quic.FinishedMac.X86_64.count t)
      t.mem.read u.mem.read) : Returned base s u := by
  rw [h.low,h.args,h.length e] at out
  have post := produced e.buffers e.length (by decide) e.temp h.data out
  simp only [nonvolatile,Prod.mk.injEq] at nv
  refine ⟨pc.trans h.link,live,df,?_,nv.2.2.1.trans h.wire,nv.2.1.trans h.tls,?_,?_,post⟩
  · rw [sp,h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · intro x hx
    obtain ⟨w,y⟩ := e.apart hx
    have sub : ¬within (bottom s) 1824 x := by unfold within at *;omega
    have other : ¬within (s.regs.rsp-136) 32 x := by
      rw [within,e.scratch]
      rw [within] at y
      omega
    exact (out.frame x sub w other).trans (h.stable x hx)
  · unfold cached
    rw [nv.1,nv.2.2.2.1,nv.2.2.2.2.1,nv.2.2.2.2.2]
    exact h.saved

structure Ready (base : Val) (s t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + (if i < 32 then 112 else 131)
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-168
  wire : t.regs.rdi = s.regs.rdi
  output : t.regs.rsi = s.regs.rsp-136
  index : t.regs.rcx = BitVec.ofNat 64 i
  stable : Stable s t.mem
  frame : Outside (bottom s) 2000 s.mem.read t.mem.read
  mac : collect t.mem.read (s.regs.rsp-136) 32 =
    (Quic.FinishedMac.reference (inputs (pointers base s) (count s) s.mem.read)).mac
  copied : ∀ j < i, t.mem.read (atByte (s.regs.rsp-104) j) = s.mem.read (atByte s.regs.rdi j)

def repairLog (base tls : Val) : List Event :=
  [⟨base+74,7,[(.write,tls+616,8)]⟩,⟨base+81,7,[(.write,tls+624,8)]⟩,
   ⟨base+88,7,[(.write,tls+632,8)]⟩,⟨base+95,7,[(.write,tls+640,8)]⟩,
   ⟨base+102,3,[]⟩,⟨base+105,5,[]⟩,⟨base+110,2,[]⟩]

theorem repair (e : Entry os base s) (h : Returned base s t) :
    ∃ v, Path base t (repairLog base s.regs.rbp) v ∧ Ready base s v 0 := by
  let t74 := t
  have pc74 := h.pc
  have r74 : Patch s t t74.mem 0 := Restored.zero _ _ _
  have st74 := h.stable
  have p74 := single74 (s:=t74) (st74.code e) pc74 h.live
  let t81 := op74 t74
  have pc81 : t81.rip = base+81 := by
    change t74.rip+7 = _
    rw [pc74,BitVec.add_assoc];rfl
  have r81 : Patch s t t81.mem 8 := by
    apply Patch.next (i:=0) r74 e _ (by decide)
    · change t.regs.rbx = s.mem.readSize .q (t.regs.rbp+616)
      rw [h.tls]
      exact h.saved.1
    · change t.regs.rbp+616 = s.regs.rbp+616+BitVec.ofNat 64 0
      rw [h.tls,BitVec.add_assoc];rfl
  have st81 := Patch.stable r81 e h.stable (by decide)
  have p81 := single81 (s:=t81) (st81.code e) pc81 h.live
  let t88 := op81 t81
  have pc88 : t88.rip = base+88 := by
    change t81.rip+7 = _
    rw [pc81,BitVec.add_assoc];rfl
  have r88 : Patch s t t88.mem 16 := by
    apply Patch.next (i:=8) r81 e _ (by decide)
    · change t.regs.r13 = s.mem.readSize .q (t.regs.rbp+624)
      rw [h.tls]
      exact h.saved.2.1
    · change t.regs.rbp+624 = s.regs.rbp+616+BitVec.ofNat 64 8
      rw [h.tls,BitVec.add_assoc];rfl
  have st88 := Patch.stable r88 e h.stable (by decide)
  have p88 := single88 (s:=t88) (st88.code e) pc88 h.live
  let t95 := op88 t88
  have pc95 : t95.rip = base+95 := by
    change t88.rip+7 = _
    rw [pc88,BitVec.add_assoc];rfl
  have r95 : Patch s t t95.mem 24 := by
    apply Patch.next (i:=16) r88 e _ (by decide)
    · change t.regs.r14 = s.mem.readSize .q (t.regs.rbp+632)
      rw [h.tls]
      exact h.saved.2.2.1
    · change t.regs.rbp+632 = s.regs.rbp+616+BitVec.ofNat 64 16
      rw [h.tls,BitVec.add_assoc];rfl
  have st95 := Patch.stable r95 e h.stable (by decide)
  have p95 := single95 (s:=t95) (st95.code e) pc95 h.live
  let t102 := op95 t95
  have pc102 : t102.rip = base+102 := by
    change t95.rip+7 = _
    rw [pc95,BitVec.add_assoc];rfl
  have r102 : Patch s t t102.mem 32 := by
    apply Patch.next (i:=24) r95 e _ (by decide)
    · change t.regs.r15 = s.mem.readSize .q (t.regs.rbp+640)
      rw [h.tls]
      exact h.saved.2.2.2
    · change t.regs.rbp+640 = s.regs.rbp+616+BitVec.ofNat 64 24
      rw [h.tls,BitVec.add_assoc];rfl
  have st102 := Patch.stable r102 e h.stable (by decide)
  have p102 := single102 (s:=t102) (st102.code e) pc102 h.live
  let t105 := op102 t102
  have pc105 : t105.rip = base+105 := by
    change t102.rip+3 = _
    rw [pc102,BitVec.add_assoc];rfl
  have p105 := single105 (s:=t105) (st102.code e) pc105 h.live
  let t110 := op105 t105
  have pc110 : t110.rip = base+110 := by
    change t105.rip+5 = _
    rw [pc105,BitVec.add_assoc];rfl
  have p110 := single110 (s:=t110) (st102.code e) pc110 h.live
  let t112 := op110 t110
  have pc112 : t112.rip = base+112 := by
    change t110.rip+2 = _
    rw [pc110,BitVec.add_assoc];rfl
  have data := recovered e.buffers r102 h.result (fun _ hi => e.temp _ (inside e.room.bound hi))
  have path := p74.trans (p81.trans (p88.trans (p95.trans (p102.trans (p105.trans p110)))))
  change Path base t (repairLog base t.regs.rbp) t112 at path
  rw [h.tls] at path
  refine ⟨_,path,pc112,h.live,h.forward,h.sp,h.wire,?_,rfl,st102,data.1,data.2,by intro j hj;omega⟩
  change t.regs.rsp+32 = _
  rw [h.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl

end Quic.OnFin.X86_64
