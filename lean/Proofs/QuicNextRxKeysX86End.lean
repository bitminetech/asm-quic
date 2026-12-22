import Proofs.QuicNextRxKeysX86Copy
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


def hpLog (base conn : Val) : List Event :=
  [⟨base+82,7,[(.read,conn+1640,8)]⟩,⟨base+89,7,[(.read,conn+1648,8)]⟩,
   ⟨base+96,7,[(.write,conn+1928,8)]⟩,⟨base+103,7,[(.write,conn+1936,8)]⟩]

theorem hpPathDF (e : Entry base s) (h : Returned base s t) :
    ∃ u, Path base t (hpLog base s.regs.rbx) u ∧ Written base s u ∧
      u.regs.rax = s.mem.readSize .q (s.regs.rbx+1640) ∧
      Post (bottom s) 1712 (pointers base s) s.mem.read u.mem.read ∧ u.flags.df = t.flags.df := by
  have code := imageKept e (t:=t) (fun x f w => h.progress.frame x ((off e).mp f) w)
  have p82 := single82 (s:=t) code h.pc h.live
  let v89 := op82 t
  have pc89 : v89.rip = base+89 := by
    change t.rip+7 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p89 := single89 (s:=v89) code pc89 h.live
  let v96 := op89 v89
  have pc96 : v96.rip = base+96 := by
    change v89.rip+7 = _
    rw [pc89,BitVec.add_assoc];rfl
  have p96 := single96 (s:=v96) code pc96 h.live
  let v103 := op96 v96
  have pc103 : v103.rip = base+103 := by
    change v96.rip+7 = _
    rw [pc96,BitVec.add_assoc];rfl
  let a := hp (pointers base s)
  let b := atByte (dst (pointers base s)) 32
  have start : b.toNat = (dst (pointers base s)).toNat+32 :=
    Quic.DeriveKeys.pos e.inputs.output.bound (by decide)
  have fit : b.toNat + 16 ≤ 2^64 := by have := e.inputs.output.bound;omega
  have part (x : Val) (w : within b 16 x) : within (dst (pointers base s)) 48 x := by
    unfold within at *
    omega
  have src : a = t.regs.rbx+1640 := by rw [h.owner];rfl
  have loc : b = t.regs.rbx+1928 := by
    rw [h.owner]
    change s.regs.rbx+1896+32 = _
    rw [BitVec.add_assoc];rfl
  have code' : readsImage v103.mem.read base x86Image := by
    apply imageKept e (t:=v103)
    intro x f w
    refine Eq.trans ?_ (h.progress.frame x ((off e).mp f) w)
    change (t.mem.writeSize .q (t.regs.rbx+1928) (t.mem.readSize .q (t.regs.rbx+1640))).read x = _
    rw [← loc]
    apply writeAwayPart _ _ _ (by omega)
    exact fun bad => w (part _ ⟨bad.1,Nat.lt_of_lt_of_le bad.2 (Nat.add_le_add_left (by decide : 8 ≤ 16) _)⟩)
  have p103 := single103 (s:=v103) code' pc103 h.live
  let u := op103 v103
  have path : Path base t (hpLog base t.regs.rbx) u :=
    p82.trans (p89.trans (p96.trans p103))
  rw [h.owner] at path
  have effect : u.mem = putPair t.mem a b := by
    rw [putPair,src,loc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have away (x : Val) (far : ¬within b 16 x) : u.mem.read x = t.mem.read x := by
    rw [effect];exact pairAway _ _ _ fit _ far
  have slots (i : Nat) (hi : i ≤ 6) :
      u.mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    apply away
    intro w
    have addr := slotByte e (n:=i) (by omega) hj
    have room := e.stackLower
    apply e.inputs.output.apart _ (part _ w)
    unfold within
    rw [bottomNat e]
    omega
  have post : Post (bottom s) 1712 (pointers base s) s.mem.read u.mem.read := by
    apply finish e.inputs h.progress
    · rw [effect];exact pairCopy t.mem a b
    · exact away
  refine ⟨u,path,⟨?_,h.live,?_,h.sp,⟨fun i hi => (slots _ hi).trans (h.stack.1 i hi),?_⟩⟩,?_,post,rfl⟩
  · exact imageKept e (fun x f w => post.frame x ((off e).mp f) w)
  · change v103.rip+7 = _
    rw [pc103,BitVec.add_assoc];rfl
  · have keep := slots 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at keep
    exact keep.trans h.stack.2
  · change t.mem.readSize .q (t.regs.rbx+1640) = _
    rw [← src]
    apply read_word_unchanged a
    intro i hi
    apply h.progress.frame _ (e.inputs.old.away (by omega))
    have addr : a.toNat = (pointers base s).conn.toNat+1640 :=
      Quic.DeriveKeys.pos e.inputs.connection.bound (i:=1640) (by decide)
    have endAt : (dst (pointers base s)).toNat = (pointers base s).conn.toNat+1896 :=
      Quic.DeriveKeys.pos e.inputs.connection.bound (i:=1896) (by decide)
    have byte : (a+BitVec.ofNat 64 i).toNat = a.toNat+i :=
      Quic.DeriveKeys.pos e.inputs.old.bound (i:=i) (by omega)
    change ¬within (dst (pointers base s)) 48 (a+BitVec.ofNat 64 i)
    unfold within;omega

theorem hpPath (e : Entry base s) (h : Returned base s t) :
    ∃ u, Path base t (hpLog base s.regs.rbx) u ∧ Written base s u ∧
      u.regs.rax = s.mem.readSize .q (s.regs.rbx+1640) ∧
      Post (bottom s) 1712 (pointers base s) s.mem.read u.mem.read := by
  obtain ⟨out,path,ready,ret,post,_⟩ := hpPathDF e h
  exact ⟨out,path,ready,ret,post⟩

end Quic.NextRxKeys.X86_64
