import Proofs.QuicMaybeKeyUpdateX86Calls

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


structure Started (base : Val) (s t : Cpu) : Prop where
  owner : t.regs.rbx = s.regs.rbx
  saved : nonvolatile t = nonvolatile s
  stack : t.regs.rsp = inner s
  link : returnPC t = base+84
  frame : Outside (bottom s) 1864 s.mem.read t.mem.read

theorem enter (e : Entry os base s) (r : Ready base s t 79) :
    ∃ u, Path base t [⟨base+79,5,[(.write,inner s,8)]⟩] u ∧ Started base s u ∧
      Quic.KeyUpdate.X86_64.Entry (updatePC base) u ∧
      Quic.KeyUpdate.X86_64.Grants os (updatePC base) u := by
  let u := pushed s t (updatePC base) (base+84)
  have mem : u.mem = s.mem.writeSize .q (inner s) (base+84) := by
    unfold u pushed;rw [r.memory]
  have g := e.update u rfl r.owner mem
  have ret : returnPC u = base+84 := read_write_word _ _ _
  have sp : u.regs.rsp.toNat = s.regs.rsp.toNat-16 := e.toStart.slot
  have low := e.stackLower
  have high := e.stackUpper
  have align := e.stackAlign
  refine ⟨u,call79 e (r.image e.toStart) r.live r.pc r.stack,⟨r.owner,r.saved,rfl,ret,?_⟩,
    ⟨rfl,r.live,r.forward,g.codeEnd,g.code,g.codeSeparate,g.codeValid,?_,by omega,by omega,by omega,
      g.stackValid,g.inputs,g.labels,g.allowed,g.phaseBit,g.connValid,g.copyEnd,g.copyLoaded,
      g.copySeparate,g.nextValid,g.childValid,g.expandValid⟩,g.grants⟩
  · rw [mem]
    exact e.toStart.push s _
  · change canonical (returnPC u) = _
    rw [ret];exact e.codeValid 84 (by decide)

theorem Started.role (r : Started base s t) (e : Start base s) :
    t.mem.readSize .q (t.regs.rbx+16) = s.mem.readSize .q (s.regs.rbx+16) := by
  rw [r.owner]
  apply read_word_unchanged
  intro i hi
  exact r.frame _ fun h =>
    (e.layout.part (i:=16) (k:=8) (by decide) (by decide)).away hi (widen (by decide) h)

theorem Started.public (r : Started base s t) (q : Started base x y)
    (e : Start base s) (f : Start base x) (pub : Public s x) :
    Quic.KeyUpdate.X86_64.Public t y := by
  refine ⟨?_,r.owner.trans (pub.2.1.trans q.owner.symm),r.link.trans q.link.symm,?_⟩
  · rw [r.stack,q.stack,inner,inner,pub.1]
  · exact (r.role e).trans (pub.2.2.2.2.2.2.trans (q.role f).symm)

structure Changed (base : Val) (s t u : Cpu) : Prop where
  live : u.ms = none
  pc : u.rip = base+84
  stack : u.regs.rsp = s.regs.rsp-8
  saved : nonvolatile u = nonvolatile s
  forward : u.flags.df = false
  rotated : Quic.KeyUpdate.Post (bottom s) 1856 (pointers base s) t.mem.read u.mem.read

theorem Started.changed (r : Started base s t) {log}
    (exec : Quic.KeyUpdate.X86_64.RunTo os (updatePC base) t u log) (df : u.flags.df = false) :
    Changed base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,ip,sp,_,regs,post⟩ := exec
  refine ⟨live,ip.trans r.link,?_,regs.trans r.saved,df,?_⟩
  · rw [sp,r.stack,inner,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · have low : Quic.KeyUpdate.X86_64.bottom t = bottom s := by
      rw [Quic.KeyUpdate.X86_64.bottom,r.stack,inner,BitVec.sub_sub];rfl
    have ptr : Quic.KeyUpdate.X86_64.pointers (updatePC base) t = pointers base s := by
      unfold Quic.KeyUpdate.X86_64.pointers Quic.KeyUpdate.X86_64.work Quic.KeyUpdate.X86_64.inner
      rw [r.owner,r.stack];rfl
    rw [low,ptr] at post
    exact post

theorem Changed.frame (h : Changed base s t u) (r : Started base s t) (e : Start base s) :
    Framed (bottom s) 1864 (pointers base s) s.mem.read u.mem.read :=
  fun a off no => (h.rotated.frame a (fun w => off (e.cover a w)) no).trans (r.frame a off)

end Quic.MaybeKeyUpdate.X86_64
