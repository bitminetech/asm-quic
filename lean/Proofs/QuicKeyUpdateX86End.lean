import Proofs.QuicKeyUpdateX86Reload
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

variable {x y : Cpu} {d : Side} {ra : Nat}


open Quic.ExpandLabel (collect)
open Quic.Copy.X86_64 (Executes)
variable {src : Val} {i k : Nat}

open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.CrxTouches.Registered (read64)

structure Last (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  sp : t.regs.rsp = work s
  owner : t.regs.rbx = s.regs.rbx
  stack : saved s t
  frame : Framed (bottom s) 1856 (pointers base s) s.mem.read t.mem.read
  ret : t.regs.rax = t.mem.readSize .q (s.regs.rbx+1640)

theorem Last.image (r : Last base s t) (e : Entry base s) : readsImage t.mem.read base x86Image :=
  imageKept e (fun a f w => r.frame a ((off e).mp f) w)

theorem Last.store (r : Last base s t) (e : Entry base s) (i : Nat) (fit : i+8 ≤ 2024)
    (later : 1992 ≤ i) (ok : Allowed i 8) (z : Val)
    (mem : u.mem = t.mem.writeSize .q (field (pointers base s) i) z)
    (live : u.ms = none) (sp : u.regs.rsp = work s) (owner : u.regs.rbx = s.regs.rbx)
    (ret : u.regs.rax = t.regs.rax) :
    Last base s u ∧ Change (bottom s) 1856 (pointers base s) i 8 t.mem.read u.mem.read ∧
      read64 u.mem.read (field (pointers base s) i) = z := by
  have span := e.inputs.span fit (by decide)
  have change' : Change (bottom s) 1856 (pointers base s) i 8 t.mem.read u.mem.read := by
    intro x _ far
    rw [mem]
    exact writeAwayPart _ _ _ span.bound _ far
  have keep (n : Nat) (fit : n ≤ 6) :
      u.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    apply read_word_unchanged
    intro j hj
    rw [mem]
    apply writeAwayPart _ _ _ span.bound
    intro hit
    have pos := slotByte e (n:=n) (by omega) hj
    have := e.stackLower
    apply span.apart _ hit
    unfold within
    rw [bottomNat e]
    omega
  refine ⟨⟨live,sp,owner,⟨fun j hj => (keep _ (by omega)).trans (r.stack.1 j hj),?_⟩,
    r.frame.trans (change'.framed e.inputs ok (by decide)),?_⟩,change',?_⟩
  · have z := keep 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at z
    exact z.trans r.stack.2
  · rw [ret,r.ret,wordRead,wordRead]
    exact (change'.wordEq e.inputs (j:=1640) (by omega) (by decide) (by omega)).symm
  · rw [← wordRead,mem,read_write_word]

def endLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+399,8,[(.read,s.regs.rbx+1992,8),(.write,s.regs.rbx+1992,8)]⟩,
   ⟨base+407,11,[(.write,s.regs.rbx+2016,8)]⟩,
   ⟨base+418,11,[(.write,s.regs.rbx+2000,8)]⟩] ++ popLog base s.regs.rsp

theorem endPathDF (e : Entry base s) (h : AfterNext base s t u) :
    ∃ v, Path base u (endLog base s) v ∧ v.ms = none ∧ v.rip = returnPC s ∧
      v.regs.rsp = s.regs.rsp+8 ∧ v.regs.rax = v.mem.readSize .q (s.regs.rbx+1640) ∧
      nonvolatile v = nonvolatile s ∧ Counters (bottom s) 1856 (pointers base s) u.mem.read v.mem.read ∧ v.flags.df = u.flags.df := by
  obtain ⟨⟨live,pc,sp,owner,stack,frame⟩,ret,_⟩ := h
  have r : Last base s u := ⟨live,sp,owner,stack,frame,ret⟩
  have p399 := single399 (s:=u) (r.image e) pc r.live
  rw [r.owner] at p399
  let v399 := op399 u
  have pc407 : v399.rip = base+407 := by
    change u.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have m399 : v399.mem = u.mem.writeSize .q (field (pointers base s) 1992) (phase (pointers base s) u.mem.read ^^^ 1) := by
    change u.mem.writeSize .q (u.regs.rbx+1992) (u.mem.readSize .q (u.regs.rbx+1992) ^^^ 1) = _
    rw [r.owner,wordRead];rfl
  obtain ⟨r399,c399,w399⟩ := r.store e 1992 (by decide) (by decide) (by decide) _
    m399 r.live r.sp r.owner rfl
  have p407 := single407 (s:=v399) (r399.image e) pc407 r399.live
  rw [r399.owner] at p407
  let v407 := op407 v399
  have pc418 : v407.rip = base+418 := by
    change v399.rip+11 = _
    rw [pc407,BitVec.add_assoc];rfl
  have m407 : v407.mem = v399.mem.writeSize .q (field (pointers base s) 2016) 0 := by
    change v399.mem.writeSize .q (v399.regs.rbx+2016) 0 = _
    rw [r399.owner];rfl
  obtain ⟨r407,c407,w407⟩ := r399.store e 2016 (by decide) (by decide) (by decide) _
    m407 r399.live r399.sp r399.owner rfl
  have p418 := single418 (s:=v407) (r407.image e) pc418 r407.live
  rw [r407.owner] at p418
  let v418 := op418 v407
  have pc429 : v418.rip = base+429 := by
    change v407.rip+11 = _
    rw [pc418,BitVec.add_assoc];rfl
  have m418 : v418.mem = v407.mem.writeSize .q (field (pointers base s) 2000) (-1) := by
    change v407.mem.writeSize .q (v407.regs.rbx+2000) (-1) = _
    rw [r407.owner];rfl
  obtain ⟨r418,c418,w418⟩ := r407.store e 2000 (by decide) (by decide) (by decide) _
    m418 r407.live r407.sp r407.owner rfl
  obtain ⟨v,path,mem,sp',ret',live',rax,regs,df⟩ :=
    restorePathDF e (t:=v418) ⟨r418.image e,r418.live,pc429,r418.sp,r418.stack⟩
  refine ⟨v,(p399.trans (p407.trans p418)).trans path,live',ret',sp',?_,regs,?_,df⟩
  · rw [rax,mem,r418.ret]
  rw [mem]
  refine ⟨?_,w418,?_,?_⟩
  · exact (c418.wordEq e.inputs (j:=1992) (by decide) (by decide) (by decide)).trans
      ((c407.wordEq e.inputs (j:=1992) (by decide) (by decide) (by decide)).trans w399)
  · exact (c418.wordEq e.inputs (j:=2016) (by decide) (by decide) (by decide)).trans w407
  · intro a f x y
    change ¬within (field (pointers base s) 1992) 16 a at x
    have := e.inputs.loc (i:=1992) (by decide)
    have := e.inputs.loc (i:=2000) (by decide)
    unfold within at x
    exact (c418 a f (by unfold within;omega)).trans
      ((c407 a f y).trans (c399 a f (by unfold within;omega)))

theorem endPath (e : Entry base s) (h : AfterNext base s t u) :
    ∃ v, Path base u (endLog base s) v ∧ v.ms = none ∧ v.rip = returnPC s ∧
      v.regs.rsp = s.regs.rsp+8 ∧ v.regs.rax = v.mem.readSize .q (s.regs.rbx+1640) ∧
      nonvolatile v = nonvolatile s ∧ Counters (bottom s) 1856 (pointers base s) u.mem.read v.mem.read := by
  obtain ⟨out,path,live,pc,sp,ret,regs,counters,_⟩ := endPathDF e h
  exact ⟨out,path,live,pc,sp,ret,regs,counters⟩

#print axioms endPath
end Quic.KeyUpdate.X86_64
