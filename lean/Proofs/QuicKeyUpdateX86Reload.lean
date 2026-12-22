import Proofs.QuicKeyUpdateX86NextCall
import Proofs.QuicKeyUpdateX86Tx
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

open Quic.NextRxKeys.X86_64 (putPair pairCopy pairAway writeAwayPart)

theorem fieldStore (e : Entry base s) (r : Resident base s t) {i : Nat} (fit : i+8 ≤ 2024)
    (ok : Allowed i 8) (z : Val) (mem : u.mem = t.mem.writeSize .q (field (pointers base s) i) z)
    (live : u.ms = none) (df : u.flags.df = false) (owner : u.regs.rbx = s.regs.rbx) :
    Resident base s u := by
  obtain ⟨stack,frame⟩ := r.advance (u:=u) e (by
    intro a _ w
    rw [mem]
    exact writeAwayPart _ _ _ (e.inputs.span fit (by decide)).bound _ (fun x => w (e.inputs.allow ok (by decide) x)))
  exact ⟨live,df,stack,owner,frame⟩

def reloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+368,5,[(.read,work s+32,8)]⟩,
   ⟨base+373,5,[(.read,work s+40,8)]⟩,
   ⟨base+378,8,[(.write,(s.regs.rbx+1336)+352,8)]⟩,
   ⟨base+386,8,[(.write,(s.regs.rbx+1336)+360,8)]⟩] ++ [⟨base+394,5,[(.write,work s-8,8)]⟩]

def Restored (base : Val) (s t u : Cpu) :=
  Path base t (reloadLog base s) u ∧
  Change (bottom s) 1856 (pointers base s) 1688 16 t.mem.read u.mem.read ∧
  collect u.mem.read (hp s) 16 = collect t.mem.read (work s+32) 16

theorem reloadPath (e : Entry base s) (r : Resident base s t) (pc : t.rip = base+368)
    (sp : t.regs.rsp = work s) (space : t.regs.r12 = s.regs.rbx+1336) :
    ∃ u, Restored base s t u ∧ ReadyNext base s u := by
  have p368 := single368 (s:=t) (r.image e) pc r.live
  have a368 : t.regs.rsp = work s := sp
  rw [a368] at p368
  let v368 := op368 t
  have pc373 : v368.rip = base+373 := by
    change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  have p373 := single373 (s:=v368) (r.image e) pc373 r.live
  have a373 : v368.regs.rsp = work s := sp
  rw [a373] at p373
  let v373 := op373 v368
  have pc378 : v373.rip = base+378 := by
    change v368.rip+5 = _
    rw [pc373,BitVec.add_assoc];rfl
  have p378 := single378 (s:=v373) (r.image e) pc378 r.live
  have a378 : v373.regs.r12 = s.regs.rbx+1336 := space
  rw [a378] at p378
  let v378 := op378 v373
  have pc386 : v378.rip = base+386 := by
    change v373.rip+8 = _
    rw [pc378,BitVec.add_assoc];rfl
  have effect : v378.mem = t.mem.writeSize .q (hp s) v373.regs.rax := by
    change t.mem.writeSize .q (v373.regs.r12+352) v373.regs.rax = _
    rw [a378,BitVec.add_assoc];rfl
  have r1 := fieldStore e r (i:=1688) (by decide) (by decide) _ effect r.live r.df r.owner
  have p386 := single386 (s:=v378) (r1.image e) pc386 r1.live
  have a386 : v378.regs.r12 = s.regs.rbx+1336 := space
  rw [a386] at p386
  let v386 := op386 v378
  have pc394 : v386.rip = base+394 := by
    change v378.rip+8 = _
    rw [pc386,BitVec.add_assoc];rfl
  have eff : v386.mem = v378.mem.writeSize .q (field (pointers base s) 1696) v378.regs.rcx := by
    change v378.mem.writeSize .q (v378.regs.r12+360) v378.regs.rcx = _
    rw [a386,BitVec.add_assoc];rfl
  have rr := fieldStore e r1 (i:=1696) (by decide) (by decide) _ eff r1.live r1.df r1.owner
  have edge := call394 e rr pc394 sp
  let u := pushReturn base s v386 (nextPC base) 399
  have out := pushedOutside e v386 (nextPC base) 399
  have pair : v386.mem = putPair t.mem (work s+32) (hp s) := by
    have dst : hp s = t.regs.r12+352 := by rw [space,BitVec.add_assoc];rfl
    rw [putPair,dst,← sp,BitVec.add_assoc,BitVec.add_assoc];rfl
  have span : Quic.ExpandLabel.Span (bottom s) 1856 (hp s) 16 :=
    e.inputs.span (i:=1688) (by decide) (by decide)
  refine ⟨u,⟨(p368.trans (p373.trans (p378.trans (p386)))).trans edge,?_,?_⟩,⟨pushed rr e (nextPC base) 399 (by decide),rfl,?_⟩⟩
  · intro a free far
    refine (out a free).trans ?_
    rw [pair]
    exact pairAway _ _ _ span.bound _ far
  · refine (out.readEq span).trans ?_
    rw [pair,pairCopy]
  · change Quic.NextRxKeys.Args.mk t.regs.rbx (nextPC base+18111)
      (Quic.NextRxKeys.X86_64.childPC (nextPC base)+4230) (inner s-136) = _
    have literal : nextPC base+18111 = base+17983 := by unfold nextPC;bv_omega
    have child : Quic.NextRxKeys.X86_64.childPC (nextPC base) = childPC base := by
      rw [Quic.NextRxKeys.X86_64.childPC,nextPC,BitVec.sub_sub];rfl
    rw [r.owner,literal,child];rfl

theorem refresh (e : Entry base s) {w : Cpu} (a : Selected base s w t) (h : AfterTx base s t u) :
    ∃ v, Restored base s u v ∧ ReadyNext base s v :=
  reloadPath e h.1.1 h.1.2.1 h.1.2.2 (h.2.1.trans a.2.2.1)

end Quic.KeyUpdate.X86_64
