import Proofs.QuicKeyUpdateX86TxCall
import Proofs.QuicNextRxKeysX86Copy
import Proofs.QuicKeyUpdateX86Select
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
open Quic.ExpandLabel (collect_eq)

def hp (s : Cpu) := s.regs.rbx+1688
def txLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+329,8,[(.read,(s.regs.rbx+1336)+352,8)]⟩,
   ⟨base+337,8,[(.read,(s.regs.rbx+1336)+360,8)]⟩,
   ⟨base+345,5,[(.write,work s+32,8)]⟩,
   ⟨base+350,5,[(.write,work s+40,8)]⟩,
   ⟨base+355,8,[]⟩] ++ [⟨base+363,5,[(.write,work s-8,8)]⟩]

theorem pairPushed (e : Entry base s) (m : Mem) (z : Val) :
    collect (m.writeSize .q (inner s) z).read (work s+32) 16 = collect m.read (work s+32) 16 := by
  apply collect_eq
  intro i hi
  have := e.stackLower
  have hm : (inner s).toNat = s.regs.rsp.toNat-144 := slotNat e (n:=18) (by decide)
  have b : (work s+32).toNat+32 ≤ 2^64 := (workSpan e).bound
  apply writeAwayPart _ _ _ (by omega)
  unfold within
  rw [Quic.DeriveKeys.pos b (by omega),tmpNat e]
  omega

theorem saveHP (e : Entry base s) (h : Chosen base s t) :
    ∃ u, Path base t (txLog base s) u ∧ ReadyTx base s u ∧
      Outside (bottom s) 1856 t.mem.read u.mem.read ∧ u.regs.r12 = s.regs.rbx+1336 ∧
      collect u.mem.read (work s+32) 16 = collect u.mem.read (hp s) 16 := by
  have r := h.toResident
  have pc := h.pc
  have sp := h.sp
  have space := h.space
  have p329 := single329 (s:=t) (r.image e) pc r.live
  have a329 : t.regs.r12 = s.regs.rbx+1336 := space
  rw [a329] at p329
  let v329 := op329 t
  have pc337 : v329.rip = base+337 := by
    change t.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have p337 := single337 (s:=v329) (r.image e) pc337 r.live
  have a337 : v329.regs.r12 = s.regs.rbx+1336 := space
  rw [a337] at p337
  let v337 := op337 v329
  have pc345 : v337.rip = base+345 := by
    change v329.rip+8 = _
    rw [pc337,BitVec.add_assoc];rfl
  have p345 := single345 (s:=v337) (r.image e) pc345 r.live
  have a345 : v337.regs.rsp = work s := sp
  rw [a345] at p345
  let v345 := op345 v337
  have pc350 : v345.rip = base+350 := by
    change v337.rip+5 = _
    rw [pc345,BitVec.add_assoc];rfl
  have m1 : v345.mem = t.mem.writeSize .q (spillAddress s 13) v337.regs.rax := by
    change t.mem.writeSize .q (v337.regs.rsp+32) v337.regs.rax = _
    rw [a345,work];congr 1;unfold spillAddress;bv_omega
  have r1 := r.store e (n:=13) (by decide) (by decide) _ m1 r.live r.df r.owner
  have p350 := single350 (s:=v345) (r1.image e) pc350 r1.live
  have a350 : v345.regs.rsp = work s := sp
  rw [a350] at p350
  let v350 := op350 v345
  have pc355 : v350.rip = base+355 := by
    change v345.rip+5 = _
    rw [pc350,BitVec.add_assoc];rfl
  have m2 : v350.mem = v345.mem.writeSize .q (spillAddress s 12) v345.regs.rcx := by
    change v345.mem.writeSize .q (v345.regs.rsp+40) v345.regs.rcx = _
    rw [a350,work];congr 1;unfold spillAddress;bv_omega
  have r2 := r1.store e (n:=12) (by decide) (by decide) _ m2 r1.live r1.df r1.owner
  have p355 := single355 (s:=v350) (r2.image e) pc355 r2.live
  let v355 := op355 v350
  have pc363 : v355.rip = base+363 := by
    change v350.rip+8 = _
    rw [pc355,BitVec.add_assoc];rfl
  have rr : Resident base s v355 := ⟨r2.live,r2.df,r2.stack,r2.owner,r2.frame⟩
  have edge := call363 e rr pc363 sp
  let u := pushReturn base s v355 (childPC base) 368
  have out : Outside (bottom s) 1856 t.mem.read u.mem.read :=
    ((storeOutside e (n:=13) (by decide) (by decide) m1).trans
      (storeOutside e (n:=12) (by decide) (by decide) m2)).trans (pushedOutside e v355 (childPC base) 368)
  refine ⟨u,(p329.trans (p337.trans (p345.trans (p350.trans (p355))))).trans edge,⟨pushed rr e (childPC base) 368 (by decide),rfl,?_⟩,out,space,?_⟩
  · change Quic.DeriveKeys.Args.mk t.regs.rdi (t.regs.r12+320) (childPC base+4230) = _
    rw [h.arg,h.space,BitVec.add_assoc];rfl
  · have src : hp s = t.regs.r12+352 := by rw [space,BitVec.add_assoc];rfl
    have dst : work s+32 = t.regs.rsp+32 := by rw [sp]
    have effect : v355.mem = putPair t.mem (hp s) (work s+32) := by
      rw [putPair,src,dst,BitVec.add_assoc,BitVec.add_assoc];rfl
    have hpEq : collect u.mem.read (hp s) 16 = collect t.mem.read (hp s) 16 :=
      out.readEq (e.inputs.span (i:=1688) (by decide) (by decide))
    change collect (v355.mem.writeSize .q (inner s) (base+368)).read (work s+32) 16 = _
    rw [hpEq,pairPushed e,effect,pairCopy]

theorem txPreserves (e : Entry base s) (h : AfterTx base s t u) :
    collect u.mem.read (work s+32) 16 = collect t.mem.read (work s+32) 16 := by
  apply collect_eq
  intro i hi
  have := e.stackLower
  have b : (work s+32).toNat+32 ≤ 2^64 := (workSpan e).bound
  have loc := Quic.DeriveKeys.pos b (i:=i) (by omega)
  rw [tmpNat e] at loc
  apply h.2.2.frame
  · unfold within
    rw [lower e (by decide)]
    omega
  · rw [Quic.DeriveKeys.length]
    intro hit
    apply (e.inputs.span (i:=1656) (k:=48) (by decide) (by decide)).apart _ hit
    unfold within
    rw [bottomNat e]
    omega

def setupLog (base : Val) (s : Cpu) := doneLog base s ++ selectLog base s ++ txLog base s

def Selected (base : Val) (s t u : Cpu) :=
  Path base t (setupLog base s) u ∧ Outside (bottom s) 1856 t.mem.read u.mem.read ∧
  u.regs.r12 = s.regs.rbx+1336 ∧ collect u.mem.read (work s+32) 16 = collect u.mem.read (hp s) 16

theorem selectTx (e : Entry base s) (h : Sealed base s t u .server) :
    ∃ v, Selected base s u v ∧ ReadyTx base s v := by
  obtain ⟨a,p,r,pc,sp,mem,space,_⟩ := donePath e h
  obtain ⟨b,q,c,mem'⟩ := selectPath e r pc sp space
  obtain ⟨v,last,ready,out,space',kept⟩ := saveHP e c
  rw [mem',mem] at out
  exact ⟨v,⟨(p.trans q).trans last,out,space',kept⟩,ready⟩

end Quic.KeyUpdate.X86_64
